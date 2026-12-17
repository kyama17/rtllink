#!/usr/bin/env python3
"""Opt-in PoC for issue #156 Task 2: JSON <-> emitted-Lean 1-step agreement.

This script is standalone and opt-in.  It is never called by the default
``check`` / ``gen`` / ``signoff`` paths, writes no repository file, and does
not change any pinned example, frozen digest, Lean proof, or sign-off gate.

Given a pinned Yosys JSON image and the generic-emitter Lean model generated
from it, the PoC:

1. runs Yosys ``read_json <image>; write_smt2 <file>`` in a temporary
   directory, obtaining Yosys' own SMT-LIBv2 transition relation ``<mod>_t``
   and output/register/input accessors ``<mod>_n <name>``;
2. parses the restricted Lean expression subset emitted by
   ``cli/rtllink/emit_generic.py`` (``let`` bindings, ``bif`` muxes,
   ``BitVec`` literals, simple ``BitVec`` operators and field accesses);
3. translates the emitted ``step`` / ``out`` bodies to SMT2 and asks z3
   whether a state/input exists where the emitted next state or output
   differs from Yosys' SMT2 semantics (``(check-sat)`` must be ``unsat``).

The translation is fail-closed: unsupported Lean constructs, shapes, or
cells raise an error instead of guessing.  Only the ``step`` and ``out``
functions are checked; ``init`` is not checked because ``write_smt2``'s
initial-state predicate is not a claim about the generic emitter's init
convention.

With ``--sabotage`` the script applies one deliberate mutation to the Lean
source (flips the first ``1#1`` to ``0#1`` anywhere in the whole emitted Lean
text, not scoped to the step/out body; in the bundled counter that first
occurrence is inside step) and requires the result to become ``sat``; this is
a sanity check of the query, not a proof of anything new.

The result is printed as a single JSON object on stdout.  Missing tools or
unsupported constructs exit non-zero with a diagnostic on stderr; the script
never fabricates a pass.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import cell_semantics  # noqa: E402

_ID_SANITISE = re.compile(r"[^A-Za-z0-9_]")

SEQUENTIAL = cell_semantics.SEQ_CELLS


class PocError(RuntimeError):
    """Fail-closed PoC error (unsupported construct, tool failure, ...)."""


def sha256(path: Path) -> str:
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def _ident(name: str) -> str:
    text = _ID_SANITISE.sub("_", str(name)).strip("_") or "net"
    if text[0].isdigit():
        text = "n_" + text
    return text


def _smt_quote(name: str) -> str:
    if "|" in name or "\\" in name:
        raise PocError(f"unsupported SMT-LIB symbol {name!r}")
    return f"|{name}|"


# ---------------------------------------------------------------------------
# Mapping derived from the Yosys JSON (same naming convention as emitter)
# ---------------------------------------------------------------------------

def load_mapping(json_path: Path, module: str | None) -> dict:
    try:
        doc = json.loads(Path(json_path).read_text(encoding="utf-8"))
    except (OSError, json.JSONDecodeError) as exc:
        raise PocError(f"{json_path}: cannot read JSON: {exc}") from exc
    modules = doc.get("modules")
    if not isinstance(modules, dict) or not modules:
        raise PocError(f"{json_path}: not a Yosys JSON with modules")
    if module is None:
        if len(modules) != 1:
            raise PocError(f"ambiguous modules {sorted(modules)}; pass --module")
        module = next(iter(modules))
    if module not in modules:
        raise PocError(f"module {module!r} not in {sorted(modules)}")
    mod = modules[module]
    ports = mod.get("ports", {})
    cells = mod.get("cells", {})
    netnames = mod.get("netnames", {})
    for label, body in (("ports", ports), ("cells", cells),
                        ("netnames", netnames)):
        if not isinstance(body, dict):
            raise PocError(f"module {module!r}: malformed {label}")

    inputs: dict[str, dict] = {}
    outputs: dict[str, dict] = {}
    used: set[str] = set()
    for port, entry in sorted(ports.items()):
        field = _ident(port)
        width = len(entry.get("bits", []))
        if entry.get("direction") == "input":
            inputs[field] = {"name": port, "width": width}
        elif entry.get("direction") == "output":
            # Emitter `_field` reserves output names in sorted port order.
            base = field
            idx = 2
            while field in used:
                field = f"{base}_{idx}"
                idx += 1
            used.add(field)
            outputs[field] = {"name": port, "width": width}
        else:
            raise PocError(f"port {port!r} has unsupported direction")

    states: dict[str, dict] = {}
    for cell_name, cell in sorted(cells.items()):
        ctype = cell.get("type", "")
        if ctype not in SEQUENTIAL:
            continue
        if ctype not in cell_semantics.ACCEPTED_CELLS:
            raise PocError(f"unsupported sequential cell type {ctype!r}")
        q = cell.get("connections", {}).get("Q", [])
        if not q:
            raise PocError(f"sequential cell {cell_name!r} has no Q")
        candidates = sorted(
            name for name, entry in netnames.items()
            if entry.get("bits") == q and not name.startswith("$"))
        reg_name = candidates[0] if candidates else cell_name
        field = _ident("r_" + reg_name)
        states[field] = {"name": reg_name, "width": len(q)}
    if not states:
        raise PocError("the netlist has no register (no step to check)")
    return {
        "module": module,
        "inputs": inputs,
        "outputs": outputs,
        "states": states,
    }


# ---------------------------------------------------------------------------
# Restricted Lean emitter-subset parser / SMT2 translator
# ---------------------------------------------------------------------------

_TOKEN_RE = re.compile(
    r"(?P<lit>\d+#\d+)"
    r"|(?P<id>[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*)"
    r"|(?P<op>:=|==|!=|&&&|\|\|\||\^\^\^|~~~|\+\+|<<<|>>>|&&|\|\||<=|>=|[(){}!+\-*<>=])"
)
_OP_PREC = {
    "||": 1,
    "&&": 2,
    "==": 3, "!=": 3, "<": 3, ">": 3, "<=": 3, ">=": 3,
    "&&&": 4, "|||": 4, "^^^": 4,
    "++": 5,
    "+": 6, "-": 6,
    "*": 7,
}


def _tokenize(text: str) -> list[tuple[str, str]]:
    tokens: list[tuple[str, str]] = []
    pos = 0
    while pos < len(text):
        match = re.match(r"\s+", text[pos:])
        if match:
            pos += match.end()
            continue
        match = _TOKEN_RE.match(text, pos)
        if not match:
            raise PocError(
                f"unsupported Lean token at {text[pos:pos + 24]!r}")
        kind = match.lastgroup
        tokens.append((kind, match.group(0)))
        pos = match.end()
    return tokens


class ExprParser:
    """Pratt parser for the restricted emitted Lean expression subset."""

    def __init__(self, text: str, mapping: dict, state_var: str,
                 locals_: dict[str, str] | None = None) -> None:
        self.tokens = _tokenize(text)
        self.index = 0
        self.mapping = mapping
        self.state_var = state_var
        self.locals = dict(locals_ or {})

    def peek(self) -> tuple[str, str] | None:
        return self.tokens[self.index] if self.index < len(self.tokens) else None

    def pop(self) -> tuple[str, str]:
        token = self.peek()
        if token is None:
            raise PocError("unexpected end of Lean expression")
        self.index += 1
        return token

    def expect(self, value: str) -> None:
        kind, text = self.pop()
        if text != value:
            raise PocError(f"expected {value!r}, got {text!r}")

    def parse(self) -> str:
        expr = self.parse_expr(0)
        if self.peek() is not None:
            raise PocError(f"trailing Lean tokens: {self.tokens[self.index:]}")
        return expr

    def parse_expr(self, min_prec: int) -> str:
        left = self.parse_prefix()
        while True:
            token = self.peek()
            if token is None:
                break
            kind, text = token
            if kind != "op" or text not in _OP_PREC:
                break
            prec = _OP_PREC[text]
            if prec < min_prec:
                break
            self.pop()
            right = self.parse_expr(prec + 1)
            left = self._binary(text, left, right)
        return left

    def parse_prefix(self) -> str:
        kind, text = self.pop()
        if text == "(":
            inner = self.parse_expr(0)
            self.expect(")")
            return inner
        if kind == "op" and text in ("!", "~~~"):
            operand = self.parse_expr(8)
            if text == "!":
                return f"(not {operand})"
            return f"(bvnot {operand})"
        if kind == "op" and text == "-":
            operand = self.parse_expr(8)
            return f"(bvneg {operand})"
        if kind == "id" and text == "bif":
            cond = self.parse_expr(0)
            self.expect("then")
            yes = self.parse_expr(0)
            self.expect("else")
            no = self.parse_expr(0)
            return f"(ite {cond} {yes} {no})"
        if kind == "lit":
            value, width = (int(part) for part in text.split("#"))
            if width <= 0:
                raise PocError(f"zero-width BitVec literal {text!r}")
            if value >= (1 << width):
                raise PocError(f"BitVec literal {text!r} overflows width")
            return f"(_ bv{value} {width})"
        if kind == "id":
            if text == "true":
                return "true"
            if text == "false":
                return "false"
            return self._resolve_name(text)
        raise PocError(f"unsupported Lean expression token {text!r}")

    def _resolve_name(self, name: str) -> str:
        if name in self.locals:
            return self.locals[name]
        if name.startswith("s."):
            field = name[2:]
            info = self.mapping["states"].get(field)
            if info is None:
                raise PocError(f"unknown state field {name!r}")
            return self._accessor(info["name"], info["width"], self.state_var)
        if name.startswith("i."):
            field = name[2:]
            info = self.mapping["inputs"].get(field)
            if info is None:
                raise PocError(f"unknown input field {name!r}")
            return self._accessor(info["name"], info["width"], self.state_var)
        raise PocError(f"unsupported Lean identifier {name!r}")

    def _accessor(self, name: str, width: int, state_var: str) -> str:
        module = self.mapping["module"]
        fn = _smt_quote(f"{module}_n {name}")
        call = f"({fn} {state_var})"
        if width == 1:
            return f"(ite {call} #b1 #b0)"
        return call

    @staticmethod
    def _binary(op: str, left: str, right: str) -> str:
        if op == "+":
            return f"(bvadd {left} {right})"
        if op == "-":
            return f"(bvsub {left} {right})"
        if op == "*":
            return f"(bvmul {left} {right})"
        if op == "&&&":
            return f"(bvand {left} {right})"
        if op == "|||":
            return f"(bvor {left} {right})"
        if op == "^^^":
            return f"(bvxor {left} {right})"
        if op == "==":
            return f"(= {left} {right})"
        if op == "!=":
            return f"(distinct {left} {right})"
        if op == "&&":
            return f"(and {left} {right})"
        if op == "||":
            return f"(or {left} {right})"
        if op == "++":
            return f"(concat {left} {right})"
        if op == "<":
            return f"(bvult {left} {right})"
        if op == ">":
            return f"(bvugt {left} {right})"
        if op == "<=":
            return f"(bvule {left} {right})"
        if op == ">=":
            return f"(bvuge {left} {right})"
        raise PocError(f"unsupported Lean operator {op!r}")


def _extract_def(text: str, name: str) -> list[str]:
    lines = text.splitlines()
    start = None
    for idx, line in enumerate(lines):
        if line.startswith(f"def {name} "):
            start = idx
            break
    if start is None:
        raise PocError(f"Lean model has no `def {name}`")
    block = [lines[start]]
    for line in lines[start + 1:]:
        if line and not line[0].isspace():
            break
        block.append(line)
    return block


def parse_def_fields(text: str, name: str, mapping: dict,
                     state_var: str) -> dict[str, str]:
    """Parse a `let ...; { field := expr ... }` emitted def into SMT terms."""
    block = _extract_def(text, name)
    header = block[0]
    if ":=" not in header:
        raise PocError(f"def {name}: header has no :=")
    if header.split(":=", 1)[1].strip():
        raise PocError(f"def {name}: inline body is outside the emitted subset")
    locals_: dict[str, str] = {}
    fields: dict[str, str] = {}
    in_record = False
    for raw in block[1:]:
        line = raw.strip()
        if not line:
            continue
        if not in_record:
            if line == "{":
                in_record = True
                continue
            match = re.fullmatch(r"let (\S+) : BitVec (\d+) := (.+)", line)
            if not match:
                raise PocError(f"def {name}: unsupported body line {line!r}")
            var, _width, expr_text = match.groups()
            if var in locals_:
                raise PocError(f"def {name}: duplicate let {var!r}")
            expr = ExprParser(expr_text, mapping, state_var, locals_).parse()
            locals_[var] = expr
            continue
        if line == "}":
            in_record = False
            break
        match = re.fullmatch(r"(\S+) := (.+)", line)
        if not match:
            raise PocError(f"def {name}: unsupported field line {line!r}")
        field, expr_text = match.groups()
        if field in fields:
            raise PocError(f"def {name}: duplicate field {field!r}")
        fields[field] = ExprParser(expr_text, mapping, state_var,
                                   locals_).parse()
    if in_record or not fields:
        raise PocError(f"def {name}: missing or empty record literal")
    return fields


# ---------------------------------------------------------------------------
# SMT2 query construction and tool execution
# ---------------------------------------------------------------------------

def _smt_accessor(mapping: dict, name: str, width: int, state_var: str) -> str:
    fn = _smt_quote(f"{mapping['module']}_n {name}")
    call = f"({fn} {state_var})"
    if width == 1:
        return f"(ite {call} #b1 #b0)"
    return call


def build_step_query(mapping: dict, lean_text: str) -> tuple[list[str], str]:
    """Return (smt assertions, expected check-sat) for step agreement."""
    s0 = _smt_quote("rtllink_s0")
    s1 = _smt_quote("rtllink_s1")
    sort = _smt_quote(f"{mapping['module']}_s")
    transition = _smt_quote(f"{mapping['module']}_t")
    fields = parse_def_fields(lean_text, "step", mapping, s0)
    if set(fields) != set(mapping["states"]):
        raise PocError(
            f"step fields {sorted(fields)} do not match state fields "
            f"{sorted(mapping['states'])}")
    equalities = []
    for field, info in sorted(mapping["states"].items()):
        yosys_next = _smt_accessor(mapping, info["name"], info["width"], s1)
        equalities.append(f"(= {yosys_next} {fields[field]})")
    lines = [
        f"(declare-const {s0} {sort})",
        f"(declare-const {s1} {sort})",
        f"(assert ({transition} {s0} {s1}))",
        "(assert (not (and " + " ".join(equalities) + ")))",
        "(check-sat)",
    ]
    return lines, "unsat"


def build_out_query(mapping: dict, lean_text: str) -> tuple[list[str], str]:
    s0 = _smt_quote("rtllink_s0")
    sort = _smt_quote(f"{mapping['module']}_s")
    fields = parse_def_fields(lean_text, "out", mapping, s0)
    if set(fields) != set(mapping["outputs"]):
        raise PocError(
            f"out fields {sorted(fields)} do not match output fields "
            f"{sorted(mapping['outputs'])}")
    equalities = []
    for field, info in sorted(mapping["outputs"].items()):
        yosys_out = _smt_accessor(mapping, info["name"], info["width"], s0)
        equalities.append(f"(= {yosys_out} {fields[field]})")
    lines = [
        f"(declare-const {s0} {sort})",
        "(assert (not (and " + " ".join(equalities) + ")))",
        "(check-sat)",
    ]
    return lines, "unsat"


def run_tool(argv: list[str], timeout: int = 120) -> subprocess.CompletedProcess:
    try:
        return subprocess.run(argv, capture_output=True, text=True,
                              timeout=timeout)
    except FileNotFoundError as exc:
        raise PocError(f"tool not found: {argv[0]}") from exc
    except subprocess.TimeoutExpired as exc:
        raise PocError(f"tool timed out after {timeout}s: {argv[0]}") from exc


def generate_smt2(yosys: str, json_path: Path, out_path: Path) -> str:
    script = f"read_json {json_path}; write_smt2 {out_path}"
    proc = run_tool([yosys, "-q", "-p", script], timeout=120)
    if proc.returncode != 0:
        detail = (proc.stderr or proc.stdout).strip().splitlines()
        tail = " | ".join(detail[-3:]) if detail else "no output"
        raise PocError(f"yosys write_smt2 failed (rc={proc.returncode}): {tail}")
    if not out_path.is_file() or out_path.stat().st_size == 0:
        raise PocError("yosys write_smt2 produced no output")
    return out_path.read_text(encoding="utf-8")


def run_z3(z3: str, smt2_text: str, assertions: list[str],
           timeout: int = 120) -> str:
    query = smt2_text.rstrip() + "\n\n; rtllink issue156 PoC query\n"
    query += "\n".join(assertions) + "\n"
    with tempfile.NamedTemporaryFile("w", suffix=".smt2", delete=False,
                                     encoding="utf-8") as handle:
        handle.write(query)
        query_path = Path(handle.name)
    try:
        proc = run_tool([z3, "-smt2", str(query_path)], timeout=timeout)
    finally:
        query_path.unlink(missing_ok=True)
    if proc.returncode != 0:
        detail = (proc.stderr or proc.stdout).strip().splitlines()
        tail = " | ".join(detail[-3:]) if detail else "no output"
        raise PocError(f"z3 failed (rc={proc.returncode}): {tail}")
    lines = [line.strip() for line in proc.stdout.splitlines()
             if line.strip() in ("sat", "unsat", "unknown")]
    if not lines:
        raise PocError(
            f"z3 produced no sat/unsat line: {proc.stdout[-200:]!r}")
    return lines[0]


def sabotage_lean(lean_text: str) -> str:
    """Flip the first `1#1` anywhere in the Lean text (sanity check only)."""
    if "1#1" not in lean_text:
        raise PocError("--sabotage: no `1#1` literal in the emitted Lean model")
    return lean_text.replace("1#1", "0#1", 1)


def find_tool(explicit: str | None, env_names: tuple[str, ...],
              fallback: str) -> str:
    if explicit:
        return explicit
    for env_name in env_names:
        value = os.environ.get(env_name)
        if value:
            return value
    found = shutil.which(fallback)
    if found:
        return found
    raise PocError(f"{fallback} not found (pass --{fallback} or set "
                   f"{'/'.join(env_names)})")


def verify(json_path: Path, lean_path: Path, *, module: str | None = None,
           yosys: str, z3: str, sabotage: bool = False,
           timeout: int = 120) -> dict:
    json_path = Path(json_path)
    lean_path = Path(lean_path)
    mapping = load_mapping(json_path, module)
    lean_text = lean_path.read_text(encoding="utf-8")
    with tempfile.TemporaryDirectory(prefix="rtllink-json-lean-") as tmp:
        smt_path = Path(tmp) / "yosys.smt2"
        yosys_smt = generate_smt2(yosys, json_path.resolve(), smt_path)
        step_assertions, step_expected = build_step_query(mapping, lean_text)
        out_assertions, out_expected = build_out_query(mapping, lean_text)
        step_result = run_z3(z3, yosys_smt, step_assertions, timeout)
        out_result = run_z3(z3, yosys_smt, out_assertions, timeout)

    result = {
        "schema_version": 1,
        "kind": "rtllink.json-lean-poc",
        "status": "pass",
        "module": mapping["module"],
        "image": json_path.name,
        "image_sha256": sha256(json_path),
        "lean": lean_path.name,
        "lean_sha256": sha256(lean_path),
        "checks": {
            "step": {"expected": step_expected, "actual": step_result},
            "out": {"expected": out_expected, "actual": out_result},
        },
        "sabotage": None,
        "scope": "single module, 1-step step/out only, emitted Lean subset",
        "lean_kernel_checked": False,
        "non_claims": [
            "Yosys, its JSON reader, write_smt2, this Lean-to-SMT translator, "
            "z3 and the Lean emitter remain trusted base.",
            "Only the named module's step/out are checked; init, other cells, "
            "hierarchy, multiple clocks, X/Z and larger images are out of scope.",
            "No Lean kernel certificate is produced or consumed; this is an "
            "opt-in standalone measurement, not a sign-off gate.",
        ],
    }
    if step_result != step_expected or out_result != out_expected:
        result["status"] = "fail"
    if sabotage:
        mutated = sabotage_lean(lean_text)
        with tempfile.TemporaryDirectory(prefix="rtllink-json-lean-sab-") as tmp:
            smt_path = Path(tmp) / "yosys.smt2"
            yosys_smt = generate_smt2(yosys, json_path.resolve(), smt_path)
            mut_step, _ = build_step_query(mapping, mutated)
            mut_out, _ = build_out_query(mapping, mutated)
            mut_step_result = run_z3(z3, yosys_smt, mut_step, timeout)
            mut_out_result = run_z3(z3, yosys_smt, mut_out, timeout)
        result["sabotage"] = {
            "mutation": "first `1#1` -> `0#1` in whole Lean model text",
            "step": mut_step_result,
            "out": mut_out_result,
            "detected": (mut_step_result == "sat" or mut_out_result == "sat"),
        }
        if not result["sabotage"]["detected"]:
            result["status"] = "fail"
    return result


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="issue #156 Task 2 opt-in JSON<->Lean 1-step PoC")
    parser.add_argument("--json", type=Path, required=True,
                        help="Yosys JSON netlist image")
    parser.add_argument("--lean", type=Path, required=True,
                        help="generic-emitter Lean model")
    parser.add_argument("--module", help="module name (default: sole module)")
    parser.add_argument("--yosys", help="Yosys executable")
    parser.add_argument("--z3", help="z3 executable")
    parser.add_argument("--sabotage", action="store_true",
                        help="also require a mutated model (first `1#1` -> `0#1` in whole text) to be detected")
    parser.add_argument("--timeout", type=int, default=120,
                        help="per-tool timeout seconds (default 120)")
    args = parser.parse_args(argv)
    try:
        yosys = find_tool(args.yosys, ("RTLLINK_YOSYS", "YOSYS"), "yosys")
        z3 = find_tool(args.z3, ("RTLLINK_Z3", "Z3"), "z3")
        result = verify(args.json, args.lean, module=args.module,
                        yosys=yosys, z3=z3, sabotage=args.sabotage,
                        timeout=args.timeout)
    except PocError as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2
    print(json.dumps(result, ensure_ascii=False, indent=2, sort_keys=True))
    return 0 if result["status"] == "pass" else 1


if __name__ == "__main__":
    raise SystemExit(main())
