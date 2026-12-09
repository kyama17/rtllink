#!/usr/bin/env python3
"""SVA-first specification input (issue #72).

Reads ``assume`` / ``assert`` / ``cover`` properties from a ``.sv`` / ``.sva``
file and lowers the v0.3.0 direct-SVA subset (``p |-> q``, ``p |-> ##1 q``,
``!p || q``) into Lean + ``bv_decide``.  The lowering deliberately reuses the
issue #58 machinery: ``signoff._sva_property`` for parsing the subset and
``signoff.sva_signal_map`` -> ``emit_lean.PORT_ATOMS`` for the RTL->Lean atom
map.  There is no second signal map and no new proof of real RTL assertions.

Generated files (all under the chosen output directory):

* ``Spec.lean``           -- one bv_decide theorem per assume/assert property;
* ``audit/vacuity.lean``  -- cover-derived reach witnesses (must typecheck OK);
* ``audit/mutants/sva_*.lean`` -- consequent-negation mutants (must FAIL);
* ``audit/sva.json``      -- machine-readable, canonical-hash-bound record.

The module is stdlib-only and does not run Lean itself: ``cli.cmd_spec`` writes
the files, the ordinary audit evaluates them.
"""

from __future__ import annotations

import json
import re
from pathlib import Path
from typing import Any

from . import signoff as signoff_mod
from .config import ConfigError

# SystemVerilog directive with an optional label and the mandatory `property`
# keyword.  The opening parenthesis is followed by a balanced expression.
_DIRECTIVE = re.compile(
    r"(?<![A-Za-z0-9_$])((?:[A-Za-z_][A-Za-z0-9_$]*)\s*:\s*)?"
    r"(assert|assume|cover)\s+property\s*\(", re.IGNORECASE)
_IDENT = re.compile(r"[A-Za-z_][A-Za-z0-9_]*\Z")


def _strip_comments(text: str) -> str:
    """Remove ``//`` and ``/* ... */`` comments, preserving newlines."""
    out: list[str] = []
    i, n = 0, len(text)
    block = False
    while i < n:
        if block:
            if text.startswith("*/", i):
                block = False
                out.append("  ")
                i += 2
            else:
                out.append("\n" if text[i] == "\n" else " ")
                i += 1
            continue
        if text.startswith("//", i):
            j = text.find("\n", i)
            if j < 0:
                break
            out.append("\n")
            i = j + 1
            continue
        if text.startswith("/*", i):
            block = True
            out.append("  ")
            i += 2
            continue
        out.append(text[i])
        i += 1
    return "".join(out)


def _balanced(text: str, start: int) -> tuple[str, int]:
    """Return (expression, index-after-closing-paren) for text[start] == '('."""
    depth = 0
    for pos in range(start, len(text)):
        if text[pos] == "(":
            depth += 1
        elif text[pos] == ")":
            depth -= 1
            if depth == 0:
                return text[start + 1:pos], pos + 1
    raise ConfigError("SVA property has an unbalanced '('")


def parse_text(text: str, *, where: str = "<sva>") -> dict[str, Any]:
    """Parse the supported SVA directives into a validated document."""
    if not isinstance(text, str) or not text.strip():
        raise ConfigError(f"SVA input is empty: {where}")
    clean = _strip_comments(text)
    entries: list[dict[str, Any]] = []
    for match in _DIRECTIVE.finditer(clean):
        directive = match.group(2).lower()
        expression, _ = _balanced(clean, match.end() - 1)
        raw = " ".join(expression.split())
        if not raw:
            raise ConfigError(f"empty SVA {directive} property in {where}")
        if re.search(r"\bdisable\s+iff\b", raw, re.IGNORECASE):
            raise ConfigError(f"SVA property outside the subset (disable iff): {raw!r}")
        if directive == "cover" and re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", raw):
            # `cover property (sig)` is the natural vacuity/reach request: it
            # asks for one cycle where the atom is asserted.  It is never a
            # proof obligation or a mutant, only a reach witness.
            if raw not in signoff_mod.SVA_LEAN_PORTS:
                raise ConfigError(f"SVA cover atom {raw!r} is outside the "
                                  "two-valued fixture subset")
            atom = signoff_mod.sva_signal_map([raw])[raw]
            entry = {
                "text": raw, "kind": "cover_atom",
                "antecedent": raw, "consequent": raw, "delay": 0,
                "def": f"sva_cover_{atom}",
                "theorem": f"cover_{atom}_reach",
                "directive": directive, "atom_only": True,
            }
        else:
            lowered = signoff_mod._sva_property(raw)
            entry = dict(lowered)
            entry["directive"] = directive
            entry["atom_only"] = False
        entries.append(entry)
    if not entries:
        raise ConfigError(
            f"no assume/assert/cover property found in {where} "
            "(expected e.g. `assert property (req_i |-> ready_i);`)")
    # The lowering names theorems from the signal map; duplicate properties
    # would collide even across directives.
    names = [item["theorem"] for item in entries]
    if len(set(names)) != len(names):
        raise ConfigError(f"duplicate SVA property after lowering in {where}")
    claims = [item for item in entries
              if item["directive"] in ("assert", "assume")]
    covers = [item for item in entries if item["directive"] == "cover"]
    provable = claims + [item for item in covers if not item["atom_only"]]
    ports = sorted({name for item in entries
                    for name in (item["antecedent"], item["consequent"])})
    return {
        "source": where,
        "entries": entries,
        "claims": claims,
        "covers": covers,
        "provable": provable,
        "ports": ports,
        "signal_map": signoff_mod.sva_signal_map(ports),
        "subset": dict(signoff_mod.SVA_LEAN_SUBSET),
    }


def parse(path: str | Path) -> dict[str, Any]:
    """Read one ``.sv`` / ``.sva`` file and parse it."""
    source = Path(path).resolve()
    suffix = source.suffix.lower()
    if suffix not in (".sv", ".sva", ".v"):
        raise ConfigError(f"SVA input must be a .sv / .sva file: {source}")
    try:
        text = source.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        raise ConfigError(f"cannot read SVA input {source}: {exc}") from exc
    return parse_text(text, where=str(source))


def _frame(item: dict[str, Any], cycle: str, signals: dict[str, str]) -> str:
    """Render a signal at a cycle with the emitter atom names."""
    at = cycle if " " not in cycle else f"({cycle})"
    return f"(tr {at}).{signals[item]}"


def emit_spec(doc: dict[str, Any], module: str) -> str:
    """Generate ``Spec.lean``: bv_decide theorems with reach witnesses."""
    signals: dict[str, str] = doc["signal_map"]
    claims = doc["provable"]
    lines = [
        "import Std.Tactic.BVDecide",
        "",
        "/-!",
        "  Generated by `rtllink spec --sva` (issue #72); DO NOT EDIT.",
        "  Direct SVA subset -> Lean + bv_decide, using emit_lean.PORT_ATOMS.",
        "  Every theorem needs an explicit antecedent-reach witness; a vacuous",
        "  property is not a proof.  Not a proof of real RTL assertions.",
        "-/",
        "",
        "set_option autoImplicit false",
        "set_option linter.unusedVariables false",
        "",
        f"namespace {module}",
        "",
        "/-- Emitter signal map: " + ", ".join(
            f"RTL `{port}` -> Lean `{atom}`" for port, atom in signals.items()
        ) + ".  Single implicit clock: one frame per cycle. -/",
        "structure Frame where",
    ]
    for port, atom in signals.items():
        lines += [
            f"  /-- emitter atom `{atom}` (RTL `{port}`). -/",
            f"  {atom} : Bool",
        ]
    lines += [
        "",
        "abbrev Trace := Nat → Frame",
        "",
        "/-- `!p || q`: the two-valued body of `p |-> q`. -/",
        "def sva_not_or (p q : Bool) : Prop := p = false ∨ q = true",
        "",
    ]
    for item in claims:
        when = "t + 1" if item["delay"] else "t"
        lines += [
            f"/-- `{item['text']}` ({item['directive']}) at cycle t. -/",
            f"def {item['def']} (tr : Trace) (t : Nat) : Prop :=",
            f"  sva_not_or {_frame(item['antecedent'], 't', signals)} "
            f"{_frame(item['consequent'], when, signals)}",
            "",
        ]
    for item in claims:
        when = "w + 1" if item["delay"] else "w"
        lines += [
            f"/-- `{item['text']}`: the witness makes the antecedent reached and",
            f"    the consequent true at {when}; without it this theorem is",
            "    inapplicable (vacuity is not a proof). -/",
            f"theorem {item['theorem']}",
            "    (tr : Trace) (w : Nat)",
            f"    (hant : {_frame(item['antecedent'], 'w', signals)} = true)",
            f"    (hcons : {_frame(item['consequent'], when, signals)} = true) :",
            f"    {item['def']} tr w := by",
            f"  unfold {item['def']} sva_not_or",
            "  bv_decide",
            "",
        ]
    lines += [f"end {module}", ""]
    return "\n".join(lines)


def emit_vacuity(doc: dict[str, Any], module: str) -> str:
    """Generate ``audit/vacuity.lean``: cover-derived witnesses (typecheck OK)."""
    signals: dict[str, str] = doc["signal_map"]
    lines = [
        "/-!",
        "  Generated by `rtllink spec --sva` (issue #72); DO NOT EDIT.",
        "  Vacuity witnesses: every covered antecedent is reached with its",
        "  consequent true.  This file must typecheck OK for audit vacuity PASS.",
        "-/",
        "set_option autoImplicit false",
        "",
        f"namespace {module}.Vacuity",
        "",
        "/-- Self-contained frame: vacuity is checked independently of Spec.lean. -/",
        "structure VFrame where",
    ]
    for atom in sorted(signals.values()):
        lines.append(f"  {atom} : Bool")
    lines += [
        "",
        "def sva_not_or (p q : Bool) : Prop := p = false ∨ q = true",
        "",
    ]
    fields = ", ".join(f"{atom} := true" for atom in sorted(signals.values()))
    for item in doc["covers"]:
        lines += [
            f"/-- witness frame for `cover property ({item['text']})`. -/",
            f"def frame_{item['def']} : VFrame := {{ {fields} }}",
            "",
        ]
        if item.get("atom_only"):
            lines += [
                f"theorem {item['theorem']} : "
                f"(frame_{item['def']}).{signals[item['antecedent']]} = true := by",
                "  decide",
                "",
            ]
        else:
            lines += [
                f"theorem {item['theorem']}_reach :",
                f"    sva_not_or (frame_{item['def']})."
                f"{signals[item['antecedent']]} "
                f"(frame_{item['def']}).{signals[item['consequent']]} := by",
                "  unfold sva_not_or",
                "  decide",
                "",
            ]
    lines += [f"end {module}.Vacuity", ""]
    return "\n".join(lines)


def emit_mutant(item: dict[str, Any], signals: dict[str, str]) -> tuple[str, str]:
    """One consequent-negation mutant; return (filename, Lean text)."""
    ant = signals[item["antecedent"]]
    cons = signals[item["consequent"]]
    theorem = "mut_" + item["theorem"]
    lines = [
        "/-!",
        f"  Auto SVA mutant for `{item['text']}` (issue #72); DO NOT EDIT.",
        "  Mutation: the consequent is negated.  At a reached antecedent with a",
        "  false consequent the original property is false, so this obligation",
        "  must FAIL to typecheck (mutant killed).",
        "-/",
        "set_option autoImplicit false",
        "",
        "namespace RTLLink.Audit.SvaMutant",
        "",
        "def sva_not_or (p q : Bool) : Prop := p = false ∨ q = true",
        "",
        f"theorem {theorem}",
        f"    ({ant} : Bool) ({cons} : Bool)",
        f"    (hant : {ant} = true) (hcons : {cons} = false) :",
        f"    sva_not_or {ant} {cons} := by",
        "  unfold sva_not_or",
        "  simp [hant, hcons]",
        "",
        "end RTLLink.Audit.SvaMutant",
        "",
    ]
    return f"sva_{item['def']}.lean", "\n".join(lines)


def generate(doc: dict[str, Any], out_dir: str | Path, module: str,
             *, source_sha256: str) -> dict[str, Any]:
    """Write spec + vacuity + mutants + manifest; return a JSON-safe record.

    Output paths are confined to *out_dir* and never written through symlinks
    or into the repository's bundled ``lean/`` tree.
    """
    from .cli import _atomic_write  # local: avoids a module-level import cycle

    target = Path(out_dir).resolve()
    repo_lean = (Path(__file__).resolve().parents[2] / "lean").resolve()
    if target.is_relative_to(repo_lean):
        raise ConfigError(f"spec output must not be inside {repo_lean}: {target}")
    if not _IDENT.fullmatch(module) and not all(
            _IDENT.fullmatch(part) for part in module.split(".")):
        raise ConfigError(f"unsafe SVA Lean module name: {module!r}")

    audit = target / "audit"
    mutants_dir = audit / "mutants"
    mutants_dir.mkdir(parents=True, exist_ok=True)

    spec_text = emit_spec(doc, module)
    vacuity_text = emit_vacuity(doc, module)
    mutant_files: list[dict[str, Any]] = []
    for item in doc["provable"]:
        name, text = emit_mutant(item, doc["signal_map"])
        mutant_files.append({"name": name, "text": text, "property": item["text"]})

    written: list[dict[str, Any]] = []
    for relative, text in ([("Spec.lean", spec_text),
                            ("audit/vacuity.lean", vacuity_text)]
                           + [(f"audit/mutants/{item['name']}", item["text"])
                              for item in mutant_files]):
        path = target / relative
        if any(part.is_symlink() for part in (target, audit, mutants_dir)):
            raise ConfigError(f"refusing to write through a symlink: {path}")
        _atomic_write(path, text)
        written.append({
            "path": relative,
            "sha256": signoff_mod.bytes_sha256(text.encode("utf-8")),
        })

    manifest = {
        "schema_version": 1,
        "kind": "rtllink.sva-spec",
        "generator": "rtllink.spec --sva",
        "module": module,
        "source": doc["source"],
        "source_sha256": source_sha256,
        "subset": doc["subset"],
        "signal_map": doc["signal_map"],
        "properties": [{
            "directive": item["directive"],
            "text": item["text"],
            "kind": item["kind"],
            "antecedent": item["antecedent"],
            "consequent": item["consequent"],
            "delay": item["delay"],
            "theorem": item["theorem"],
        } for item in doc["entries"]],
        "generated": written,
    }
    manifest["sha256"] = signoff_mod.canonical_hash(manifest)
    manifest_path = audit / "sva.json"
    _atomic_write(manifest_path,
                  json.dumps(manifest, indent=2, ensure_ascii=False) + "\n")
    return manifest
