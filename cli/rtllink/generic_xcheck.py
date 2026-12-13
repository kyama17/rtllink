"""Independent cross-check for the issue #73 generic emitter.

This module shares no evaluator code with :mod:`~rtllink.emit_generic`: it
re-implements the two-state cell rules in plain Python, then asks Lean to
``#eval`` the emitted model's ``probe`` function.  A vector passes only when
the next state and every output word agree byte-for-byte.  It never reads or
imports the emitter's lowering functions.
"""

from __future__ import annotations

import os
import re
import signal
import subprocess
import tempfile
from pathlib import Path
from typing import Any

try:
    from rtllink import bv_decide_cex as bvcex_mod
    from rtllink import image_cache, report as report_mod
except ImportError:  # standalone script invocation
    import bv_decide_cex as bvcex_mod
    import image_cache
    import report as report_mod

ROOT = Path(__file__).resolve().parents[2]
SCRIPT = "crosscheck/generic"

SEQ_CELLS = frozenset({"$dff", "$adff", "$sdff", "$dffe", "$adffe", "$sdffe"})
COMB_CELLS = frozenset({
    "$and", "$or", "$xor", "$not", "$nand", "$nor", "$xnor",
    "$reduce_and", "$reduce_or", "$reduce_bool", "$reduce_xor", "$reduce_xnor",
    "$logic_and", "$logic_or", "$logic_not", "$mux", "$pmux",
    "$add", "$sub", "$mul", "$neg",
    "$eq", "$ne", "$lt", "$le", "$gt", "$ge", "$ult", "$ule", "$ugt", "$uge",
    "$shl", "$shr", "$sshl", "$sshr", "$shift", "$shiftx",
})
_ID = re.compile(r"[^A-Za-z0-9_]")
# Default and hard cap: `[crosscheck] vectors` is honoured but bounded so a
# copied-in 2000-vector config cannot turn every `#eval` into an hour of Lean.
_VECTORS = 8
MAX_VECTORS = 32
# Diagnostics keep the *head* of Lean's output.  The old ``[-800:]`` tail was
# usually just a `src` attribute and hid the reason the process died.
_DIAG_LINES = 5
_DIAG_CHARS = 1200
_SIGKILL = int(getattr(signal, "SIGKILL", 9))
# Issue #93: Lean reports heartbeat exhaustion as an ordinary `rc = 1` error.
# These strings mark a *resource* result, not a false proof (stderr and stdout
# are combined before this check).  Kept lowercase for case-insensitive match.
_HEARTBEAT_PATTERNS = (
    "maximum number of heartbeats",
    "maximum heartbeats",
    "(deterministic) timeout at",
)


def _ident(name: str) -> str:
    text = _ID.sub("_", str(name)).strip("_") or "net"
    return "n_" + text if text[0].isdigit() else text


def _param(cell: dict, key: str, default: int) -> int:
    raw = cell.get("parameters", {}).get(key)
    if raw is None:
        return default
    if isinstance(raw, str):
        if any(ch not in "01" for ch in raw):
            raise ValueError(f"{key}: non-two-state parameter {raw!r}")
        return int(raw, 2)
    return int(raw)


def _word(bits: list[int]) -> int:
    return sum((b & 1) << i for i, b in enumerate(bits))


def _bits(value: int, width: int) -> list[int]:
    return [(value >> i) & 1 for i in range(width)]


def _signed(value: int, width: int) -> int:
    return value - (1 << width) if width and value >> (width - 1) & 1 else value


def _lcg(seed: int):
    state = seed & 0xFFFFFFFF
    while True:
        state = (1664525 * state + 1013904223) & 0xFFFFFFFF
        yield state


def _output_head(output: str) -> str:
    """First few lines of Lean's output, bounded in both lines and characters."""
    head = "\n".join((output or "").splitlines()[:_DIAG_LINES])
    if len(head) > _DIAG_CHARS:
        head = head[:_DIAG_CHARS] + "\n... (truncated)"
    return head.strip()


def _combined_output(proc: Any) -> str:
    """stderr first, then stdout; ``TimeoutExpired`` may carry bytes."""
    parts = []
    for attr in ("stderr", "stdout"):
        value = getattr(proc, attr, None) or ""
        if isinstance(value, bytes):
            value = value.decode("utf-8", "replace")
        if str(value).strip():
            parts.append(str(value).strip())
    return "\n".join(parts)


def _heartbeat_exhausted(output: str) -> bool:
    """True when Lean reports heartbeat / deterministic-timeout death.

    Issue #93: this arrives with ``rc = 1``, so the return code alone would
    mislabel resource exhaustion as a proof failure.  Match the combined
    stderr/stdout text case-insensitively; an unrelated ``rc = 1`` error stays
    a FAIL.
    """
    text = (output or "").lower()
    return any(pattern in text for pattern in _HEARTBEAT_PATTERNS)


def _classify_probe(rc: int | None, output: str, timeout_s: int
                    ) -> tuple[str, str, dict[str, Any]]:
    """Classify one probe like :func:`audit.classify_lean`.

    ``rc < 0`` (or the shell convention 137) is a signal death -- typically an
    OOM kill for a 50 MiB term -- and is *not* a proof failure.  A timeout is
    its own status.  ``rc > 0`` is a type error / false proof, *except* for
    heartbeat exhaustion (issue #93), which is resource exhaustion and hence
    UNKNOWN like a signal death.
    """
    head = _output_head(output)
    meta: dict[str, Any] = {"returncode": rc, "signal": None}
    if rc is None:
        status = report_mod.TIMEOUT
        message = f"Lean probe timed out after {timeout_s} s"
    elif rc < 0 or rc == 128 + _SIGKILL:
        status = report_mod.UNKNOWN
        signo = -rc if rc < 0 else _SIGKILL
        try:
            name = signal.Signals(signo).name
        except ValueError:
            name = f"signal {signo}"
        hint = " (OOM suspected)" if signo == _SIGKILL else ""
        meta["signal"] = name
        message = (f"Lean probe failed: return code {rc} / signal {signo} "
                   f"({name}){hint}")
    elif rc > 0:
        if _heartbeat_exhausted(output):
            status = report_mod.UNKNOWN
            message = (f"Lean probe failed: return code {rc} "
                       "(heartbeats/resource exhausted)")
        else:
            status = report_mod.FAIL
            message = f"Lean probe failed: return code {rc}"
    else:
        return report_mod.PASS, "", meta
    if head:
        message += f"; output head:\n{head}"
    return status, message, meta


def _run_probe(probe: Path, env: dict[str, str], cwd: Any, timeout_s: int
               ) -> dict[str, Any]:
    """Run one split probe and return ``(status, values, diagnostics)``.

    ``status == "OK"`` means Lean exited cleanly; any other value is one of the
    shared ``report`` statuses and comes with a human-readable ``message``.
    """
    try:
        proc = subprocess.run(
            ["lake", "env", "lean", str(probe)],
            cwd=cwd, env=env, capture_output=True, text=True, timeout=timeout_s)
    except subprocess.TimeoutExpired as exc:
        status, message, meta = _classify_probe(
            None, _combined_output(exc), timeout_s)
        return {"status": status, "values": [], "message": message,
                "diagnostics": _combined_output(exc), **meta}
    except OSError as exc:
        return {"status": report_mod.UNKNOWN, "values": [],
                "message": f"cannot run lake: {exc}", "diagnostics": "",
                "returncode": None, "signal": None}
    if proc.returncode == 0:
        values = [line.strip() for line in (proc.stdout or "").splitlines()
                  if line.strip().isdigit()]
        return {"status": "OK", "values": values, "message": "",
                "returncode": 0, "signal": None}
    output = _combined_output(proc)
    status, message, meta = _classify_probe(proc.returncode, output, timeout_s)
    return {"status": status, "values": [], "message": message,
            "diagnostics": output, **meta}


def result(checks: int, failures: list[str], **extra: Any) -> dict[str, Any]:
    out = {"pass": not failures, "ok": not failures, "checks": checks,
           "failures": failures, "script": SCRIPT}
    out.update(extra)
    return out


class _Netlist:
    """Plain-Python two-state evaluator of the pinned Yosys image."""

    def __init__(self, data: dict, module: str) -> None:
        self.mod = data["modules"][module]
        self.ports = self.mod["ports"]
        self.cells = self.mod["cells"]
        self.netnames = self.mod["netnames"]
        self.inputs: list[tuple[str, int, list]] = []
        self.outputs: list[tuple[str, int, list]] = []
        self.abstract: list[tuple[str, int, list]] = []
        self.regs: list[dict] = []
        self.producers: dict[Any, tuple] = {}
        for port, entry in sorted(self.ports.items()):
            if "clk" in port.lower():
                continue
            width = len(entry["bits"])
            if entry["direction"] == "input":
                self.inputs.append((_ident(port), width, entry["bits"]))
                for i, bit in enumerate(entry["bits"]):
                    self.producers[bit] = ("in", port, i)
            else:
                self.outputs.append((_ident(port), width, entry["bits"]))
        for name, cell in sorted(self.cells.items()):
            ctype = cell["type"]
            if ctype not in SEQ_CELLS | COMB_CELLS and ctype.startswith("$"):
                raise ValueError(f"unsupported cell {ctype!r} at {name!r}")
            blackbox = not ctype.startswith("$")
            if blackbox and ctype not in SEQ_CELLS | COMB_CELLS:
                # Non-`$` cells are abstract: their outputs are extra inputs.
                # Their string parameters are intentionally not decoded here.
                pass
            for port in ("Y", "Q"):
                for i, bit in enumerate(cell["connections"].get(port, [])):
                    if isinstance(bit, str):
                        continue
                    if blackbox:
                        field = f"abstract_{_ident(name)}_{port.lower()}"
                        self.abstract.append((field, len(cell["connections"][port]),
                                              cell["connections"][port]))
                        self.producers[bit] = ("abstract", field, i)
                    elif port == "Q" and ctype in SEQ_CELLS:
                        candidates = sorted(
                            n for n, e in self.netnames.items()
                            if e.get("bits") == cell["connections"][port]
                            and not n.startswith("$"))
                        field = "r_" + _ident(candidates[0] if candidates else name)
                        self.producers[bit] = ("reg", field, i)
                    else:
                        self.producers[bit] = ("cell", name, i)
            if ctype in SEQ_CELLS:
                q = cell["connections"]["Q"]
                self.regs.append({"cell": name, "field": "r_" + _ident(
                    next((n for n, e in sorted(self.netnames.items())
                          if e.get("bits") == q and not n.startswith("$")), name)),
                    "width": len(q), "type": ctype, "q": q})
        self.memo: dict[str, list[int]] = {}

    def bit(self, net: Any, env: dict, stack: frozenset[str]) -> int:
        if isinstance(net, str):
            if net in ("0", "1"):
                return int(net)
            raise ValueError(f"x/z constant {net!r}")
        producer = self.producers.get(net)
        if producer is None:
            raise ValueError(f"undriven net {net!r}")
        kind, name, idx = producer
        if kind == "in":
            return env[name][idx]
        if kind == "abstract":
            return env[name][idx]
        if kind == "reg":
            return env[name][idx]
        if name in stack:
            raise ValueError(f"combinational cycle at {name!r}")
        return self.cell(name, env, stack | {name})[idx]

    def word(self, nets: list, env: dict, stack: frozenset[str]) -> list[int]:
        return [self.bit(n, env, stack) for n in nets]

    def _extend(self, bits: list[int], width: int, signed: bool = False) -> list[int]:
        if len(bits) >= width:
            return bits[:width]
        return bits + [bits[-1] if signed and bits else 0] * (width - len(bits))

    def cell(self, name: str, env: dict, stack: frozenset[str]) -> list[int]:
        if name in self.memo:
            return self.memo[name]
        cell = self.cells[name]
        ctype = cell["type"]
        con = cell["connections"]
        y = con.get("Y", [])
        yw = len(y)
        a_bits = con.get("A", [])
        b_bits = con.get("B", [])
        a_signed = bool(_param(cell, "A_SIGNED", 0))
        b_signed = bool(_param(cell, "B_SIGNED", 0))
        aw = _param(cell, "A_WIDTH", len(a_bits))
        bw = _param(cell, "B_WIDTH", len(b_bits))
        aa = self.word(a_bits, env, stack)
        bb = self.word(b_bits, env, stack)
        if ctype == "$not":
            out = [v ^ 1 for v in self._extend(aa, yw, a_signed)]
        elif ctype in ("$and", "$or", "$xor", "$nand", "$nor", "$xnor"):
            width = max(len(a_bits), len(b_bits))
            xs = self._extend(aa, width, a_signed)
            ys = self._extend(bb, width, b_signed)
            op = {"$and": lambda x, y: x & y, "$or": lambda x, y: x | y,
                  "$xor": lambda x, y: x ^ y, "$nand": lambda x, y: 1 - (x & y),
                  "$nor": lambda x, y: 1 - (x | y),
                  "$xnor": lambda x, y: 1 - (x ^ y)}[ctype]
            out = self._extend([op(x, y) for x, y in zip(xs, ys)], yw)
        elif ctype.startswith("$reduce_") or ctype.startswith("$logic_"):
            if ctype in ("$logic_and", "$logic_or"):
                # Verilog && / || use the truth value (non-zero) of each
                # operand, not its low bit.  Yosys may emit multi-bit operands
                # for these cells (issue #114); keep this independent
                # evaluator in step with the emitter's reduce-or lowering.
                at, bt = int(any(aa)), int(any(bb))
                val = at & bt if ctype == "$logic_and" else at | bt
            else:
                # `$reduce_bool` is Yosys' truth-value reduction Y = |A:
                # independent `any` here mirrors reduce_or, sharing no code
                # with the emitter's lowering (issue #121).
                val = int({"$reduce_and": all, "$reduce_or": any,
                           "$reduce_bool": any,
                           "$reduce_xor": lambda xs: sum(xs) & 1,
                           "$reduce_xnor": lambda xs: 1 - (sum(xs) & 1),
                           "$logic_not": lambda xs: not any(xs)}[ctype](aa))
            out = self._extend([val], yw)
        elif ctype == "$mux":
            sel = self.word(con["S"], env, stack)
            xs = self._extend(aa, yw, a_signed)
            ys = self._extend(bb, yw, b_signed)
            out = [y if sel[0] else x for x, y in zip(xs, ys)]
        elif ctype == "$pmux":
            # Independent re-implementation of Yosys `$pmux` (issue #119):
            # A = WIDTH-bit default, B = N*WIDTH arm bits, S = N-bit one-hot
            # select, Y = WIDTH-bit output; there is no `P` port.  Arms are
            # applied in ascending index order, so the last asserted select
            # wins.  No code is shared with emit_generic's lowering.
            sel = self.word(con["S"], env, stack)
            arms = self.word(con["B"], env, stack)
            out = self._extend(aa, yw, a_signed)
            for i, s in enumerate(sel):
                arm = self._extend(arms[i * yw:(i + 1) * yw], yw, b_signed)
                out = [p if s else o for o, p in zip(out, arm)]
            out = self._extend(out, yw)
        elif ctype in ("$add", "$sub", "$mul", "$neg"):
            width = max(aw, bw, yw) if ctype != "$neg" else max(aw, yw)
            av = _word(self._extend(aa, width, a_signed))
            bv = _word(self._extend(bb, width, b_signed))
            val = {"$add": av + bv, "$sub": av - bv, "$mul": av * bv,
                   "$neg": -av}[ctype]
            out = _bits(val & ((1 << yw) - 1), yw)
        elif ctype in ("$eq", "$ne", "$lt", "$le", "$gt", "$ge",
                       "$ult", "$ule", "$ugt", "$uge"):
            width = max(aw, bw)
            av = self._extend(aa, width, a_signed)
            bv = self._extend(bb, width, b_signed)
            signed = a_signed and b_signed
            x, y = (_signed(_word(av), width), _signed(_word(bv), width)) if signed else (
                _word(av), _word(bv))
            val = int({"$eq": x == y, "$ne": x != y, "$lt": x < y, "$le": x <= y,
                       "$gt": x > y, "$ge": x >= y, "$ult": x < y, "$ule": x <= y,
                       "$ugt": x > y, "$uge": x >= y}[ctype])
            out = self._extend([val], yw)
        elif ctype in ("$shl", "$shr", "$sshl", "$sshr", "$shift", "$shiftx"):
            width = max(aw, yw)
            av = _word(self._extend(aa, width, a_signed))
            amount_nets = self._extend(bb, max(bw, len(bb)), b_signed)
            amount = _word(amount_nets)
            negative = bool(b_signed and amount_nets and amount_nets[-1])
            if ctype in ("$shift", "$shiftx"):
                amt = (1 << bw) - amount if negative else amount
                val = (av << amt) if negative else (av >> amt)
                if ctype == "$shiftx" and not negative and amt >= width:
                    val = 0
            elif ctype in ("$shl", "$sshl"):
                val = av << amount
            elif ctype == "$shr":
                val = av >> amount
            else:
                val = (_signed(av, width) >> amount) & ((1 << yw) - 1)
            out = _bits(val & ((1 << yw) - 1), yw)
        else:
            raise ValueError(f"no Python rule for {ctype!r}")
        if len(out) != yw:
            raise ValueError(f"{name}: produced {len(out)} bits for {yw} Y bits")
        self.memo[name] = out
        return out

    def evaluate(self, state: dict[str, int], inputs: dict[str, int]) -> dict:
        env: dict[str, list[int]] = {
            field: _bits(inputs[field], width)
            for field, width, _ in self.inputs + self.abstract
        }
        for reg in self.regs:
            env[reg["field"]] = _bits(state[reg["field"]], reg["width"])
        # Port / state bits are also reachable by net id when reading outputs.
        for net, (kind, field, idx) in self.producers.items():
            if kind in ("in", "abstract", "reg"):
                env[net] = env[field][idx]
        self.memo = {}  # cell values are input-dependent: never carry them over
        probe_env = env
        for name, cell in self.cells.items():
            if cell["type"] in SEQ_CELLS or not cell["type"].startswith("$"):
                continue  # registers and abstract blackboxes have no comb rule
            bits = self.cell(name, env, frozenset())
            for port in ("Y", "Q"):
                for i, net in enumerate(cell["connections"].get(port, [])):
                    if not isinstance(net, str):
                        probe_env[net] = bits[i]
        outs = {field: _word([probe_env[n] if n in probe_env else _bit(n)
                              for n in nets])
                for field, _, nets in self.outputs}
        nxt: dict[str, int] = {}
        for reg in self.regs:
            cell = self.cells[reg["cell"]]
            con = cell["connections"]
            ctype = cell["type"]
            dbits = [probe_env[n] if n in probe_env else _bit(n) for n in con["D"]]
            enable = True
            if ctype in ("$dffe", "$adffe", "$sdffe"):
                en = con["EN"][0]
                polarity = _param(cell, "ENABLE_POLARITY", 1)
                enable = bool(probe_env[en] if en in probe_env else _bit(en)) == bool(polarity)
            value = _word(dbits)
            # Hold before reset: `$adffe` / `$sdffe` give reset priority over EN.
            if not enable:
                value = state[reg["field"]]
            if ctype in ("$adff", "$adffe"):
                arst = con["ARST"][0]
                polarity = _param(cell, "ARST_POLARITY", 0)
                if bool(probe_env[arst] if arst in probe_env else _bit(arst)) == bool(polarity):
                    value = _param(cell, "ARST_VALUE", 0) & ((1 << reg["width"]) - 1)
            elif ctype in ("$sdff", "$sdffe"):
                sync = con["S"][0]
                polarity = _param(cell, "S_POLARITY", 1)
                if bool(probe_env[sync] if sync in probe_env else _bit(sync)) == bool(polarity):
                    value = _param(cell, "S_VALUE", 0) & ((1 << reg["width"]) - 1)
            nxt[reg["field"]] = value & ((1 << reg["width"]) - 1)
        return {"state": nxt, "out": outs}


def _bit(net: Any) -> int:
    if isinstance(net, str) and net in ("0", "1"):
        return int(net)
    raise ValueError(f"x/z or undriven net {net!r}")


def _input_literal(net: _Netlist, values: dict[str, int]) -> str:
    # The emitted `Input` exposes every input port, including the clock;
    # `step` is a clock edge, so the crosscheck drives the clock field with 0.
    fields = [_ident(port) for port, entry in net.ports.items()
              if entry.get("direction") == "input"]
    fields += [f for f, _, _ in net.abstract]
    return "{" + ", ".join(
        f"{f} := {values.get(f, 0)}" for f in sorted(set(fields))) + "}"


def _state_literal(values: dict[str, int]) -> str:
    return "{" + ", ".join(f"{f} := {v}" for f, v in sorted(values.items())) + "}"


_STATUS_RANK = {report_mod.PASS: 0, report_mod.UNKNOWN: 1,
                report_mod.TIMEOUT: 2, report_mod.FAIL: 3}


def _merge_status(current: str | None, new: str | None) -> str | None:
    """FAIL > TIMEOUT > UNKNOWN > PASS, matching audit's aggregation."""
    if new is None:
        return current
    if current is None or _STATUS_RANK[new] > _STATUS_RANK[current]:
        return new
    return current


def _words_per_probe(cfg: dict[str, Any]) -> int:
    """0 = one probe per vector; N > 0 = N output words per probe."""
    raw = cfg.get("words_per_probe", 0)
    if isinstance(raw, bool) or not isinstance(raw, int) or raw < 0:
        raise ValueError("words_per_probe must be a non-negative integer")
    return raw


def _eval_chunks(count: int, words_per_probe: int) -> list[list[int]]:
    """Group one vector's ``#eval`` word indices into sequential probes."""
    if count <= 0:
        return []
    size = count if words_per_probe <= 0 else min(words_per_probe, count)
    return [list(range(start, min(start + size, count)))
            for start in range(0, count, size)]


def _with_max_heartbeats(text: str, max_heartbeats: int | None) -> str:
    """Inject ``set_option maxHeartbeats N`` as the first command of a probe.

    Issue #93: ``None`` returns the model unchanged, so an unconfigured run is
    byte-identical to the old probe.  Lean rejects commands before ``import``
    ("invalid 'import' command, it must be used in the beginning of the file"),
    so the option is placed just after the leading comment / import header.
    The generated model files themselves are never edited.
    """
    if max_heartbeats is None:
        return text
    lines = text.splitlines(keepends=True)
    index = 0
    while index < len(lines):
        stripped = lines[index].strip()
        if not stripped or stripped.startswith("--") or stripped.startswith("import "):
            index += 1
            continue
        break
    lines.insert(index, f"set_option maxHeartbeats {max_heartbeats}\n")
    return "".join(lines)


def run(cfg: dict[str, Any]) -> dict[str, Any]:
    failures: list[str] = []
    checks = 0
    status: str | None = None
    probe_runs = 0
    probe_meta: dict[str, Any] | None = None
    bv_decide_output = ""  # issue #99: first probe with a SAT counterexample
    words_per_probe = 0
    requested_vectors = _VECTORS
    vector_count = _VECTORS
    path = Path(cfg.get("netlist") or "")
    try:
        if not path.is_file():
            raise ValueError(f"netlist image {path} is missing")
        blob = image_cache.load(path)
        pin = cfg.get("sha256")
        if pin and blob.sha256 != pin:
            raise ValueError(f"image sha256 {blob.sha256} != pin {pin}")
        data = blob.json()
        modules = data["modules"]
        module = cfg.get("module")
        if module not in modules:
            module = next(iter(modules)) if len(modules) == 1 else None
        if module is None:
            raise ValueError(f"ambiguous modules {sorted(modules)}")
        net = _Netlist(data, module)
        model = Path(cfg.get("model") or "")
        if not model.is_file():
            raise ValueError(f"generated Lean model {model} is missing")
        text = model.read_text(encoding="utf-8")
        match = re.search(r"^namespace\s+(RTLLink\.Spec\.Gen\.[A-Za-z0-9_.]+)",
                          text, re.M)
        if match is None:
            raise ValueError("generated Lean model has no namespace")
        ns = match.group(1)
        order = ([f"r.{r['field']}.toNat" for r in net.regs]
                 + [f"o.{f}.toNat" for f, _, _ in net.outputs])
        if not order:
            raise ValueError("netlist has no register or output to compare")

        requested_vectors = int(cfg.get("vectors", _VECTORS))
        vector_count = min(max(1, requested_vectors), MAX_VECTORS)
        rng = _lcg(int(cfg.get("seed", 1)))
        vectors: list[dict[str, int]] = []
        for index in range(vector_count):
            values = {field: next(rng) & ((1 << width) - 1)
                      for field, width, _ in net.inputs + net.abstract}
            if net.inputs:
                rst = next((f for f, _, _ in net.inputs if "rst" in f), None)
                if rst:
                    values[rst] = 0 if index == 0 else (1 if index == 1 else values[rst])
                en = next((f for f, _, _ in net.inputs if "en" in f), None)
                if en:
                    values[en] = index % 2
            vectors.append(values)
        assignments: list[tuple[dict, dict]] = []
        # `init` is the reset state in the emitted model, not the zero state.
        state = {}
        for reg in net.regs:
            cell = net.cells[reg["cell"]]
            ctype = cell["type"]
            value = 0
            if ctype in ("$adff", "$adffe"):
                value = _param(cell, "ARST_VALUE", 0)
            elif ctype in ("$sdff", "$sdffe"):
                value = _param(cell, "S_VALUE", 0)
            state[reg["field"]] = value & ((1 << reg["width"]) - 1)
        for values in vectors:
            expected = net.evaluate(state, values)
            assignments.append((expected, values))
            state = expected["state"]

        # Issue #91: one Lean process per probe.  The generated model is tens
        # of MiB; putting every vector's `#eval` in one process consumed ~6 GiB
        # and was OOM-killed on a real 30-cell netlist.  Each probe still carries
        # the model, but evaluates only one vector -- and with `words_per_probe`
        # only a slice of that vector's output words -- per process.
        # Runs stay sequential and LAKE_JOBS=1: parallel parses of a 50 MiB term
        # would multiply peak RSS instead of reducing it.
        env = os.environ.copy()
        elan = str(Path.home() / ".elan" / "bin")
        if elan not in env.get("PATH", ""):
            env["PATH"] = f"{elan}:{env.get('PATH', '')}"
        env["LAKE_JOBS"] = "1"
        timeout_s = int(cfg.get("lean_timeout_s", 300))
        words_per_probe = _words_per_probe(cfg)
        # Issue #93: opt-in heartbeat budget.  `None` keeps every probe byte
        # identical to the old emitter output (Lean's 200000 default applies).
        probe_text = _with_max_heartbeats(
            text, cfg.get("crosscheck_max_heartbeats"))
        with tempfile.TemporaryDirectory(prefix="rtllink-generic-xcheck-") as tmp:
            for i, values in enumerate(vectors):
                state_expr = f"{ns}.init" if i == 0 else _state_literal(
                    assignments[i - 1][0]["state"])
                call = f"({ns}.probe {state_expr} {_input_literal(net, values)})"
                got: list[str] = []
                stopped = False
                for words in _eval_chunks(len(order), words_per_probe):
                    lines = [probe_text]
                    # One scalar per #eval: long List output is line-wrapped
                    # by Lean.  `words` is a chunk of the vector's word indices.
                    for index in words:
                        lines.append(f"#eval {call}.getD {index} 0")
                    # Reuse one file: 32 vectors x a 50 MiB model would
                    # otherwise leave ~1.6 GiB of temporary files behind.
                    probe = Path(tmp) / "Probe.lean"
                    probe.write_text("\n".join(lines) + "\n", encoding="utf-8")
                    probe_runs += 1
                    outcome = _run_probe(
                        probe, env, cfg.get("repo_root") or ROOT, timeout_s)
                    if outcome["status"] != "OK":
                        # Keep the first failed probe's rc/signal structured in
                        # the JSON result, not only in the diagnostic string.
                        if probe_meta is None:
                            probe_meta = {key: outcome[key]
                                          for key in ("returncode", "signal")}
                            diagnostics = outcome.get("diagnostics") or ""
                            if bvcex_mod.has_failure(diagnostics):
                                bv_decide_output = diagnostics
                        status = _merge_status(status, outcome["status"])
                        failures.append(f"crosscheck error: {outcome['message']}")
                        checks += 1
                        stopped = True
                        break
                    if len(outcome["values"]) != len(words):
                        if probe_meta is None:
                            probe_meta = {"returncode": outcome["returncode"],
                                          "signal": outcome["signal"]}
                        status = _merge_status(status, report_mod.UNKNOWN)
                        failures.append(
                            f"crosscheck error: expected {len(words)} probe "
                            f"values for vector {i} words {words}, got "
                            f"{len(outcome['values'])}")
                        checks += 1
                        stopped = True
                        break
                    got.extend(outcome["values"])
                if stopped:
                    # A signal death / timeout / type error is not a proof
                    # result: stop before spending N more Lean invocations.
                    break
                expected = assignments[i][0]
                actual = [int(v) for v in got]
                want = [expected["state"][r["field"]] for r in net.regs]
                want += [expected["out"][f] for f, _, _ in net.outputs]
                checks += 1
                if actual != want:
                    status = _merge_status(status, report_mod.FAIL)
                    failures.append(f"vector {i}: probe {actual} != netlist {want}")
    except Exception as exc:  # noqa: BLE001 - never pass silently
        if os.environ.get("RTLLINK_DEBUG") == "1":
            import traceback
            traceback.print_exc()
        failures.append(f"crosscheck error: {type(exc).__name__}: {exc}")
        checks += 1
        status = _merge_status(status, report_mod.FAIL)
    meta = probe_meta or {"returncode": None, "signal": None}
    out = result(checks, failures, module=cfg.get("module"),
                 vectors=vector_count, vectors_requested=requested_vectors,
                 vectors_capped=vector_count < requested_vectors,
                 status=status or report_mod.PASS, probe_runs=probe_runs,
                 words_per_probe=words_per_probe,
                 probe_returncode=meta["returncode"],
                 probe_signal=meta["signal"])
    if bv_decide_output:  # additive: only a real bv_decide counterexample
        out["lean_output"] = bv_decide_output
    if out["status"] in report_mod.UNRESOLVED:
        out["reason"] = failures[0] if failures else out["status"]
    return out
