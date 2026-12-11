#!/usr/bin/env python3
"""Issue #99: SAT counterexample recovery from Lean ``bv_decide`` failures.

The pinned toolchain (Lean 4.36) already reconstructs a SAT assignment when
``bv_decide`` proves a false goal.  ``Lean.Meta.Tactic.BVDecide.Main.bvDecide``
throws the message built by ``Counterexample.explainCounterExampleQuality``:

    file.lean:L:C: error: The prover found a counterexample, consider the following assignment:
    x = 15#4
    b = false

No generated Lean code, no ``#eval`` witness search and no trace flag is
needed: the assignment is right there in the diagnostics.  This module parses
that text into the same ``sat_model`` shape the issue #71 VCD writer already
accepts.  A FAIL without a parseable assignment is *undecided*, not a
counterexample, and never produces a waveform.
"""

from __future__ import annotations

import re
from pathlib import Path
from typing import Any

try:
    from rtllink import report as report_mod
    from rtllink import xcheck as xcheck_mod
except ImportError:  # standalone script invocation
    import report as report_mod
    import xcheck as xcheck_mod

MARKER = "The prover found a counterexample"
UNAVAILABLE = "bv_decide_counterexample_unavailable"
KIND = "bv_decide-counterexample"

_ASSIGNMENT = re.compile(r"^([A-Za-z_][A-Za-z0-9_'.]*) *= *(.+?) *$")
_DECIMAL = re.compile(r"^([0-9]+)(?:#([0-9]+))?$")
_HEX = re.compile(r"^0[xX]([0-9a-fA-F]+)(?:#([0-9]+))?$")


def _bits(value: int, width: int) -> list[int]:
    """Return *width* bits, most significant first (VCD bus order)."""
    width = max(1, int(width))
    return [(value >> (width - 1 - index)) & 1 for index in range(width)]


def parse_value(text: str) -> list[int] | None:
    """Parse one Lean pretty-printed assignment value into a VCD bit list.

    Accepts ``N`` (decimal), ``N#W`` / ``0xH#W`` (sized ``BitVec`` literals)
    and ``true`` / ``false`` (Bool).  Anything else is rejected: guessing a
    value would turn an undecided result into a fabricated counterexample.
    """
    word = xcheck_mod.one_line(text)
    low = word.lower()
    if low in ("true", "false"):
        return _bits(1 if low == "true" else 0, 1)
    match = _DECIMAL.fullmatch(word)
    if match:
        number = int(match.group(1))
        width = int(match.group(2)) if match.group(2) else max(1, number.bit_length())
        return _bits(number, width)
    match = _HEX.fullmatch(word)
    if match:
        number = int(match.group(1), 16)
        width = int(match.group(2)) if match.group(2) else max(1, number.bit_length())
        return _bits(number, width)
    return None


def parse_assignments(output: Any) -> dict[str, list[int]]:
    """Extract ``{name: [bit, ...]}`` from Lean bv_decide failure output.

    Only assignments following the exact prover marker are considered; the
    block ends at the first blank or non-assignment line.  A marker without
    assignments yields an empty model, which is *not* a counterexample.
    """
    if not isinstance(output, str) or MARKER not in output:
        return {}
    lines = output.splitlines()
    start = next(index for index, line in enumerate(lines) if MARKER in line) + 1
    model: dict[str, list[int]] = {}
    for line in lines[start:]:
        text = line.strip()
        if not text:
            break
        match = _ASSIGNMENT.fullmatch(text)
        if match is None:
            break
        bits = parse_value(match.group(2))
        if bits is None:
            break
        name = match.group(1)
        if name in model:  # keep the first occurrence, diagnostics can repeat
            continue
        model[name] = bits
    return model


def has_failure(output: Any) -> bool:
    """True when Lean reported a concrete bv_decide counterexample."""
    return isinstance(output, str) and MARKER in output and bool(
        parse_assignments(output))


def _first_line(output: Any) -> str:
    for line in (output or "").splitlines():
        if line.strip():
            return xcheck_mod.one_line(line)[:300]
    return ""


def attach(cfg: dict, detail: dict[str, Any], *, lean_output: Any,
           step: str = "bv_decide", theorem: str = "bv_decide") -> dict[str, Any]:
    """Write ``counterexample.vcd`` for a FAIL and bind it into *detail*.

    Additive on the #71 contract: the record uses the shared writer, the
    example-relative path and the same keys ``report`` / ``signoff`` already
    project.  PASS, SKIP, TIMEOUT and UNKNOWN never reach ``record_vcd``.
    A missing/unparseable assignment leaves the detail untouched, so callers
    that know this was a bv_decide proof can apply the UNKNOWN fallback.
    """
    if not isinstance(detail, dict) or detail.get("status") not in (
            None, report_mod.FAIL):
        return detail
    if detail.get("status") == report_mod.SKIP or detail.get("skipped"):
        return detail
    if detail.get("status") in report_mod.UNRESOLVED:
        return detail
    model = parse_assignments(lean_output)
    if not model:
        return detail

    names = sorted(model)
    signals = [{"name": "fail", "width": 1, "values": [(0, 1)]}]
    signals += xcheck_mod.model_signals(model)
    assignments = [f"{name} = {''.join(str(bit) for bit in model[name])}"
                   for name in names]
    comments = [
        f"bv_decide FAIL: {theorem}",
        "The prover found a counterexample, consider the following assignment:",
        *assignments[:32],
    ]
    sources = xcheck_mod.cell_sources(cfg)
    # Review #104: "no waveform" (emit_vcd=false) is a configuration choice,
    # not "no counterexample".  Record the extraction independently of the
    # write so a genuine FAIL is never downgraded to UNKNOWN just because the
    # VCD was deliberately suppressed.
    detail["sat_model"] = dict(model)
    detail["counterexample_extraction"] = {
        "status": "diagnostics", "marker": MARKER, "variables": names,
        "step": step, "theorem": theorem,
    }
    record = None
    try:
        record = xcheck_mod.record_vcd(
            cfg, kind=KIND, signals=signals, comments=comments, sources=sources,
            path=cfg.get("counterexample_vcd"))
    except Exception as exc:  # a FAIL must not turn into an ERROR
        detail["vcd_error"] = f"{type(exc).__name__}: {exc}"
    if record is not None:
        detail["vcd"] = record["absolute"]
        detail["vcd_sha256"] = record["sha256"]
        detail["counterexample_vcd"] = record
        detail["counterexample_extraction"]["vcd"] = record["path"]
    detail["sources"] = [{"name": name, "src": src}
                         for name, src in sorted(sources.items())]
    existing = [str(item) for item in (detail.get("failures") or [])]
    if not existing:
        existing = [f"bv_decide FAIL: {theorem}: {_first_line(lean_output)}"]
    detail["failures"] = xcheck_mod.annotate_failures(existing, sources)
    return detail


def unavailable(detail: dict[str, Any], *, lean_output: Any,
                step: str = "bv_decide") -> dict[str, Any]:
    """Downgrade an unextractable bv_decide FAIL to UNKNOWN (exit 3).

    No witness is fabricated and no VCD is written.  The root cause is kept
    in ``reason`` and in a structured ``counterexample_extraction`` record.
    """
    if not isinstance(detail, dict):
        return detail
    cause = _first_line(lean_output) or "no bv_decide assignment in Lean diagnostics"
    detail["status"] = report_mod.UNKNOWN
    detail["reason"] = f"{UNAVAILABLE}: {cause}"
    detail["counterexample_extraction"] = {
        "status": "unavailable", "reason": detail["reason"], "step": step,
    }
    return detail


def verify_lean(path: Path, cfg: dict, *, theorem: str = "bv_decide",
                timeout_s: int | None = None,
                repo_root: Path | None = None) -> dict[str, Any]:
    """Typecheck a bv_decide proof file and attach a counterexample on FAIL.

    Uses audit's existing ``run_lean`` / ``classify_lean`` so timeout, signal
    death and tool failure keep their UNKNOWN/TIMEOUT vocabulary instead of
    being mistaken for a false proof.
    """
    from . import audit as audit_mod

    repo_root = Path(repo_root or cfg.get("repo_root") or audit_mod.ROOT)
    rc, wall_s, output = audit_mod.run_lean(Path(path), repo_root, timeout_s)
    lean_status, reason = audit_mod.classify_lean(rc, output)
    detail: dict[str, Any] = {
        "status": report_mod.PASS, "message": "", "elapsed_s": wall_s,
        "lean_output": output, "theorem": theorem, "returncode": rc,
    }
    if lean_status == "fail":
        detail["status"] = report_mod.FAIL
        detail["failures"] = [f"bv_decide FAIL: {theorem}: {_first_line(output)}"]
        attach(cfg, detail, lean_output=output, theorem=theorem)
        # Only an empty assignment means "undecided".  A parsed witness with
        # emit_vcd=false still has counterexample_extraction.status=diagnostics.
        extraction = detail.get("counterexample_extraction") or {}
        if extraction.get("status") != "diagnostics":
            unavailable(detail, lean_output=output)
    elif lean_status == "timeout":
        detail["status"] = report_mod.TIMEOUT
        detail["reason"] = reason or f"lean timed out after {timeout_s} s"
    elif lean_status == "unknown":
        detail["status"] = report_mod.UNKNOWN
        detail["reason"] = reason or "cannot run lake"
    return detail
