#!/usr/bin/env python3
"""Independent, finite-domain cross-check for ``stateful-x-detector``.

This is a stdlib-only re-implementation of the frozen contract's concrete
domain.  It is deliberately independent of the Lean proof and of the emitter:
the four-valued tables, the sticky-X state machine, the reset boundary and the
conservative detector are transcribed from the contract, then checked over
*every* state / input / select combination of the finite domain.

    FourState = {zero, one, x, z}
    XState    = (reg, underRst, muxX)
    Dom       = ("cst", False) | ("cst", True) | "taint" | "top"

The expected false-positive (an X select over two equal known branches gives
an X-free register while the detector still reports ``top``) is a conservative
over-approximation: it is recorded as a counterexample, not counted as a
failure, and a small VCD waveform is emitted for it.  ``sabotage=True`` flips
one mux table behaviour and must make the checker reject the model, so the
normal run can never be vacuous.

Final line of ``main()``: one JSON report line for ``stateful-x-detector``.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import Any, Callable, Dict, List, Optional, Set, Tuple

TASK_ID = "stateful-x-detector"
SCRIPT = "xcheck/stateful-x-detector"

FOUR = ("zero", "one", "x", "z")
BOOLS = (False, True)

# XState = (reg, underRst, muxX); a sampled input is (iv, idata, ordy).
State = Tuple[str, bool, bool]
Input = Tuple[str, str, str]

ROOT = Path(__file__).resolve().parents[2]


# ---- four-valued tables (independent transcription of the LRM one-bit rows) ----

def mux4(c: str, t: str, f: str, *, sabotage: bool = False) -> str:
    """One-bit four-state mux.  With ``sabotage`` an X/Z select wrongly
    resolves to the true branch instead of holding X."""
    if sabotage and c in ("x", "z"):
        return t
    if c == "zero":
        return f
    if c == "one":
        return t
    return t if t == f else "x"


def of_bool(b: bool) -> str:
    return "one" if b else "zero"


def alpha(v: str) -> Optional[bool]:
    return {"zero": False, "one": True}.get(v)


def xfree(v: str) -> bool:
    return alpha(v) is not None


def gamma(dom: Any, v: str) -> bool:
    if dom == "top":
        return True
    if dom == "taint":
        return v in ("zero", "one")
    # dom is ("cst", b)
    return v == of_bool(dom[1])


# ---- the stateful detector (independent re-implementation) ----

def x_step(s: State, i: Input) -> State:
    """One edge: an X register holds X, otherwise the data input is sampled.
    Both the reset-origin flag and the mux-X marker clear on every edge."""
    reg, _under, _mux = s
    return ("x" if reg == "x" else i[1], False, False)


def x_reset(s: State) -> State:
    """Async reset: register X, underRst set, muxX clear (state-insensitive)."""
    return ("x", True, False)


def x_run(inp: Callable[[int], Input], t: int,
          s0: Optional[State] = None) -> State:
    """Replay ``t`` edges from ``s0`` (default: the post-reset known state)."""
    s = ("zero", False, False) if s0 is None else s0
    for n in range(t):
        s = x_step(s, inp(n))
    return s


def x_run_bfs(s0: State, inputs: List[Input], cycles: int) -> Set[State]:
    """Breadth-first replay of xRun: every sampled input at every cycle."""
    seen = {s0}
    frontier = [s0]
    for _ in range(cycles):
        nxt = []
        for s in frontier:
            for i in inputs:
                r = x_step(s, i)
                if r not in seen:
                    seen.add(r)
                    nxt.append(r)
        frontier = nxt
    return seen


def x_det(s: State, *, ignore_mux: bool = False,
          ignore_rst: bool = False) -> Any:
    """Conservative abstract value of the register."""
    reg, under, mux = s
    if (under and not ignore_rst) or (mux and not ignore_mux):
        return "top"
    if reg == "zero":
        return ("cst", False)
    if reg == "one":
        return ("cst", True)
    return "top"


def x_mux(c: str, t: State, f: State, *, mark_x_only: bool = False,
          mark_none: bool = False, sabotage: bool = False) -> State:
    """X-mux of two abstract states; the muxX marker remembers an X/Z select."""
    tr, tu, tm = t
    fr, fu, fm = f
    if mark_none:
        flag = False
    elif mark_x_only:
        flag = c == "x"
    else:
        flag = c in ("x", "z")
    return (mux4(c, tr, fr, sabotage=sabotage), tu and fu, flag)


def all_states() -> Tuple[State, ...]:
    return tuple((reg, under, mux)
                 for reg in FOUR for under in BOOLS for mux in BOOLS)


def all_inputs() -> Tuple[Input, ...]:
    return tuple((iv, idata, ordy)
                 for iv in FOUR for idata in FOUR for ordy in FOUR)


class _Acc:
    """Check accumulator: counts every check and records every failure."""

    def __init__(self) -> None:
        self.checks = 0
        self.failures: List[str] = []

    def check(self, ok: bool, label: str) -> bool:
        self.checks += 1
        if not ok:
            self.failures.append(label)
        return ok

    def equal(self, got: Any, want: Any, label: str) -> bool:
        return self.check(got == want, "%s: got %r, want %r" % (label, got, want))


def _reference_mux4(c: str, t: str, f: str) -> str:
    """The table written out as contract implications, not as mux4 itself."""
    if c == "zero":
        return f
    if c == "one":
        return t
    return t if t == f else "x"


def _check_all(a: _Acc, *, sabotage: bool) -> Optional[Dict[str, Any]]:
    """Run the whole finite-domain check suite; return the witness, if any."""
    states = all_states()
    inputs = all_inputs()

    # --- concrete four-valued table witnesses -------------------------------
    a.equal(mux4("x", "one", "zero", sabotage=sabotage), "x",
            "mux4 .x .one .zero")
    a.equal(mux4("x", "one", "one", sabotage=sabotage), "one",
            "mux4 .x .one .one")
    a.equal(mux4("z", "one", "one", sabotage=sabotage), "one",
            "mux4 .z .one .one")
    a.equal(mux4("zero", "one", "zero", sabotage=sabotage), "zero",
            "mux4 .zero .one .zero")
    a.equal(mux4("one", "one", "zero", sabotage=sabotage), "one",
            "mux4 .one .one .zero")
    a.check(xfree("zero") and xfree("one") and not xfree("x")
            and not xfree("z"), "XFree domain")
    a.check(alpha("zero") is False and alpha("one") is True
            and alpha("x") is None and alpha("z") is None, "alpha domain")
    a.equal(of_bool(False), "zero", "of_bool false")
    a.equal(of_bool(True), "one", "of_bool true")
    a.check(gamma(("cst", False), "zero") and gamma(("cst", True), "one")
            and not gamma(("cst", False), "one")
            and not gamma(("cst", True), "zero"), "gamma concrete domain")
    a.check(gamma("taint", "zero") and gamma("taint", "one")
            and not gamma("taint", "x") and not gamma("taint", "z"),
            "gamma taint domain")
    a.check(gamma("top", "zero") and gamma("top", "one")
            and gamma("top", "x") and gamma("top", "z"), "gamma top domain")

    for c in FOUR:
        for t in FOUR:
            for f in FOUR:
                a.equal(mux4(c, t, f, sabotage=sabotage),
                        _reference_mux4(c, t, f),
                        "mux4 table c=%s t=%s f=%s" % (c, t, f))

    # --- concrete states from the contract's vacuity witness ----------------
    xs: State = ("x", False, False)
    rs: State = ("zero", True, False)
    os_: State = ("one", False, False)
    a.equal(x_det(xs), "top", "detector(reg=.x, underRst=false) = top")
    a.equal(x_det(rs), "top", "detector(reg=.zero, underRst=true) = top")
    a.equal(x_det(os_), ("cst", True), "detector(reg=.one) = cst true")
    a.equal(x_det(("zero", False, False)), ("cst", False),
            "detector(reg=.zero) = cst false")
    a.equal(x_det(("one", False, True)), "top", "detector(muxX) = top")
    a.check(gamma(x_det(os_), os_[0]), "gamma(cst true, one)")
    a.check(gamma(x_det(xs), xs[0]), "gamma(top, x)")

    # --- one-step machine over every state and input ------------------------
    for s in states:
        for i in inputs:
            n = x_step(s, i)
            if s[0] == "x":
                a.check(n[0] == "x", "xStep holds .x at %r / %r" % (s, i))
            else:
                a.check(n[0] == i[1], "xStep samples idata at %r / %r" % (s, i))
            a.check(n[1] is False and n[2] is False,
                    "xStep clears underRst/muxX at %r / %r" % (s, i))

    # --- reset boundary: reset sets X/true, the first edge clears underRst --
    for s in states:
        r = x_reset(s)
        a.equal(r[0], "x", "xReset reg=.x at %r" % (s,))
        a.equal(r[1], True, "xReset underRst=true at %r" % (s,))
        a.equal(r[2], False, "xReset muxX=false at %r" % (s,))
        for i in inputs:
            n = x_step(r, i)
            a.check(n[0] == "x", "X held on first edge after reset %r" % (i,))
            a.check(n[1] is False, "first post-reset edge clears underRst %r" % (i,))
            a.check(n[2] is False, "first post-reset edge clears muxX %r" % (i,))

    # --- one-cycle and multi-cycle sticky hold (BFS replay of xRun) ---------
    def xinp(n: int) -> Input:
        return ("one", "x", "zero") if n == 0 else ("zero", "one", "zero")

    a.equal(x_run(xinp, 1)[0], "x", "xRun at cycle 1 holds X")
    a.equal(x_run(xinp, 2)[0], "x", "xRun_hold at cycle 2")
    for t in range(1, 13):
        a.check(x_run(xinp, t)[0] == "x",
                "xSticky_until_clear holds X at cycle %d" % t)
    a.equal(x_run(lambda n: ("zero", "one", "zero"), 3)[0], "one",
            "xRun from a known stream yields a known bit")
    for s in states:
        if s[0] != "x":
            continue
        for reached in sorted(x_run_bfs(s, list(inputs), 8)):
            a.check(reached[0] == "x",
                    "xRun BFS sticky hold from %r reached %r" % (s, reached))

    # --- detector soundness over the full finite domain ---------------------
    for s in states:
        a.check(gamma(x_det(s), s[0]), "gamma(xDet s, s.reg) at %r" % (s,))
    a.check(x_det(rs, ignore_rst=True) != "top",
            "sabotage: dropping the reset gate breaks the reset witness")
    a.check(x_det(("one", False, True), ignore_mux=True) != "top",
            "sabotage: dropping the mux marker breaks a conservative witness")

    # --- mux soundness: 4 selects x 16 true states x 16 false states --------
    for c in FOUR:
        for t in states:
            for f in states:
                s = x_mux(c, t, f, sabotage=sabotage)
                a.check(gamma(x_det(s), mux4(c, t[0], f[0], sabotage=sabotage)),
                        "mux sound c=%s t=%r f=%r" % (c, t, f))
                s2 = x_mux(c, t, f, mark_x_only=True, sabotage=sabotage)
                a.check(gamma(x_det(s2), mux4(c, t[0], f[0], sabotage=sabotage)),
                        "mux sound (Z unmarked) c=%s t=%r f=%r" % (c, t, f))

    # --- false-positive witnesses: conservative, so not failures -----------
    def fp(c: str, *, mark_x_only: bool = False, mark_none: bool = False
           ) -> Tuple[bool, str, State]:
        s = x_mux(c, os_, os_, mark_x_only=mark_x_only, mark_none=mark_none,
                  sabotage=sabotage)
        reg = mux4(c, "one", "one", sabotage=sabotage)
        return (x_det(s) == "top" and xfree(reg), reg, s)

    witness: Optional[Dict[str, Any]] = None
    for c in ("x", "z"):
        ok, reg, s = fp(c)
        a.check(ok, "false positive at c=.%s (detector top, mux X-free)" % c)
        if witness is None and ok:
            witness = {
                "kind": "conservative stateful-X false positive",
                "select": c,
                "branch_t": "one",
                "branch_f": "one",
                "mux_reg": reg,
                "xfree": xfree(reg),
                "xstate": {"reg": s[0], "underRst": s[1], "muxX": s[2]},
                "detector": x_det(s),
            }

    # --- sabotage sensitivity of the other contract gates ------------------
    def bad_step(s: State, i: Input) -> State:
        reg = "zero" if s[0] == "x" else i[1]
        return (reg, False, False)

    a.check(not all(bad_step(s, i)[0] == "x"
                    for s in states if s[0] == "x" for i in inputs),
            "sabotage: a clearing xStep is detected")
    a.check(not fp("x", mark_none=True)[0],
            "sabotage: ignoring the X select kills the false-positive witness")
    a.check(not fp("z", mark_x_only=True)[0],
            "sabotage: ignoring the Z select kills the Z witness")
    return witness


def _write_vcd(path: Path) -> str:
    """Small human-readable VCD of the conservative false-positive boundary."""
    lines = [
        "$date",
        "   2026-12-06",
        "$end",
        "$version rtllink xcheck $end",
        "$timescale 1ns $end",
        "$scope module xcheck $end",
        "$var wire 1 ! clk $end",
        '$var wire 1 " rst_ni $end',
        "$var wire 1 # sel_x $end",
        "$var wire 1 A branch_t $end",
        "$var wire 1 B branch_f $end",
        "$var wire 1 C reg $end",
        "$var wire 1 D underRst $end",
        "$var wire 1 E muxX $end",
        "$var wire 1 F det_top $end",
        "$upscope $end",
        "$comment",
        " #10 reset: reg=x, underRst=1, detector conservative",
        " #20 first post-reset edge clears underRst, X still held",
        " #30 X select over equal 'one' branches: reg=one (X-free), det_top=1",
        " #50 Z select over equal 'zero' branches: reg=zero, det_top=1",
        "$end",
        "$enddefinitions $end",
        "#0",
        "$dumpvars",
        "0!",
        '1"',
        "0#",
        "0A",
        "0B",
        "0C",
        "0D",
        "0E",
        "0F",
        "$end",
        "#10",
        "1!",
        '0"',
        "xC",
        "1D",
        "1F",
        "#20",
        "0!",
        '1"',
        "0D",
        "#30",
        "1!",
        "x#",
        "1A",
        "1B",
        "1C",
        "1E",
        "#40",
        "0!",
        "0#",
        "0A",
        "0B",
        "0E",
        "0F",
        "#50",
        "1!",
        "z#",
        "0C",
        "1E",
        "1F",
    ]
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("\n".join(lines) + "\n", encoding="utf-8")
    return str(path)


def run(cfg: dict, *, sabotage: bool = False) -> dict:
    """Library entry point: exhaustive check + optional VCD counterexample."""
    a = _Acc()
    witness: Optional[Dict[str, Any]] = None
    try:
        witness = _check_all(a, sabotage=sabotage)
    except Exception as exc:  # a broken model must not crash the CLI
        a.failures.append("xcheck error: %s: %s" % (type(exc).__name__, exc))

    vcd: Optional[str] = None
    if witness is not None and cfg.get("emit_vcd", True):
        try:
            example_dir = cfg.get("example_dir")
            if not example_dir:
                raise ValueError("cfg['example_dir'] is required to emit VCD")
            vcd = _write_vcd(Path(example_dir) / "xcheck_counterexample.vcd")
        except Exception as exc:
            a.failures.append("xcheck VCD error: %s: %s"
                              % (type(exc).__name__, exc))

    passed = not a.failures
    if passed:
        message = "stateful-x-detector: PASS (%d checks" % a.checks
        if witness is not None:
            message += ", 1 conservative counterexample recorded"
        message += ")"
    else:
        message = "stateful-x-detector: FAIL (%d failure(s) out of %d checks)" % (
            len(a.failures), a.checks)
    if sabotage:
        message += " [sabotaged mux4 table]"
    return {
        "ok": passed,
        "pass": passed,
        "checks": a.checks,
        "failures": a.failures,
        "counterexample": witness,
        "vcd": vcd,
        "script": SCRIPT,
        "message": message,
    }


def main() -> int:
    cfg = {
        "repo_root": ROOT,
        "example_dir": ROOT / "examples" / "skid_buffer_x",
        "emit_vcd": True,
        "name": "skid_buffer_x",
        "top": "skid_buffer",
    }
    result = run(cfg)
    print(json.dumps({
        "task_id": TASK_ID,
        "checks": result["checks"],
        "failures": result["failures"],
        "pass": result["pass"],
    }, ensure_ascii=False))
    return 0 if result["pass"] else 1


if __name__ == "__main__":
    sys.exit(main())
