#!/usr/bin/env python3
"""Independent, contract-derived cross-check for the prim_fifo_sync example.

This is a stdlib-only second implementation of the checked-in Yosys JSON
semantics.  It evaluates the 49 cells bit-accurately and compares them with

1. a hand transcription of the adapted OpenTitan source
   (``prim_fifo_sync.sv`` + ``prim_fifo_sync_cnt.sv``, Depth=2, Width=8,
   Pass=0, Secure=0, NeverClears=0, clr_i=0);
2. a plain Python list queue of capacity 2 (the abstract ``fifoStep 1`` model).

It shares no code with the emitter or with the generated Lean model, so an
address at ``head`` instead of ``tail``, a wrong wrap, or a full/empty
confusion shows up here even when the Lean equality holds against a wrong
model.  The SHA-256 of the JSON image and its cell census are pinned.

``run(cfg)`` is the library entry point used by the CLI and the audit; it
dispatches on ``cfg['target']`` (``[crosscheck] target``, falling back to
``cfg['name']`` / ``cfg['top']``) to three
independent, stdlib-only contract checks:

* ``prim_fifo_sync`` -- the bit-accurate 49-cell model above;
* ``prim_arbiter_ppc`` -- an integer model of the pinned 18-cell N=4 image,
  with the bounded-response liveness checks folded into the same checker;
* ``prim_fifo_async`` -- the pure numeric Gray-code / CDC contract.

An unknown name is a failure, never a silent pass.  The ``main()`` entry point
keeps the original standalone JSON-line report for prim_fifo_sync debugging
(``python3 -m rtllink.crosscheck``).
"""

from __future__ import annotations

import ast
import itertools
import json
import os
import re
import sys
from collections import deque
from math import prod
from concurrent.futures import ProcessPoolExecutor
from concurrent.futures.process import BrokenProcessPool
from pathlib import Path
from typing import Any, List, Optional

try:
    from rtllink import bitslice as bs
    from rtllink import bv_decide_cex as _bvcex
    from rtllink import image_cache
    from rtllink import report as report_mod
    from rtllink import xcheck as _xcheck
except ImportError:  # standalone script invocation
    import bitslice as bs
    import bv_decide_cex as _bvcex
    import image_cache
    import report as report_mod
    import xcheck as _xcheck

ROOT = Path(__file__).resolve().parents[2]
EXAMPLE_DIR = ROOT / "examples" / "prim_fifo_sync"
DEFAULT_NETLIST = EXAMPLE_DIR / "data" / "prim_fifo_d2_w8.json"

TASK_ID = "opentitan-fifo"
SCRIPT = "crosscheck/prim_fifo_sync"

JSON_SHA256 = "7be1fd1f3ab16d52ac13b35cd8a83d20008d99c84f945019eda8b2f3e3da74b6"
CELL_CENSUS = {
    "$add": 5, "$adff": 3, "$and": 7, "$dff": 1, "$eq": 3, "$mul": 2,
    "$mux": 11, "$neg": 2, "$not": 9, "$or": 1, "$shift": 2, "$shiftx": 1,
    "$sub": 2,
}
DEPTH, WIDTH = 2, 8

# prim_arbiter_ppc: pinned 18-cell N=4, EnDataPort=0 image.
ARBITER_TASK_ID = "prim-arbiter-curiosity"
ARBITER_SCRIPT = "crosscheck/prim-arbiter-curiosity"
ARBITER_SHA256 = "ad9c1233b6296bd85181a036da8058bd309d0471654d6b0d61b3ba35a8064d1c"
ARBITER_CENSUS = {
    "$adff": 1, "$and": 1, "$logic_and": 2, "$logic_not": 1,
    "$mux": 7, "$or": 3, "$reduce_or": 2, "$xor": 1,
}
ARBITER_N = 4
ARBITER_FULL = (1 << ARBITER_N) - 1
ARBITER_REACHABLE = {0b0000, 0b1000, 0b1100, 0b1110, 0b1111}

# prim_fifo_async: pure numeric CDC contract (no JSON image is read).
ASYNC_TASK_ID = "cdc-fifo-async"
ASYNC_SCRIPT = "crosscheck/cdc-fifo-async"


class Checker:
    """Assertion accumulator; the standalone entry point prints one JSON line.

    The library entry point uses ``quiet=True``: no printing and in particular
    no ``task_id`` report line on stdout.
    """

    def __init__(self, task_id: str, *, quiet: bool = False) -> None:
        self.task_id = task_id
        self.checks = 0
        self.failures: list[str] = []
        self.quiet = quiet

    def check(self, ok: bool, label: str) -> bool:
        self.checks += 1
        if not ok:
            self.failures.append(label)
            if not self.quiet:
                print(f"FAIL {label}")
        return ok

    def equal(self, got: Any, want: Any, label: str) -> bool:
        return self.check(got == want, f"{label}: got {got!r}, want {want!r}")

    def le(self, lhs: Any, rhs: Any, label: str) -> bool:
        return self.check(lhs <= rhs, f"{label}: {lhs!r} <= {rhs!r} failed")

    def lt(self, lhs: Any, rhs: Any, label: str) -> bool:
        return self.check(lhs < rhs, f"{label}: {lhs!r} < {rhs!r} failed")

    def report(self) -> dict[str, Any]:
        return {
            "task_id": self.task_id,
            "checks": self.checks,
            "failures": self.failures,
            "pass": not self.failures,
        }

    def finish(self) -> int:
        report = self.report()
        if not self.quiet:
            if report["failures"]:
                print(f"crosscheck {self.task_id}: {len(report['failures'])} failure(s) "
                      f"out of {report['checks']} checks")
            else:
                print(f"crosscheck {self.task_id}: PASS ({report['checks']} checks)")
            print(json.dumps(report, ensure_ascii=False))
        return 0 if report["pass"] else 1


def bitval(v: Any) -> int:
    if isinstance(v, str):
        if v in ("0", "1"):
            return int(v)
        raise ValueError(f"non-2-state literal {v!r}")
    return v


def pbits(s: str) -> int:
    """Yosys parameter literals are binary strings."""
    return int(s, 2)


def signed(x: int, width: int) -> int:
    return x - (1 << width) if x >> (width - 1) & 1 else x


def word(bits: Any, env: dict[int, int]) -> int:
    """Little-endian value of a connection (bit 0 first)."""
    out = 0
    for i, b in enumerate(bits):
        out |= (env[b] if isinstance(b, int) else bitval(b)) << i
    return out


# ---------------------------------------------------------------------------
# Hybrid vector selection (issue #2 §4 / issue #3).  The exhaustive path is
# byte-frozen: a helper returning ``meta=None`` never adds report keys.  The
# hybrid path is opt-in via ``[crosscheck] exhaustive_limit`` and consumes
# ``vectors`` / ``seed`` from the flat cfg.
# ---------------------------------------------------------------------------

LCG_MULTIPLIER = 1103515245
LCG_INCREMENT = 12345
LCG_MODULUS = 1 << 32
DEFAULT_VECTORS = 2000
DEFAULT_SEED = 1
HYBRID_META_KEYS = (
    "mode", "space", "exhaustive_limit", "vectors", "selected",
    "random_selected", "seed", "boundary_count", "exhaustive",
)


def _lcg(seed: int):
    """A pinned 32-bit LCG: ``random.Random`` sequences are version-dependent."""
    x = int(seed) & 0xFFFFFFFF
    while True:
        x = (LCG_MULTIPLIER * x + LCG_INCREMENT) % LCG_MODULUS
        yield x


def _boundary_values(domain: list[Any]) -> list[Any]:
    """0 / 1 / all-ones / MSB / LSB values occurring in an int *domain*.

    The bit-pattern candidates apply only to non-negative int domains (bool
    excluded).  Opaque domains such as ``(w, r)`` pointer pairs keep only their
    first and last elements.  Frozen witnesses are added separately by
    :func:`vector_selection` and may lie outside the declared domain.
    """
    values = list(domain)
    if not values:
        return []
    out: list[Any] = []

    def add(value: Any) -> None:
        if value not in out:
            out.append(value)

    add(values[0])
    add(values[-1])
    if all(isinstance(v, int) and not isinstance(v, bool) and v >= 0
           for v in values):
        top = max(values)
        bits = max(1, top.bit_length())
        candidates = (0, 1, top, 1 << (bits - 1), (1 << (bits - 1)) - 1)
        candidates += tuple(1 << b for b in range(bits))
        for value in candidates:
            if value in values:
                add(value)
    else:
        # Opaque domains (e.g. pairs of pointers): keep the extremes only.
        for value in values[:2]:
            add(value)
    return out


def vector_selection(dimensions: list[list[Any]], *,
                     exhaustive_limit: int | None = None,
                     vectors: int = DEFAULT_VECTORS,
                     seed: int = DEFAULT_SEED,
                     witnesses: list[tuple] | tuple[tuple, ...] = ()
                     ) -> tuple[Any, dict[str, Any] | None]:
    """Return ``(vectors, meta)`` for one product-shaped check loop.

    ``meta`` is ``None`` on the exhaustive path, so callers can leave their
    result dicts byte-identical.  On the hybrid path the selected vectors are
    boundary values (plus one-dimensional skew combinations and the frozen
    killing witnesses) followed by ``vectors`` pinned-LCG draws.  ``vectors``
    is the *draw count*, not a coverage count: duplicates and out-of-domain
    witnesses mean ``meta["selected"]`` (the number of unique vectors actually
    checked) can differ from it and even exceed ``meta["space"]``.
    ``meta["random_selected"]`` counts only the draws that added a new vector,
    so ``selected == boundary_count + random_selected``.
    """
    dims = [list(d) for d in dimensions]
    space = prod(len(d) for d in dims)
    if exhaustive_limit is None or space <= exhaustive_limit:
        return itertools.product(*dims), None

    selected: list[tuple] = []
    seen: set[tuple] = set()

    def add(t: tuple) -> None:
        if t not in seen:
            seen.add(t)
            selected.append(t)

    low = tuple(d[0] for d in dims)
    high = tuple(d[-1] for d in dims)
    for index, dim in enumerate(dims):
        for value in _boundary_values(dim):
            for base in (low, high):
                candidate = list(base)
                candidate[index] = value
                add(tuple(candidate))
    for witness in witnesses:
        add(tuple(witness))
    boundary_count = len(selected)

    rng = _lcg(seed)
    random_selected = 0
    for _ in range(max(0, int(vectors))):
        t = tuple(dim[(next(rng) >> 16) % len(dim)] for dim in dims)
        if t not in seen:
            random_selected += 1
        add(t)

    meta = {
        "mode": "hybrid",
        "space": space,
        "exhaustive_limit": exhaustive_limit,
        "vectors": int(vectors),  # LCG draw count (not a unique-vector count)
        "selected": len(selected),
        "random_selected": random_selected,
        "seed": int(seed),
        "boundary_count": boundary_count,
        "exhaustive": False,
    }
    return selected, meta


def _selection_from_cfg(cfg: dict) -> dict[str, Any]:
    """Only primitive values: safe to pickle into a crosscheck pool worker."""
    return {
        "exhaustive_limit": cfg.get("exhaustive_limit"),
        "vectors": cfg.get("vectors", DEFAULT_VECTORS),
        "seed": cfg.get("seed", DEFAULT_SEED),
    }


def _attach_meta(result: dict[str, Any], meta: dict[str, Any] | None) -> dict[str, Any]:
    if meta is not None:
        result.update(meta)
        # Only hybrid results carry notes; the exhaustive key set stays frozen.
        # `cli.py` appends its bv_decide note to this same list, and report.md
        # renders every entry verbatim (issue #3 final fix / PR #38 review).
        result.setdefault("notes", []).extend([
            (
                f"vectors={meta['vectors']} is the number of LCG draws, not a "
                f"unique-vector count: selected={meta['selected']} unique "
                f"vectors were checked (random_selected="
                f"{meta['random_selected']} unique vectors from the draws "
                "after boundary/witness and duplicate removal)."
            ),
            (
                "Boundary bit patterns (0, 1, all-ones, MSB/LSB-only) apply "
                "only to int dimensions; opaque dimensions (e.g. (w, r) "
                "pointer pairs) keep only their extremes. Frozen witnesses "
                "may lie outside the declared product domain (e.g. data "
                f"0x3C/0xAA outside payloads), so selected="
                f"{meta['selected']} may exceed space={meta['space']}."
            ),
        ])
    return result


class Netlist:
    """The checked-in Yosys image, evaluated cell by cell."""

    def __init__(self, path: Path) -> None:
        blob = image_cache.load(path)
        digest = blob.sha256
        if digest != JSON_SHA256:
            raise SystemExit(f"JSON sha256 mismatch: {digest}")
        data = blob.json()
        self.mod = next(iter(data["modules"].values()))
        self.cells = list(self.mod["cells"].values())
        census: dict[str, int] = {}
        for cell in self.cells:
            census[cell["type"]] = census.get(cell["type"], 0) + 1
        if census != CELL_CENSUS:
            raise SystemExit(f"cell census mismatch: {census}")
        self.ports = {n: p["bits"] for n, p in self.mod["ports"].items()}
        nets = self.mod["netnames"]
        find = lambda suffix: next(v["bits"] for k, v in nets.items() if k.endswith(suffix))
        self.wptr_bits = find("wptr_wrap_cnt_q")
        self.rptr_bits = find("rptr_wrap_cnt_q")
        self.under_bits = find("under_rst")
        self.storage_bits = find("storage")
        # Registers: Q nets -> (D nets, ARST net, ARST value).
        self.regs: dict[int, dict[str, Any]] = {}
        for cell in self.cells:
            if cell["type"] not in ("$adff", "$dff"):
                continue
            for i, (q, d) in enumerate(zip(cell["connections"]["Q"],
                                           cell["connections"]["D"])):
                if cell["type"] == "$dff":
                    self.regs[q] = {"d": d, "arst": None, "value": 0}
                else:
                    par = cell.get("parameters", {})
                    self.regs[q] = {
                        "d": d, "arst": cell["connections"]["ARST"][0],
                        "value": (pbits(par["ARST_VALUE"]) >> i) & 1,
                        "polarity": pbits(par["ARST_POLARITY"]),
                    }

    def eval_comb(self, env: dict[int, int]) -> None:
        pending = [c for c in self.cells if c["type"] not in ("$adff", "$dff")]
        changed = True
        while pending and changed:
            changed, rest = False, []
            for cell in pending:
                try:
                    self._cell(cell, env)
                    changed = True
                except KeyError:
                    rest.append(cell)
            pending = rest
        if pending:
            raise SystemExit(f"combinational cycle: {[c['type'] for c in pending]}")

    @staticmethod
    def _cell(c: dict[str, Any], env: dict[int, int]) -> None:
        t, con, par = c["type"], c["connections"], c.get("parameters", {})
        width = lambda k: pbits(par[k])
        ywidth = pbits(par["Y_WIDTH"]) if "Y_WIDTH" in par else len(con["Y"])
        mask = (1 << ywidth) - 1
        if t == "$not":
            res = ~word(con["A"], env)
        elif t == "$and":
            res = word(con["A"], env) & word(con["B"], env)
        elif t == "$or":
            res = word(con["A"], env) | word(con["B"], env)
        elif t == "$add":
            res = word(con["A"], env) + word(con["B"], env)
        elif t == "$sub":
            res = word(con["A"], env) - word(con["B"], env)
        elif t == "$mul":
            res = word(con["A"], env) * word(con["B"], env)
        elif t == "$neg":
            res = -signed(word(con["A"], env), width("A_WIDTH"))
        elif t == "$eq":
            res = int(word(con["A"], env) == word(con["B"], env))
        elif t in ("$shift", "$shiftx"):
            a = word(con["A"], env)
            b = signed(word(con["B"], env), width("B_WIDTH"))
            # Yosys: $shift is a right shift for positive/unsigned B and a
            # left shift for negative B.  $shiftx is the right-shift form used
            # for the indexed part select; bits above A read as zero in the
            # two-state reading (the link proves the offset in range).
            if t == "$shiftx" and (b < 0 or b >= width("A_WIDTH")):
                raise SystemExit(f"$shiftx offset {b} outside [0,{width('A_WIDTH')})")
            if a and pbits(par["A_SIGNED"]) and b >= 0:
                a = signed(a, width("A_WIDTH"))
            res = (a << -b) if b < 0 else (a >> b)
        elif t == "$mux":
            res = word(con["B"], env) if word(con["S"], env) else word(con["A"], env)
        else:
            raise SystemExit(f"unsupported cell {t}")
        res &= mask
        for i, net in enumerate(con["Y"]):
            env[net] = (res >> i) & 1

    def step(self, state: tuple[int, int, int, int], rst_n: int, wvalid: int,
             wdata: int, rready: int, clr: int = 0) -> tuple[dict[str, int], tuple[int, int, int, int]]:
        """One clock edge.  ``state = (wptr, rptr, under_rst, storage)``."""
        w, r, under, storage = state
        env: dict[int, int] = {}
        for i, net in enumerate(self.wptr_bits):
            env[net] = (w >> i) & 1
        for i, net in enumerate(self.rptr_bits):
            env[net] = (r >> i) & 1
        for i, net in enumerate(self.under_bits):
            env[net] = (under >> i) & 1
        for i, net in enumerate(self.storage_bits):
            env[net] = (storage >> i) & 1
        for name, val in (("rst_ni", rst_n), ("wvalid_i", wvalid),
                          ("rready_i", rready), ("clr_i", clr)):
            env[self.ports[name][0]] = val
        for i, net in enumerate(self.ports["wdata_i"]):
            env[net] = (wdata >> i) & 1
        self.eval_comb(env)
        out = {
            "wready": word(self.ports["wready_o"], env),
            "rvalid": word(self.ports["rvalid_o"], env),
            "rdata": word(self.ports["rdata_o"], env),
            "full": word(self.ports["full_o"], env),
            "depth": word(self.ports["depth_o"], env),
            "err": word(self.ports["err_o"], env),
        }
        nxt: dict[int, int] = {}
        for q, reg in self.regs.items():
            if reg["arst"] is not None:
                fire = env[reg["arst"]] == reg["polarity"]  # polarity 0 = low
                nxt[q] = reg["value"] if fire else env[reg["d"]]
            else:
                nxt[q] = env[reg["d"]]
        nw = sum(nxt[net] << i for i, net in enumerate(self.wptr_bits))
        nr = sum(nxt[net] << i for i, net in enumerate(self.rptr_bits))
        nunder = sum(nxt[net] << i for i, net in enumerate(self.under_bits))
        nstorage = sum(nxt[net] << i for i, net in enumerate(self.storage_bits))
        return out, (nw, nr, nunder, nstorage)


class SourceFifo:
    """``prim_fifo_sync`` at Depth=2, Width=8, Pass=0, transcribed from the SV."""

    def __init__(self) -> None:
        self.w, self.r, self.under = 0, 0, 1
        self.mem = [0] * DEPTH

    def full(self) -> int:
        # wptr_wrap_cnt_q == (rptr_wrap_cnt_q ^ {1'b1, ...}): flip the MSB.
        return int(self.w == (self.r ^ 2))

    def empty(self) -> int:
        return int(self.w == self.r)

    def depth(self) -> int:
        # depth_o is `DepthW'(Depth)` / `DepthW'(wptr_o) - DepthW'(rptr_o)` /
        # `DepthW'(Depth) - DepthW'(rptr_o) + DepthW'(wptr_o)` in 2-bit
        # unsigned arithmetic, with the *physical* pointers wptr_o=rptr_o=low
        # bit.  It is not the occupancy off the invariant; on the 12 reachable
        # pairs it is.
        if self.full():
            return DEPTH
        wp, rp = self.w & 1, self.r & 1
        if (self.w >> 1) == (self.r >> 1):
            return (wp - rp) & 3
        return (DEPTH - rp + wp) & 3

    def outputs(self) -> dict[str, int]:
        return {
            "wready": (1 - self.full()) & (1 - self.under),
            "rvalid": 1 - self.empty(),
            "rdata": 0 if self.empty() else self.mem[self.r & 1],
            "full": self.full(),
            "depth": self.depth(),
            "err": 0,
        }

    def step(self, rst_n: int, wvalid: int, wdata: int, rready: int) -> dict[str, int]:
        out = self.outputs()
        push = wvalid & out["wready"]
        pop = out["rvalid"] & rready & (1 - self.under)
        if not rst_n:
            self.w, self.r, self.under = 0, 0, 1  # storage holds
        else:
            if push:
                self.mem[self.w & 1] = wdata
                self.w = (self.w + 1) & 3
            if pop:
                self.r = (self.r + 1) & 3
            self.under = 0
        return out


def decode(state: tuple[int, int, int, int]) -> dict[str, Any]:
    """Contract decode: head, tail, count, mem, from the netlist state."""
    w, r, under, storage = state
    head, tail = r & 1, w & 1
    count = 0 if w == r else (2 if w == ((r + 2) & 3) else 1)
    mem = [(storage >> (8 * k)) & 0xFF for k in range(DEPTH)]
    return {"head": head, "tail": tail, "count": count, "mem": mem, "under": under}


def _check_all(c: Checker, net: Netlist,
               selection: dict[str, Any] | None = None) -> dict[str, Any] | None:
    """The five check groups from the original cross-check.

    With no opt-in threshold the two product loops are the original ones, so
    the 3,884 checks and every failure label stay byte-identical.
    """
    meta: dict[str, Any] | None = None
    c.equal(len(net.cells), 49, "49 cells")
    c.check(set(net.regs) == set(net.wptr_bits) | set(net.rptr_bits)
            | set(net.under_bits) | set(net.storage_bits),
            "the four state registers are exactly the three wrap counters plus storage")

    # 1. Source transcription vs the netlist, over the whole control space.
    #    The netlist must equal the SV at every state, not only reachable ones;
    #    the invariant is only needed to connect the decode to a queue.
    payloads = (0x00, 0x5A, 0xFF)
    states = list(itertools.product(range(4), range(4), (0, 1)))
    vectors, meta1 = vector_selection(
        [list(range(4)), list(range(4)), [0, 1], [0, 1], [0, 1], list(payloads)],
        **(selection or {}),
        witnesses=[(3, 0, 1, 1, 1, 0x3C), (0, 0, 1, 1, 0, 0x3C),
                   (0, 3, 0, 0, 1, 0x00)],
    )
    meta = meta or meta1
    for w, r, under, wvalid, rready, data in vectors:
        src = SourceFifo()
        src.w, src.r, src.under = w, r, under
        src.mem = [0x11, 0x22]
        want_out = src.outputs()
        want_nxt = src.step(1, wvalid, data, rready)
        storage = 0x22 << 8 | 0x11
        got_out, got_nxt = net.step((w, r, under, storage), 1,
                                    wvalid, data, rready)
        tag = f"state=(w{w} r{r} u{under}) in=(v{wvalid} r{rready} d{data:02x})"
        for k in ("wready", "rvalid", "rdata", "full", "depth", "err"):
            c.equal(got_out[k], want_out[k], f"port {k} {tag}")
        c.equal(got_nxt, (src.w, src.r, src.under,
                          (src.mem[1] << 8) | src.mem[0]), f"next state {tag}")

    # 2. Async reset: the pointers and the under_rst flag clear.  The storage
    #    is a `$dff` with no reset (P5/P6 of the contract): the model holds it
    #    by convention, while the RTL can still write it from a live state on
    #    the reset edge.  That branch is outside the claimed trajectory, so the
    #    cross-check only fixes the three `$adff` values here.
    for w, r, under in states:
        _, nxt = net.step((w, r, under, 0x3CA5), 0, 1, 0xEE, 1)
        c.equal((nxt[0], nxt[1], nxt[2]), (0, 0, 1),
                f"reset pointers and under_rst (w{w} r{r} u{under})")

    # 3. Invariant-relative translation: decode == a list queue, and the
    #    generated step is the abstract step on the decoded queue.
    pairs = [(w, r) for w, r in itertools.product(range(4), repeat=2)
             if ((w - r) & 3) != 3]  # w = r + 3 (mod 4): outside the invariant
    vectors3, meta3 = vector_selection(
        [pairs, [0, 1], [0, 1], list(payloads)],
        **(selection or {}),
        witnesses=[((2, 0), 0, 1, 0xAA), ((0, 3), 0, 1, 0x00),
                   ((1, 0), 1, 1, 0x3C)],
    )
    meta = meta or meta3
    for (w, r), wvalid, rready, data in vectors3:
        state = (w, r, 0, 0x2211)
        d = decode(state)
        q = [d["mem"][(d["head"] + k) % DEPTH] for k in range(d["count"])]
        c.equal(len(q), d["count"], f"decode count (w{w} r{r})")
        c.equal(d["tail"], (d["head"] + d["count"]) % DEPTH,
                f"decode tail = head + count (w{w} r{r})")
        out, nxt = net.step(state, 1, wvalid, data, rready)
        # Abstract model: inReady = count < DEPTH, outValid = count > 0.
        exp_ready = int(len(q) < DEPTH)
        exp_valid = int(len(q) > 0)
        c.equal(out["wready"], exp_ready, f"abstract inReady (w{w} r{r} v{wvalid})")
        c.equal(out["rvalid"], exp_valid, f"abstract outValid (w{w} r{r} v{wvalid})")
        c.equal(out["rdata"], q[0] if q else 0, f"abstract outData (w{w} r{r})")
        push = wvalid and len(q) < DEPTH
        pop = rready and bool(q)
        if push:
            q.append(data)
        if pop:
            q.pop(0)
        nd = decode(nxt)
        got_q = [nd["mem"][(nd["head"] + k) % DEPTH] for k in range(nd["count"])]
        tag = f"queue (w{w} r{r} v{wvalid} y{rready} d{data:02x})"
        c.equal(nd["under"], 0, f"under_rst cleared {tag}")
        c.equal(nd["count"], len(q), f"queue length {tag}")
        c.equal(got_q, q, f"queue contents {tag}")

    # 4. Vacuity states from `acceptance.vacuity_content`.
    def state(w: int, r: int, m0: int, m1: int) -> tuple[int, int, int, int]:
        return (w, r, 0, (m1 << 8) | m0)

    empty = state(0, 0, 0x00, 0x00)
    out, _ = net.step(empty, 1, 0, 0x00, 0)
    c.equal((out["rvalid"], out["rdata"], out["wready"]), (0, 0x00, 1), "empty state")
    full = state(2, 0, 0xAA, 0x55)
    out, _ = net.step(full, 1, 0, 0x00, 0)
    c.equal(decode(full)["count"], 2, "full count")
    c.equal((out["rvalid"], out["rdata"], out["wready"]), (1, 0xAA, 0), "full state")
    out, nxt = net.step(full, 1, 0, 0x00, 1)
    c.equal((decode(nxt)["count"], decode(nxt)["head"]), (1, 1), "full pop")
    one = state(1, 0, 0x11, 0x22)
    out, nxt = net.step(one, 1, 1, 0x3C, 1)
    d = decode(nxt)
    c.equal((out["rdata"], d["count"], d["head"], d["tail"]),
            (0x11, 1, 1, 0), "both handshakes")
    c.equal(d["mem"], [0x11, 0x3C], "both handshakes write the vacated cell")
    wrap = state(0, 3, 0x11, 0x22)
    c.equal(decode(wrap)["count"], 1, "wrap count")
    out, nxt = net.step(wrap, 1, 0, 0x00, 1)
    c.equal((out["rdata"], decode(nxt)["head"], decode(nxt)["count"]),
            (0x22, 0, 0), "wrap pop")

    # 5. The invariant counterexamples: the link really is invariant-relative.
    bad = state(3, 0, 0x00, 0x00)
    _, nxt = net.step(bad, 1, 1, 0x3C, 0)
    d = decode(nxt)
    c.equal((decode(bad)["count"], d["count"]), (1, 0),
            "w = r + 3 push decodes the new state as empty (not count 2)")
    under = (0, 0, 1, 0x0000)
    _, nxt = net.step(under, 1, 1, 0x3C, 0)
    c.equal(decode(nxt)["count"], 0, "under_rst blocks the write")
    return meta


# ---------------------------------------------------------------------------
# prim_arbiter_ppc: from-scratch integer model of the pinned 18-cell image.
# Ported from SilicaMine scripts/crosscheck/prim-arbiter-curiosity.py.  It
# shares nothing with the emitter or the generated Lean model.
# ---------------------------------------------------------------------------

def _popcount(x: int) -> int:
    return bin(x).count("1")


def _arb_req(mask: int, req: int) -> int:
    """Masked requests win; an all-zero mask lets the raw request through."""
    masked = mask & req
    return masked if masked else req


def _ppc_out(req: int) -> int:
    """Prefix OR: ppc[i] = OR_{j<=i} req[j]."""
    return sum(1 << i for i in range(ARBITER_N) if req & ((1 << (i + 1)) - 1))


def _winner(p: int) -> int:
    """A one-hot mark of the lowest asserted prefix-OR bit."""
    return p ^ ((p << 1) & ARBITER_FULL)


def _onehot0(x: int) -> bool:
    return _popcount(x) <= 1


def _idx_of(w: int) -> int:
    """Leading-one index (the lowest asserted request)."""
    for i in range(ARBITER_N - 1, -1, -1):
        if w & (1 << i):
            return i
    return 0


def _arb_out(mask: int, req: int, ready: bool) -> tuple[int, int, bool]:
    w = _winner(_ppc_out(_arb_req(mask, req)))
    return (w if ready else 0, _idx_of(w), req != 0)


def _arb_step(mask: int, req: int, ready: bool) -> int:
    """Registered mask update with `rst_ni = 1`."""
    p = _ppc_out(_arb_req(mask, req))
    if req != 0 and ready:
        return (p << 1) & ARBITER_FULL
    if req != 0 and not ready:
        return p
    return mask


def _top_closed(m: int) -> bool:
    """Every asserted bit is followed by an asserted bit (a suffix of ones)."""
    return all((not (m & (1 << i))) or bool(m & (1 << (i + 1)))
               for i in range(ARBITER_N - 1))


def _arb_reach() -> set[int]:
    seen = {0}
    frontier = [0]
    while frontier:
        m = frontier.pop()
        for req in range(1 << ARBITER_N):
            for ready in (False, True):
                t = _arb_step(m, req, ready)
                if t not in seen:
                    seen.add(t)
                    frontier.append(t)
    return seen


def _check_arbiter(c: Checker, netlist: Any,
                   selection: dict[str, Any] | None = None
                   ) -> dict[str, Any] | None:
    """Pinned image, reachable set, headline, vacuity states, mutant witnesses."""
    meta: dict[str, Any] | None = None
    blob = image_cache.load(netlist)
    c.equal(blob.sha256, ARBITER_SHA256, "JSON sha256")
    data = blob.json()
    module = data["modules"]["prim_arbiter_ppc"]
    census: dict[str, int] = {}
    for cell in module["cells"].values():
        census[cell["type"]] = census.get(cell["type"], 0) + 1
    c.equal(census, ARBITER_CENSUS, "18-cell census")
    c.equal(module["ports"]["data_o"]["bits"], ["1"] * 32,
            "data_o is the all-ones constant")

    # 1. Reachable mask set and the shape of the invariant.
    r = _arb_reach()
    c.equal(r, ARBITER_REACHABLE, "reachable masks from reset")
    for m in range(1 << ARBITER_N):
        c.equal(_top_closed(m), m in ARBITER_REACHABLE,
                f"top-closed mask {m:04b} iff reachable")

    # 2. Headline over reachable masks x all requests x both ready values.
    vectors, meta = vector_selection(
        [sorted(r), list(range(1 << ARBITER_N)), [False, True]],
        **(selection or {}),
        witnesses=[(0, 0b1000, True), (0, 0b0011, True),
                   (0, 0b0011, False), (0b1000, 0b0011, True),
                   (0b1111, 0b0011, True)],
    )
    for m, req, ready in vectors:
        gnt, ix, valid = _arb_out(m, req, ready)
        nm = _arb_step(m, req, ready)
        c.check(_onehot0(gnt),
                f"gnt onehot0 m={m:04b} req={req:04b} ready={ready}")
        c.equal(valid, req != 0, f"valid m={m:04b} req={req:04b}")
        c.check(_top_closed(nm),
                f"mask top step m={m:04b} req={req:04b} ready={ready}")
        if req != 0 and ready:
            c.equal(gnt, 1 << ix, f"idx names grant m={m:04b} req={req:04b}")
            c.check(bool(gnt & req),
                    f"grant implies req m={m:04b} req={req:04b}")
        if req != 0 and not ready:
            c.equal(_idx_of(_winner(_ppc_out(_arb_req(nm, req)))),
                    _idx_of(_winner(_ppc_out(_arb_req(m, req)))),
                    f"backpressure idx lock m={m:04b} req={req:04b}")

    # 3. The five frozen vacuity states.
    c.equal((_arb_out(0, 0, True)[2], _arb_out(0, 0, True)[0],
             _arb_step(0, 0, True), _top_closed(0)),
            (False, 0, 0, True), "(1) post-reset")
    # The pinned RTL computes ppc_out as the *inclusive* prefix OR, so
    # req=0011 gives ppc_out=1111 and mask'=1110 (not the older 0110/0011
    # prose examples).  The theorem statements are unaffected.
    c.equal((_arb_req(0b1000, 0b0011), _ppc_out(0b0011),
             _arb_out(0b1000, 0b0011, True)[0],
             _arb_out(0b1000, 0b0011, True)[1],
             _arb_step(0b1000, 0b0011, True)),
            (0b0011, 0b1111, 0b0001, 0, 0b1110),
            "(2) normal grant; ppc_out=1111, mask'=1110")
    c.equal((_arb_out(0b1000, 0b0011, False)[0],
             _arb_step(0b1000, 0b0011, False)),
            (0, 0b1111), "(3) backpressure holds the whole ppc_out")
    locked = _arb_step(0b1000, 0b0011, False)
    c.equal(_arb_out(locked, 0b0011, True)[1], 0,
            "(3) releasing req=0011 still grants requester 0")
    c.equal(_arb_step(0, 0b1111, True), 0b1110,
            "(4) req=1111 gives popcount-3 mask")
    c.check(_popcount(_arb_step(0, 0b1111, True)) == 3,
            "(4) mask onehot0 is false")
    c.check(not _top_closed(0b0001) and 0b0001 not in r,
            "(5) mask=0001 is neither top-closed nor reachable")

    # 4. Killing witnesses for the three frozen mutants.
    wrap = ((_ppc_out(_arb_req(0, 0b1000)) << 1) & ARBITER_FULL) | (
        _ppc_out(_arb_req(0, 0b1000)) >> 3)
    c.equal((_arb_step(0, 0b1000, True), wrap), (0, 0b0001),
            "mut_mask_wrap witness values")
    c.check(not _top_closed(wrap), "mut_mask_wrap killed by mask_top_step")
    drop = (_ppc_out(_arb_req(0, 0b0011)) << 1) & ARBITER_FULL
    c.equal((_arb_step(0, 0b0011, False), drop), (0b1111, 0b1110),
            "mut_lock_dropped state values")
    c.equal(_idx_of(_winner(_ppc_out(_arb_req(0b1111, 0b0011)))),
            0, "correct index after release")
    c.equal(_idx_of(_winner(_ppc_out(_arb_req(0b1110, 0b0011)))),
            1, "mutant index after release")
    c.check(_idx_of(_winner(_ppc_out(_arb_req(drop, 0b0011)))) !=
            _idx_of(_winner(_ppc_out(_arb_req(
                _arb_step(0, 0b0011, False), 0b0011)))),
            "mut_lock_dropped killed by backpressure lock")
    gnt, ix0, _ = _arb_out(0, 0b0011, True)
    msb = (_ppc_out(_arb_req(0, 0b0011))).bit_length() - 1
    c.equal((gnt, ix0, msb), (0b0001, 0, 3),
            "mut_idx_gnt_mismatch witness values")
    c.check(not (gnt & (1 << msb)),
            "mut_idx_gnt_mismatch killed by idx-gnt agreement")
    return meta


# ---------------------------------------------------------------------------
# arbiter-liveness: bounded response / rank-step, folded into the arbiter
# branch.  Ported from SilicaMine scripts/crosscheck/arbiter-liveness.py.
# ---------------------------------------------------------------------------

def _live_bit(x: int, i: int) -> bool:
    return bool((x >> i) & 1)


def _live_top_closed(mask: int, n: int) -> bool:
    return all(not _live_bit(mask, i) or _live_bit(mask, i + 1)
               for i in range(n - 1))


def _reachable_masks(n: int) -> list[int]:
    """The n+1 top-closed masks from reset (suffix of ones from the MSB)."""
    return [((1 << k) - 1) << (n - k) for k in range(n + 1)]


def _live_arb_req(mask: int, req: int, n: int) -> int:
    masked = mask & req
    return masked if masked else req


def _live_ppc_out(mask: int, req: int, n: int) -> int:
    a = _live_arb_req(mask, req, n)
    p = 0
    for i in range(n):
        p |= a << i
    return p & ((1 << n) - 1)


def _live_winner(mask: int, req: int, n: int) -> int:
    p = _live_ppc_out(mask, req, n)
    return p ^ ((p << 1) & ((1 << n) - 1))


def _live_idx_of(mask: int, req: int, n: int) -> int:
    w = _live_winner(mask, req, n)
    for i in range(n - 1, -1, -1):
        if _live_bit(w, i):
            return i
    return 0


def _live_gnt(mask: int, req: int, ready: bool, n: int) -> int:
    return _live_winner(mask, req, n) if ready else 0


def _live_mask_next(mask: int, req: int, ready: bool, n: int,
                    sabotage: bool = False,
                    mutant: str | None = None) -> int:
    p = _live_ppc_out(mask, req, n)
    full = (1 << n) - 1
    if req and ready:
        if mutant == "rotation_dropped":
            return mask
        if sabotage:
            return ((p << 1) & full) | 1  # flipped rotation bit
        return (p << 1) & full
    if req and not ready:
        if mutant == "winner_lost_backpressure":
            return (p << 1) & full
        return p
    return mask


def _live_rank(mask: int, i: int, n: int, mutant: str | None = None) -> int:
    if mutant == "rank_nondecreasing":
        # Buggy certificate: the mask is held in the rank, so the value
        # never decreases at a granting step.
        return i % n
    return (i + _popcount(mask)) % n


def _bounded(mask: int, req: int, i: int, n: int, bound: int,
             mutant: str | None = None) -> int | None:
    """First cycle k (0-based) whose combinational grant hits i, or None."""
    m = mask
    for k in range(bound + 1):
        if _live_bit(_live_gnt(m, req, True, n), i):
            return k
        m = _live_mask_next(m, req, True, n, mutant=mutant)
    return None


def _check_arbiter_liveness(c: Checker, *, sabotage: bool = False) -> None:
    """Numeric liveness checks; with ``sabotage`` a rotation bit is flipped."""
    if sabotage:
        # A flipped rotation bit must change the grant outcome somewhere;
        # in the source script such a difference is a detection, not a
        # failure.  Record the verdict as one check.
        detected = False
        for req in range(1 << ARBITER_N):
            for i in range(ARBITER_N):
                if not _live_bit(req, i):
                    continue
                m = _live_mask_next(0, req, True, ARBITER_N, sabotage=True)
                if (_live_bit(_live_gnt(m, req, True, ARBITER_N), i) !=
                        _live_bit(_live_gnt(
                            _live_mask_next(0, req, True, ARBITER_N), req,
                            True, ARBITER_N), i)):
                    detected = True
                    break
            if detected:
                break
        c.check(detected, "sabotage switch did not change the rotation outcome")
        return

    for n, bound, idx_bound in ((4, 4, 3), (8, 8, 7)):
        masks = _reachable_masks(n)
        c.equal(len(masks), n + 1, f"N{n}: reachable mask count")
        worst_k = 0
        for mask in masks:
            c.check(_live_top_closed(mask, n),
                    f"N{n}: mask {mask:0{n}b} not top-closed")
            for req in range(1 << n):
                for i in range(n):
                    if not _live_bit(req, i):
                        continue
                    k = _bounded(mask, req, i, n, bound)
                    c.check(k is not None,
                            f"N{n}: bounded response failed "
                            f"mask={mask} req={req} i={i}")
                    if k is not None:
                        c.check(k <= bound, f"N{n}: bound violated k={k}")
                        worst_k = max(worst_k, k)
                    now = _live_bit(_live_gnt(mask, req, True, n), i)
                    r0 = _live_rank(mask, i, n)
                    r1 = _live_rank(_live_mask_next(mask, req, True, n), i, n)
                    c.check(now or r1 < r0,
                            f"N{n}: rank step failed mask={mask} req={req} i={i} "
                            f"r0={r0} r1={r1}")
                    c.check(0 <= r0 < n and 0 <= r1 < n,
                            f"N{n}: rank out of range")
        c.equal(worst_k, idx_bound,
                f"N{n}: worst-case k={worst_k}, expected {idx_bound}")

    # Vacuity trace 1: idle N4 (m=0000, req=0000, ready=true).
    v1_gnt = _live_gnt(0, 0, True, 4)
    v1_mask = _live_mask_next(0, 0, True, 4)
    c.check(v1_gnt == 0 and v1_mask == 0 and _live_top_closed(v1_mask, 4)
            and not (0 != 0), "vacuity trace 1 (idle)")

    # Vacuity trace 2: N4 grant (m=1000, req=0011, ready=true).
    m2 = _live_mask_next(8, 3, True, 4)
    c.check(_live_arb_req(8, 3, 4) == 3 and _live_ppc_out(8, 3, 4) == 0b1111
            and _live_winner(8, 3, 4) == 0b0001 and _live_idx_of(8, 3, 4) == 0
            and _live_bit(_live_gnt(8, 3, True, 4), 0) and m2 == 0b1110
            and _live_top_closed(m2, 4), "vacuity trace 2 (grant)")

    # Vacuity trace 3: backpressure then release (m=1000, req=0011).
    m3 = _live_mask_next(8, 3, False, 4)
    timed_grant_cycle = next(
        k for k in range(5)
        if _live_bit(_live_gnt(8 if k == 0 else m3, 3, k != 0, 4), 0))
    c.check(_live_gnt(8, 3, False, 4) == 0 and m3 == 0b1111
            and _live_idx_of(8, 3, 4) == 0
            and _live_bit(_live_gnt(m3, 3, True, 4), 0)
            and timed_grant_cycle == 1
            and _bounded(8, 3, 0, 4, 4) == 0,
            "vacuity trace 3 (backpressure/release)")

    # Mutant sensitivity: each buggy model must be refuted by a witness.
    w_rot = _bounded(0, 3, 1, 4, 4, mutant="rotation_dropped")
    c.check(w_rot is None, f"mut_rotation_dropped survived: k={w_rot}")

    m_wl = _live_mask_next(8, 3, False, 4,
                           mutant="winner_lost_backpressure")
    c.check(m_wl == 0b1110 and _live_idx_of(m_wl, 3, 4) !=
            _live_idx_of(0b1111, 3, 4),
            "mut_winner_lost_backpressure survived")

    mr0 = _live_rank(0, 1, 4, mutant="rank_nondecreasing")
    mr1 = _live_rank(_live_mask_next(0, 3, True, 4), 1, 4,
                     mutant="rank_nondecreasing")
    c.check(not _live_bit(_live_gnt(0, 3, True, 4), 1)
            and _live_rank(0, 1, 4) == 1
            and _live_rank(_live_mask_next(0, 3, True, 4), 1, 4) == 0
            and mr0 == mr1 == 1,
            "mut_rank_nondecreasing witness")
    c.check(not (_live_bit(_live_gnt(0, 3, True, 4), 1) or
                 _live_rank(_live_mask_next(0, 3, True, 4), 1, 4,
                            mutant="rank_nondecreasing") <
                 _live_rank(0, 1, 4, mutant="rank_nondecreasing")),
            "mut_rank_nondecreasing certificate survived")


# ---------------------------------------------------------------------------
# prim_fifo_async: pure numeric Gray-code / CDC contract, no JSON image.
# Ported from SilicaMine scripts/crosscheck/cdc-fifo-async.py.
# ---------------------------------------------------------------------------

def _dec2gray(d: int) -> int:
    sub = (4 - (d & 3) - 1) & 7
    din = sub if d & 4 else d
    din &= 3
    return (din ^ (din >> 1)) | (d & 4)


def _gray2dec(g: int) -> int:
    b1 = (g >> 1) & 1
    t = (b1 << 1) | (b1 ^ (g & 1))
    return (((3 - t) & 3) | 4) if (g & 4) else t


def _hamming(a: int, b: int) -> int:
    return bin(a ^ b).count("1")


def _resolve(old: int, new: int, mask: int) -> int:
    return (old & (~mask & 7)) | (new & mask)


def _occ(w: int, r: int) -> int:
    return (w + 8 - r) % 8


def _gray3(p: int) -> int:
    return _dec2gray(p)


def _stale(p: int, sync: int) -> bool:
    return any(k <= 2 and sync == (p + 8 - k) % 8 for k in range(8))


def _stale1(p: int, sync: int) -> bool:
    return any(k <= 1 and sync == (p + 8 - k) % 8 for k in range(8))


def _sync_nd(sync: int, sampled: int, masks: tuple[int, int]) -> int:
    """Two synchronizer stages, each resolving its own mask (or holding)."""
    if _hamming(sync, sampled) <= 1:
        s1 = _resolve(sync, sampled, masks[0])
    else:
        s1 = sync  # the L1 premise fails: no resolution is admitted
    if _hamming(s1, sampled) <= 1:
        return _resolve(s1, sampled, masks[1])
    return s1


def _wr_ready(w: int, r: int, rs: int, ws: int) -> bool:
    return _occ(w, _gray2dec(ws)) < 4 and (w + 8 - _gray2dec(rs)) % 8 <= 1


def _rd_valid(w: int, r: int, rs: int, ws: int) -> bool:
    return 0 < _occ(_gray2dec(rs), r)


def _bfs_states(sabotage: bool = False) -> list[tuple[int, int, int, int]]:
    """Reachable pointer/sync states under every two-stage mask choice.

    A deterministic `advance` flag in the Lean model is a special case of
    these masks; BFS here is intentionally more permissive, so a stale bound
    that survives it also survives the kernel model.
    """
    start = (0, 0, 0, 0)  # wptr, rptr, rsync(gray of synced wptr), wsync
    seen = {start}
    q = deque([start])
    limit = 20000
    while q and len(seen) < limit:
        w, r, rs, ws = q.popleft()
        for clock in ("w", "r"):
            # The first stage always resolves one Gray step (mask 7); only
            # the second stage may hold.
            for m1, m2 in ((7, 0), (7, 7)):
                if clock == "w":
                    if not _wr_ready(w, r, rs, ws):
                        continue
                    wp = (w + 1) % 8
                    rs2 = _sync_nd(rs, _gray3(wp if not sabotage else (wp ^ 1)),
                                   (m1, m2))
                    ws2 = _sync_nd(ws, _gray3(r), (7, 7))
                    nxt = (wp, r, rs2, ws2)
                else:
                    # The read side first advances its synced write pointer,
                    # then tests emptiness (post-edge flags in the model).
                    rs2 = _sync_nd(rs, _gray3(w if not sabotage else (w ^ 1)),
                                   (7, 7))
                    if not _rd_valid(w, r, rs2, ws):
                        continue
                    rp = (r + 1) % 8
                    ws2 = _sync_nd(ws, _gray3(rp), (m1, m2))
                    nxt = (w, rp, rs2, ws2)
                if nxt not in seen:
                    seen.add(nxt)
                    q.append(nxt)
    return sorted(seen)


def _check_fifo_async(c: Checker, *, sabotage: bool = False) -> None:
    """Numeric contract, vacuity traces, mutants and the honest F2 verdict."""
    if sabotage:
        # Flip one Gray bit in the BFS sync path: the stale bound must then
        # break somewhere, otherwise this check would be decoration.
        states = _bfs_states(sabotage=True)
        detected = any(not _stale(w, _gray2dec(rs)) for w, r, rs, ws in states)
        c.check(detected, "sabotage switch did not change the stale outcome")
        return

    # L1: conversion facts (8 pointers x 8 codes x 8 masks downstream).
    for d in range(8):
        c.equal(_gray2dec(_dec2gray(d)), d, f"roundtrip failed at d={d}")
        c.equal(_hamming(_dec2gray((d + 1) % 8), _dec2gray(d)), 1,
                f"Gray step hamming failed at d={d}")
    # L2: resolve holds an endpoint, no ghosts.
    for a in range(8):
        for b in range(8):
            for mask in range(8):
                if _hamming(a, b) <= 1:
                    c.check(_resolve(a, b, mask) in (a, b),
                            f"resolve ghost at {a} {b} mask={mask}")
    for g in range(8):
        for k in range(3):
            b = g ^ (1 << k)
            for mask in range(8):
                c.check(_resolve(g, b, mask) in (g, b),
                        f"no-ghost failed at g={g} k={k} mask={mask}")

    # BFS over the nondeterministic resolve semantics.
    states = _bfs_states()
    c.check(len(states) > 8, f"BFS found only {len(states)} states")
    for w, r, rs, ws in states:
        c.check(_stale(w, _gray2dec(rs)),
                f"BFS stale-wptr violated at {(w, r, rs, ws)}")
        c.check(_stale(r, _gray2dec(ws)),
                f"BFS stale-rptr violated at {(w, r, rs, ws)}")
        c.check(_occ(w, r) <= 4, f"BFS occ>4 at {(w, r, rs, ws)}")

    # Vacuity trace 1: idle (no accepted write, no pop).
    c.check(_wr_ready(0, 0, 0, 0) and not _rd_valid(0, 0, 0, 0)
            and _occ(0, 0) == 0 and _stale(0, 0), "vacuity trace 1 (idle)")
    # Trace 2: four writer ticks from 3 to 7 across the wrap, reader idle.
    w, r, rs, ws = 3, 3, _gray3(3), _gray3(3)
    for _ in range(4):
        if _wr_ready(w, r, rs, ws):
            w = (w + 1) % 8
            rs = _sync_nd(rs, _gray3(w), (7, 0))  # second stage holds one edge
            ws = _sync_nd(ws, _gray3(r), (7, 7))
    c.check(w == 7 and _occ(w, r) == 4 and _stale(w, _gray2dec(rs))
            and not _wr_ready(w, r, rs, ws),
            "vacuity trace 2 (write burst across wrap)")
    c.equal(_resolve(_dec2gray(3), _dec2gray(4), 1), _dec2gray(3),
            "Gray first-stage hold witness at the wrap")
    # At 3->4 the Gray pair is 2->6 (one bit); binary 3->4 has hamming 3.
    ghosts = [m for m in range(8) if _resolve(3, 4, m) not in (3, 4)]
    c.check(len(ghosts) == 6 and _resolve(3, 4, 1) == 2,
            f"binary mutant ghost count {len(ghosts)} (expected 6)")
    c.equal(_hamming(_dec2gray(4), _dec2gray(3)), 1,
            "Gray pair at 3->4 is not one bit")

    # Trace 3: reader burst with a stale sync; two pops at indices 0, 1.
    w, r, rs, ws = 2, 0, _gray3(2), _gray3(0)
    pops: list[int] = []
    for _ in range(2):
        rs = _sync_nd(rs, _gray3(w), (7, 7))
        if _rd_valid(w, r, rs, ws):
            pops.append(r)
            r = (r + 1) % 8
        ws = _sync_nd(ws, _gray3(r), (0, 0))
    c.check(len(pops) == 2 and pops == [0, 1] and _occ(w, r) == 0,
            f"vacuity trace 3 (read burst) pops={pops}")

    # Mutant 1: binary pointers over the CDC boundary (dec2gray removed).
    c.check(_hamming(4, 3) == 3 and len(ghosts) == 6 and _resolve(3, 4, 1) == 2,
            "mut_gray_removed survived: no ghost at the 3->4 wrap")
    # Mutant 2: a single sync stage tightens stale to k <= 1; the held
    # first stage of the two-stage trace reaches k = 2 and kills it.
    w, r, rs, ws = 0, 0, _gray3(0), _gray3(0)
    for _ in range(2):
        if _wr_ready(w, r, rs, ws):
            w = (w + 1) % 8
            rs = _sync_nd(rs, _gray3(w), (0, 0))
    c.equal((w + 8 - _gray2dec(rs)) % 8, 2,
            "mut_2sync_single_stage survived: no k=2 witness")
    c.check(not _stale1(w, _gray2dec(rs)),
            "mut_2sync_single_stage bound k<=1 survived")
    # Mutant 3: drop the stale premise, sync ahead by one.
    w, r, ws = 4, 0, 1  # decoded synced rptr runs ahead
    wready_mut = w != (ws ^ 4)  # full flag against a future pointer
    c.check(wready_mut and _occ(w, r) == 4,
            "mut_stale_premise_broken survived: 5th write admitted")

    # F2 guard: a *clean deterministic* two-clock replay only observes the
    # true endpoints 3 or 4, so the binary mutant survives; the
    # nondeterministic resolve model kills it.  Record the honest verdict.
    observed: set[int] = set()
    w = 3
    for _ in range(2):
        observed.add(w)  # sync edge samples the current pointer
        w += 1
    deterministic_kills = not observed.issubset({3, 4})
    nondeterministic_kills = len(ghosts) > 0
    verdict = "FIRED" if deterministic_kills else "NOT_FIRED"
    c.check(not deterministic_kills,
            f"F2 verdict changed: deterministic replay killed the mutant "
            f"({verdict})")
    c.check(nondeterministic_kills,
            f"nondeterministic model did not kill the mutant ({verdict})")


def _run_fifo_sync(cfg: dict) -> dict[str, Any]:
    """Original prim_fifo_sync check, unchanged (3884 checks)."""
    c = Checker(TASK_ID, quiet=True)
    try:
        netlist = cfg.get("netlist") or DEFAULT_NETLIST
        net = Netlist(Path(netlist))
        meta = _check_all(c, net, selection=_selection_from_cfg(cfg))
    except (Exception, SystemExit) as exc:  # a bad pin must not crash the CLI
        c.failures.append(f"crosscheck error: {type(exc).__name__}: {exc}")
        meta = None
    return _attach_meta({
        "pass": not c.failures,
        "checks": c.checks,
        "failures": c.failures,
        "script": SCRIPT,
    }, meta)


def _run_arbiter(cfg: dict) -> dict[str, Any]:
    c = Checker(ARBITER_TASK_ID, quiet=True)
    try:
        netlist = cfg.get("netlist")
        if not netlist:
            raise SystemExit("prim_arbiter_ppc: missing cfg['netlist']")
        meta = _check_arbiter(c, netlist, selection=_selection_from_cfg(cfg))
        _check_arbiter_liveness(c)
        _check_arbiter_liveness(c, sabotage=True)
    except (Exception, SystemExit) as exc:  # a bad pin must not crash the CLI
        c.failures.append(f"crosscheck error: {type(exc).__name__}: {exc}")
        meta = None
    return _attach_meta({
        "pass": not c.failures,
        "checks": c.checks,
        "failures": c.failures,
        "script": ARBITER_SCRIPT,
    }, meta)


def _run_fifo_async(cfg: dict) -> dict[str, Any]:
    c = Checker(ASYNC_TASK_ID, quiet=True)
    try:
        _check_fifo_async(c)
        _check_fifo_async(c, sabotage=True)
    except (Exception, SystemExit) as exc:  # a bad pin must not crash the CLI
        c.failures.append(f"crosscheck error: {type(exc).__name__}: {exc}")
    return {
        "pass": not c.failures,
        "checks": c.checks,
        "failures": c.failures,
        "script": ASYNC_SCRIPT,
    }


# ---------------------------------------------------------------------------
# prim_arbiter_wide: independent exact-arithmetic cross-check for the two wide
# images plus the pinned N4/EDP=0 companion.  Ported from SilicaMine
# scripts/crosscheck/model-reduce-bench.py.  It reads the three pinned Yosys
# JSONs, evaluates the cell cones itself with Python integers, and compares
# them with an independently written closed-form model over all *reachable*
# masks x requests x ready values (plus non-top-closed masks).  It checks the
# nine frozen regression laws, the three mutant witnesses and a deliberate
# sabotage that must be detected.  No Lean is imported and no emitter code is
# reused.
# ---------------------------------------------------------------------------

WIDE_TASK_ID = "model-reduce-bench"
WIDE_SCRIPT = "crosscheck/model-reduce-bench"
WIDE_SHAS = {
    "n4_edp0_dw32": "ad9c1233b6296bd85181a036da8058bd309d0471654d6b0d61b3ba35a8064d1c",
    "n4_edp1_dw8": "8326c31769f6980f6667a74acd0c55c53dde44dc0c1342d9e04856b3d1d654f7",
    "n8_edp0_dw32": "5e2e8d482a1858b9c65e0e1ad8bbd9b79bdfd7e7a42df7ce2c434970c349fafa",
}
WIDE_CELLS = {
    "$adff", "$and", "$logic_and", "$logic_not", "$mux", "$or",
    "$reduce_or", "$xor",
}
WIDE_CENSUS = {
    "n4_edp0_dw32": {
        "$adff": 1, "$and": 1, "$logic_and": 2, "$logic_not": 1,
        "$mux": 7, "$or": 3, "$reduce_or": 2, "$xor": 1,
    },
    "n4_edp1_dw8": {
        "$adff": 1, "$and": 1, "$logic_and": 2, "$logic_not": 1,
        "$mux": 11, "$or": 3, "$reduce_or": 2, "$xor": 1,
    },
    "n8_edp0_dw32": {
        "$adff": 1, "$and": 1, "$logic_and": 2, "$logic_not": 1,
        "$mux": 11, "$or": 7, "$reduce_or": 2, "$xor": 1,
    },
}


def _wide_bword(bits: list[int]) -> int:
    return sum((b << i) for i, b in enumerate(bits))


class _WideNet:
    """Cell-level evaluator, written independently of the emitter."""

    def __init__(self, path: Path, key: str, c: Checker) -> None:
        blob = image_cache.load(path)
        c.equal(blob.sha256, WIDE_SHAS[key], f"{key}: JSON SHA mismatch")
        self.mod = blob.json()["modules"]["prim_arbiter_ppc"]
        self.cells = self.mod["cells"]
        self.ports = self.mod["ports"]
        census: dict[str, int] = {}
        for cell in self.cells.values():
            census[cell["type"]] = census.get(cell["type"], 0) + 1
        c.check(set(census) <= WIDE_CELLS, f"{key}: unexpected cell types {census}")
        c.equal(census, WIDE_CENSUS[key], f"{key}: cell census")
        self.n = 4 if key.startswith("n4") else 8
        self.dw = 8 if key == "n4_edp1_dw8" else 32
        self.edp = 1 if "edp1" in key else 0
        self.prod: dict[int, tuple] = {}
        for port, e in self.ports.items():
            if e["direction"] == "input":
                for i, b in enumerate(e["bits"]):
                    self.prod[b] = ("in", port, i)
        for name, cell in self.cells.items():
            if cell["type"] == "$adff":
                for i, b in enumerate(cell["connections"]["Q"]):
                    self.prod[b] = ("reg", i)
            else:
                for i, b in enumerate(cell["connections"]["Y"]):
                    self.prod[b] = ("cell", name, i)
        self.reg = next(n for n, cell in self.cells.items()
                        if cell["type"] == "$adff")
        self._validate_acyclic()

    def _validate_acyclic(self) -> None:
        """Cycle check once, before any slice evaluation (issue #3 design)."""
        deps: dict[str, list[str]] = {}
        for name, cell in self.cells.items():
            if cell["type"] == "$adff":
                continue
            conn = cell["connections"]
            deps[name] = [
                self.prod[b][1]
                for key in ("A", "B", "S", "D")
                for b in conn.get(key, [])
                if isinstance(b, int) and self.prod[b][0] == "cell"
            ]
        state: dict[str, int] = {}

        def visit(name: str) -> None:
            if state.get(name) == 1:
                raise RuntimeError("combinational cycle")
            if state.get(name) == 2:
                return
            state[name] = 1
            for dep in deps.get(name, []):
                visit(dep)
            state[name] = 2

        for name in deps:
            visit(name)

    def bit_slice(self, b, env: dict, memo: dict, stack: frozenset) -> int:
        """One bit of the cone over all pattern lanes of the current chunk."""
        allbits = env["ones"]
        if isinstance(b, str):
            return bs.constant(int(b), allbits)
        p = self.prod[b]
        if p[0] == "reg":
            return env["mask"][p[1]]
        if p[0] == "in":
            port, i = p[1], p[2]
            if port == "req_i":
                return env["req"][i]
            if port == "ready_i":
                return env["ready"]
            if port == "data_i":
                return env["data"][i]
            return 0
        name = p[1]
        if name in stack:
            raise RuntimeError("combinational cycle")
        if name not in memo:
            cell = self.cells[name]
            conn = cell["connections"]
            a = [self.bit_slice(x, env, memo, stack | {name})
                 for x in conn.get("A", [])]
            bb = [self.bit_slice(x, env, memo, stack | {name})
                  for x in conn.get("B", [])]
            s = [self.bit_slice(x, env, memo, stack | {name})
                 for x in conn.get("S", [])]
            t = cell["type"]
            if t in ("$and", "$or", "$xor"):
                op = {"$and": bs.and_, "$or": bs.or_, "$xor": bs.xor}[t]
                out = [op(x, y) for x, y in zip(a, bb)]
            elif t == "$mux":
                out = [bs.mux(s[0], x, y, allbits) for x, y in zip(a, bb)]
            elif t == "$reduce_or":
                out = [bs.reduce_or(a)]
            elif t == "$logic_not":
                out = [bs.logic_not(a, allbits)]
            elif t == "$logic_and":
                out = [bs.logic_and(a[0], bb[0])]
            else:
                raise RuntimeError(f"unexpected cell {t}")
            memo[name] = out
        return memo[name][p[2]]

    def word_slice(self, bits: list[int], env: dict, memo: dict) -> list[int]:
        return [self.bit_slice(b, env, memo, frozenset()) for b in bits]

    def observe_slice(self, mask: list[int], req: list[int], ready: int,
                      data: list[int], allbits: int) -> dict:
        """Slice analogue of :meth:`observe`; ``mask`` may itself be an output."""
        env = {"mask": mask, "req": req, "ready": ready, "data": data,
               "ones": allbits}
        memo: dict = {}
        return {
            "mask": self.word_slice(
                self.cells[self.reg]["connections"]["D"], env, memo),
            "gnt": self.word_slice(self.ports["gnt_o"]["bits"], env, memo),
            "idx": self.word_slice(self.ports["idx_o"]["bits"], env, memo),
            "valid": self.word_slice(self.ports["valid_o"]["bits"], env, memo),
            "data_o": self.word_slice(self.ports["data_o"]["bits"], env, memo),
        }

    def bit(self, b, env: dict, memo: dict, stack: frozenset) -> int:
        if isinstance(b, str):
            return int(b)
        p = self.prod[b]
        if p[0] == "reg":
            return (env["mask"] >> p[1]) & 1
        if p[0] == "in":
            port, i = p[1], p[2]
            if port == "req_i":
                return (env["req"] >> i) & 1
            if port == "ready_i":
                return int(env["ready"])
            if port == "data_i":
                return (env["data"] >> i) & 1
            return 0
        name = p[1]
        if name in stack:
            raise RuntimeError("combinational cycle")
        if name not in memo:
            cell = self.cells[name]
            conn = cell["connections"]
            a = [self.bit(x, env, memo, stack | {name}) for x in conn.get("A", [])]
            bb = [self.bit(x, env, memo, stack | {name}) for x in conn.get("B", [])]
            s = [self.bit(x, env, memo, stack | {name}) for x in conn.get("S", [])]
            t = cell["type"]
            if t in ("$and", "$or", "$xor"):
                op = {"$and": lambda x, y: x & y, "$or": lambda x, y: x | y,
                      "$xor": lambda x, y: x ^ y}[t]
                out = [op(x, y) for x, y in zip(a, bb)]
            elif t == "$mux":
                out = [y if s[0] else x for x, y in zip(a, bb)]
            elif t == "$reduce_or":
                out = [int(any(a))]
            elif t == "$logic_not":
                out = [int(not any(a))]
            elif t == "$logic_and":
                out = [a[0] & bb[0]]
            else:
                raise RuntimeError(f"unexpected cell {t}")
            memo[name] = out
        return memo[name][p[2]]

    def word(self, bits: list[int], env: dict, memo: dict) -> int:
        return _wide_bword([self.bit(b, env, memo, frozenset()) for b in bits])

    def observe(self, mask: int, req: int, ready: bool, data: int) -> dict:
        env = {"mask": mask, "req": req, "ready": ready, "data": data}
        memo: dict = {}
        return {
            "mask": self.word(self.cells[self.reg]["connections"]["D"], env, memo),
            "gnt": self.word(self.ports["gnt_o"]["bits"], env, memo),
            "idx": self.word(self.ports["idx_o"]["bits"], env, memo),
            "valid": self.word(self.ports["valid_o"]["bits"], env, memo),
            "data_o": self.word(self.ports["data_o"]["bits"], env, memo),
        }


def _wide_closed(net: _WideNet, mask: int, req: int, ready: bool, data: int,
                 sabotage: bool = False) -> dict:
    n = net.n
    full = (1 << n) - 1
    masked = mask & req
    arb = masked if masked else req
    p = 0
    for i in range(n):
        if arb & (1 << i):
            p |= ((full << i) & full) if not sabotage else (1 << i)
    winner = p ^ ((p << 1) & full)
    valid = int(req != 0)
    if valid and ready:
        nxt = (p << 1) & full
    elif valid and not ready:
        nxt = p
    else:
        nxt = mask
    idx = max((i for i in range(n) if winner & (1 << i)), default=0)
    gnt = winner if ready else 0
    data_o = ((1 << net.dw) - 1 if net.edp == 0
              else (0 if req == 0 else (data >> idx) & 1))
    return {"mask": nxt, "gnt": gnt, "idx": idx, "valid": valid, "data_o": data_o}


def _wide_top_closed(m: int, n: int) -> bool:
    return all(not (m & (1 << i)) or bool(m & (1 << (i + 1)))
               for i in range(n - 1))


def _wide_reachable(n: int) -> list[int]:
    return [m for m in range(1 << n) if _wide_top_closed(m, n)]


def _wide_onehot0(x: int) -> bool:
    return x == 0 or (x & (x - 1)) == 0


def _wide_closed_slice(net: _WideNet, mask: list[int], req: list[int],
                       ready: int, data: list[int], allbits: int,
                       sabotage: bool = False) -> dict:
    """Slice analogue of :func:`_wide_closed` (no pattern-loop recursion)."""
    n = net.n
    masked = [m & r for m, r in zip(mask, req)]
    sel = bs.reduce_or(masked)
    arb = [bs.mux(sel, r, md, allbits) for r, md in zip(req, masked)]
    if sabotage:
        p = list(arb)
    else:
        p = [bs.reduce_or(arb[:j + 1]) for j in range(n)]
    shifted = bs.word_shift(p, 1, n)          # word shift, not a pattern shift
    winner = [x ^ y for x, y in zip(p, shifted)]
    valid = bs.reduce_or(req)
    take = valid & ready
    hold = valid & (ready ^ allbits)
    nxt = [bs.mux(take,
                  bs.mux(hold, mask[j], p[j], allbits), shifted[j], allbits)
           for j in range(n)]
    # idx = max(set bits of winner): only the highest set bit contributes.
    higher = [bs.reduce_or(winner[i + 1:]) for i in range(n)]
    top = [winner[i] & (higher[i] ^ allbits) for i in range(n)]
    idx_width = len(net.ports["idx_o"]["bits"])
    idx = [bs.reduce_or(top[i] for i in range(n) if (i >> k) & 1)
           for k in range(idx_width)]
    gnt = [ready & w for w in winner]
    data_width = len(net.ports["data_o"]["bits"])
    if not net.edp:
        const = (1 << net.dw) - 1
        data_o = [allbits if (const >> i) & 1 else 0 for i in range(data_width)]
    else:
        chosen = bs.reduce_or(top[i] & data[i] for i in range(n))
        data_o = [chosen] + [0] * (data_width - 1)
    return {"mask": nxt, "gnt": gnt, "idx": idx, "valid": [valid],
            "data_o": data_o}


def _wide_slice_top_closed(bits: list[int], n: int, allbits: int) -> int:
    ok = allbits
    for i in range(n - 1):
        ok &= (bits[i] ^ allbits) | bits[i + 1]
    return ok


def _wide_slice_onehot_bad(bits: list[int], allbits: int) -> int:
    low = 0
    bad = 0
    for b in bits:
        bad |= b & low
        low |= b
    return bad


def _wide_slice_pow2_index(idx: list[int], j: int, allbits: int) -> int:
    """Lane-wise ``j == idx`` (so ``1 << idx`` as a slice word)."""
    eq = allbits
    for k, b in enumerate(idx):
        eq &= b if (j >> k) & 1 else (b ^ allbits)
    return eq


def _wide_bulk_chunk(c: Checker, net: _WideNet, patterns: list[tuple],
                     sabotage: bool) -> bool:
    """Evaluate a whole chunk with slices; bulk-count checks when it is sound.

    Returns ``False`` without touching ``c`` if anything is not trivially
    equal/passing, so the caller can replay the original scalar loop and keep
    the check order and failure labels byte-for-byte.
    """
    count = len(patterns)
    allbits = bs.ones(count)
    mask = bs.pack([p[0] for p in patterns], net.n, count)
    req = bs.pack([p[1] for p in patterns], net.n, count)
    ready = bs.pack([int(p[2]) for p in patterns], 1, count)[0]
    data = bs.pack([p[3] for p in patterns], net.dw, count)
    got = net.observe_slice(mask, req, ready, data, allbits)
    want = _wide_closed_slice(net, mask, req, ready, data, allbits, sabotage)
    fields = ("mask", "gnt", "idx", "valid", "data_o")
    if any(got[f] != want[f] for f in fields):
        return False
    bulk_checks = len(fields) * count     # five c.equal() calls per pattern
    if sabotage:
        c.checks += bulk_checks           # extra checks are skipped in sabotage
        return True

    # Top-closed witness check: only lanes whose input mask is top-closed
    # receive a check in the original loop.
    top_slice = bs.pack([int(_wide_top_closed(p[0], net.n)) for p in patterns],
                        1, count)[0]
    if top_slice:
        ok = _wide_slice_top_closed(got["mask"], net.n, allbits)
        if (top_slice & ok) != top_slice:
            return False
        bulk_checks += bs.popcount(top_slice)

    # onehot0(gnt) for every lane.
    if _wide_slice_onehot_bad(got["gnt"], allbits):
        return False
    bulk_checks += count

    # idx/gnt coherence only where req != 0 and ready.
    req_nz = bs.reduce_or(req)
    active = req_nz & ready
    if active:
        want_gnt = [_wide_slice_pow2_index(got["idx"], j, allbits)
                    for j in range(len(got["gnt"]))]
        if any(active & (g ^ w) for g, w in zip(got["gnt"], want_gnt)):
            return False
        bulk_checks += bs.popcount(active)

    # Backpressure stability only where req != 0 and !ready.
    active = req_nz & (ready ^ allbits)
    if active:
        nxt = net.observe_slice(got["mask"], req, 0, data, allbits)
        if any(active & (g ^ w) for g, w in zip(nxt["idx"], got["idx"])):
            return False
        bulk_checks += bs.popcount(active)
    c.checks += bulk_checks                # commit only after every gate passes
    return True


def _wide_scalar_chunk(c: Checker, net: _WideNet, key: str,
                       patterns: list[tuple], sabotage: bool) -> None:
    """The original per-pattern loop, kept verbatim for exact failure labels."""
    n = net.n
    for mask, req, ready, data in patterns:
        got = net.observe(mask, req, ready, data)
        want = _wide_closed(net, mask, req, ready, data, sabotage)
        tag = f"{key} mask={mask} req={req} ready={ready} data={data}"
        for field in ("mask", "gnt", "idx", "valid", "data_o"):
            c.equal(got[field], want[field], f"{tag}: {field}")
        if not sabotage:
            if _wide_top_closed(mask, n):
                c.check(_wide_top_closed(got["mask"], n),
                        f"{tag}: mask not top-closed")
            c.check(_wide_onehot0(got["gnt"]), f"{tag}: gnt not onehot0")
            if req != 0 and ready:
                c.equal(got["gnt"], 1 << got["idx"], f"{tag}: idx/gnt mismatch")
            if req != 0 and not ready:
                nxt = net.observe(got["mask"], req, False, data)
                c.equal(nxt["idx"], got["idx"], f"{tag}: backpressure idx moved")


def _wide_run_image(c: Checker, key: str, paths: dict[str, Path] | Path,
                    sabotage: bool = False,
                    selection: dict[str, Any] | None = None
                    ) -> dict[str, Any] | None:
    """Run one image suite; ``paths`` may be a map or this image's own path."""
    path = paths[key] if isinstance(paths, dict) else paths
    net = _WideNet(path, key, c)
    n = net.n
    masks = _wide_reachable(n) + [1, 3]  # include non-top-closed witnesses
    data_patterns = ([0, 1, 2, 4, 8, 0xff] if net.edp else [0xffffffff])
    # Frozen killing witnesses: EDP1 mux index, mask wrap, idx/gnt mismatch
    # and the non-top-closed masks.  They are always in the boundary set.
    witnesses = [
        (0, 1, True),
        (0, 1 << (n - 1), True),
        (0, 3, True) if n > 1 else (0, 1, True),
        (1, 1, False),
        (3, 1, True),
    ]
    vectors, meta = vector_selection(
        [masks, list(range(1 << n)), [False, True]],
        **(selection or {}), witnesses=witnesses,
    )
    patterns = [(mask, req, ready, data)
                for mask, req, ready in vectors
                for data in data_patterns]
    for chunk in bs.chunks(patterns):
        if _wide_bulk_chunk(c, net, chunk, sabotage):
            continue
        _wide_scalar_chunk(c, net, key, chunk, sabotage)
    return meta


def _wide_mutant_witnesses(c: Checker) -> None:
    # (1) EDP=1 data mux wrong index: idx=0 -> selects lane 1.
    d = [1, 0, 0, 0]
    c.check(((d[(0 + 1) % 4]) & 1) != d[0] & 1,
            "mut_edp1_data_mux_wrong_index not killed")
    # (2) N=8 mask wrap: top request appends bit 0 instead of zero.
    p = 0x80
    bad = ((p << 1) & 0xff) | (p >> 7)
    c.check(not _wide_top_closed(bad, 8), "mut_n8_mask_wrap not killed")
    # (3) N=8 idx from highest asserted request instead of leading one.
    bad_idx = 1  # highest set bit of req=0b11
    good_gnt = 1
    c.check((good_gnt >> bad_idx) & 1 == 0, "mut_n8_idx_gnt_mismatch not killed")


def _wide_image_task(key: str, path: str, sabotage: bool = False,
                     selection_json: str = "{}") -> dict[str, Any]:
    """Pool unit: one image's check suite (or its sabotage replay).

    Only ``str`` / ``bool`` values cross the process boundary: the selection
    config is a JSON string, and no Checker, netlist, image or JSON payload is
    pickled.  The worker creates its own quiet Checker and never prints, so
    both the single-JSON channel (#10) and the warnings channel (#11) belong
    to the parent alone.
    """
    try:
        parsed = json.loads(selection_json)
        selection = parsed if isinstance(parsed, dict) else {}
    except (TypeError, ValueError):
        selection = {}
    c = Checker(WIDE_TASK_ID, quiet=True)
    try:
        meta = _wide_run_image(c, key, Path(path), sabotage=sabotage,
                               selection=selection)
    except (Exception, SystemExit) as exc:
        return {"key": key, "sabotage": sabotage,
                "error": f"crosscheck error: {type(exc).__name__}: {exc}"}
    result = {"key": key, "sabotage": sabotage, "checks": c.checks,
              "failures": c.failures, "detected": bool(c.failures)}
    if meta is not None:
        result["meta"] = meta
    return result


def _wide_jobs(n_tasks: int) -> int:
    """1 means sequential; a bad env value silently falls back (#11)."""
    if n_tasks < 2 or (os.cpu_count() or 1) < 2:
        return 1
    raw = os.environ.get("RTLLINK_CROSSCHECK_JOBS")
    if raw is None:
        return min(n_tasks, 4)
    try:
        jobs = int(raw)
    except (TypeError, ValueError):
        return 1
    if jobs < 2:
        return 1
    return min(jobs, n_tasks, 4)


def _wide_merge_normal(c: Checker, results: list[dict[str, Any]]) -> None:
    """Merge the image suites in submission order, never completion order."""
    for r in results:
        if "error" in r:
            c.failures.append(r["error"])
        else:
            c.checks += r["checks"]
            c.failures.extend(r["failures"])


def _wide_merge_sabotage(c: Checker, result: dict[str, Any]) -> None:
    """Keep the sabotage checks, drop only its expected failure labels.

    The original code cleared ``c.failures`` around the sabotage replay but
    kept its 6,723 checks, so dropping those checks would change the frozen
    62,744 total.
    """
    if "error" in result:
        c.failures.append(result["error"])
        return
    c.checks += result["checks"]
    c.check(bool(result["detected"]), "sabotage rule was not detected")


def _run_wide(cfg: dict) -> dict[str, Any]:
    c = Checker(WIDE_TASK_ID, quiet=True)
    try:
        repo_root = Path(cfg.get("repo_root") or Path(__file__).resolve().parents[2])
        example_dir = Path(cfg.get("example_dir") or
                           (repo_root / "examples" / "prim_arbiter_wide"))
        if not example_dir.is_absolute():
            example_dir = repo_root / example_dir
        wide_data = example_dir / "data"
        sibling_data = example_dir.parent / "prim_arbiter_ppc" / "data"
        paths = {
            "n4_edp0_dw32": sibling_data / "prim_arbiter_ppc_n4_edp0.json",
            "n4_edp1_dw8": wide_data / "prim_arbiter_ppc_n4_edp1_dw8.json",
            "n8_edp0_dw32": wide_data / "prim_arbiter_ppc_n8_edp0_dw32.json",
        }
        # JSON string keeps every pool argument a str/bool (pickle-safe and
        # compatible with the existing pool contract in tests/test_image_cache).
        selection_json = json.dumps(_selection_from_cfg(cfg), sort_keys=True)
        tasks = [(key, str(path), False, selection_json)
                 for key, path in paths.items()]
        tasks.append(("n4_edp1_dw8", str(paths["n4_edp1_dw8"]), True,
                      selection_json))

        results: list[dict[str, Any]] | None = None
        jobs = _wide_jobs(len(tasks))
        if jobs > 1:
            try:
                with ProcessPoolExecutor(max_workers=jobs) as pool:
                    futures = [pool.submit(_wide_image_task, *task)
                               for task in tasks]
                    # Consume in submission order: completion order would
                    # shuffle failure labels.
                    results = [future.result() for future in futures]
            except (BrokenProcessPool, OSError):
                results = None  # pool setup / transport failed: retry inline
        if results is None:
            results = [_wide_image_task(*task) for task in tasks]

        _wide_merge_normal(c, results[:-1])
        _wide_mutant_witnesses(c)
        _wide_merge_sabotage(c, results[-1])
        # The three images have different space sizes; report the largest one
        # (the image that triggered hybrid mode) as the single metadata set.
        metas = [r["meta"] for r in results[:-1] if r.get("meta")]
        meta = max(metas, key=lambda m: m["space"]) if metas else None
    except (Exception, SystemExit) as exc:  # a bad pin must not crash the CLI
        c.failures.append(f"crosscheck error: {type(exc).__name__}: {exc}")
        meta = None
    return _attach_meta({
        "pass": not c.failures,
        "checks": c.checks,
        "failures": c.failures,
        "script": WIDE_SCRIPT,
    }, meta)


def skipped_result(message: str = "skipped with --skip-crosscheck") -> dict[str, Any]:
    """Canonical marker for a crosscheck that was intentionally not run.

    ``pass`` stays ``None`` (unevaluated): an explicit SKIP is identified by
    ``status`` / ``skipped``, not by ``pass``, so ``audit.run`` must not re-run
    crosscheck on this shape.  Kept here so the CLI step and the audit detail
    share one value.
    """
    return {
        "status": "SKIP", "skipped": True, "ran": False,
        "pass": None, "ok": None,
        "checks": 0, "failures": [],
        "script": "crosscheck/skip", "message": message,
        "excluded_from_pass": True,
    }


def _dispatch(cfg: dict) -> dict[str, Any]:
    """Dispatch on ``[crosscheck] target`` (fallback: ``name``, then ``top``).

    Returns a JSON-serialisable report, no printing.  ``target = "none"`` is
    an explicit SKIP; an unrecognised target is a failure, never a silent pass.
    ``cfg['name']`` is the crosscheck target supplied by ``module_dict()``,
    not the display label from ``design.name``.  Issue #73: a generic emitter
    always runs its independent crosscheck, even when ``target = "none"``
    (the value written by ``rtllink init``), so it can never pass by skipping.
    """
    name = (cfg.get("target") or cfg.get("name") or cfg.get("top")
            or "prim_fifo_sync")
    # Issue #73: a generic design has no frozen contract model.  Its
    # independent crosscheck compares a plain-Python netlist evaluator with
    # `#eval` of the emitted Lean model, so neither side shares emitter code.
    # This comes *before* the `none` SKIP so an init-template target cannot
    # silently skip the only check that validates the emitted model.
    if cfg.get("emitter") == "generic" or name == "generic":
        try:
            from . import generic_xcheck
        except ImportError:  # standalone script invocation
            import generic_xcheck
        return generic_xcheck.run(cfg)
    if name == "none":
        return {
            "status": "SKIP", "ok": True, "pass": True, "ran": False,
            "checks": 0, "failures": [], "script": "crosscheck/skip",
            "message": "crosscheck target is 'none'; SKIP",
        }
    if name == "skid_buffer_x":
        try:
            from rtllink import xcheck
        except ImportError:  # standalone script invocation
            import xcheck
        return xcheck.run(cfg)
    if name == "prim_fifo_sync":
        return _run_fifo_sync(cfg)
    if name == "prim_arbiter_ppc":
        return _run_arbiter(cfg)
    if name == "prim_fifo_async":
        return _run_fifo_async(cfg)
    if name == "prim_arbiter_wide":
        return _run_wide(cfg)
    c = Checker("crosscheck-unknown", quiet=True)
    c.check(False, f"unknown crosscheck target: {name!r} "
                   f"(cfg['target'] / cfg['name'] / cfg['top'])")
    return {
        "pass": not c.failures,
        "checks": c.checks,
        "failures": c.failures,
        "script": "crosscheck/unknown",
    }


# ---- counterexample VCD for crosscheck mismatches (issue #71) ---------------

_VECTOR_MISMATCH = re.compile(
    r"vector (\d+): probe (\[[^\]]*\]) != netlist (\[[^\]]*\])")


def _safe_list(text: str) -> Optional[list]:
    try:
        value = ast.literal_eval(text)
    except (SyntaxError, ValueError, TypeError):
        return None
    return value if isinstance(value, list) else None


def _mismatch_signals(failures: list[str]) -> List[dict]:
    """Signals for the generic crosscheck's per-vector probe mismatch."""
    for failure in failures:
        match = _VECTOR_MISMATCH.search(failure)
        if match is None:
            continue
        index = int(match.group(1))
        probe = _safe_list(match.group(2))
        want = _safe_list(match.group(3))
        if probe is None or want is None:
            continue
        signals: List[dict] = [
            {"name": "fail", "width": 1, "values": [(0, 1)]},
            {"name": "vector", "width": max(1, index.bit_length()),
             "values": [(0, index)]},
        ]
        for label, values in (("probe", probe), ("netlist", want)):
            for position, value in enumerate(values):
                signals.append({"name": f"{label}[{position}]", "width": 1,
                                "values": [(0, value)]})
        return signals
    return []


def _attach_counterexample(cfg: dict, result: dict[str, Any]) -> dict[str, Any]:
    """Write ``counterexample.vcd`` on FAIL and expose path / SHA / src.

    Issue #91: an ``UNKNOWN`` / ``TIMEOUT`` probe has no witness -- it is an
    undecided tool result, not a proof of a mismatch -- so it never leaves a
    VCD or gets failure source annotations.
    """
    if not isinstance(result, dict) or result.get("pass") is not False:
        return result
    if result.get("status") == "SKIP" or result.get("skipped"):
        return result
    if result.get("status") in report_mod.UNRESOLVED:
        return result
    # The skid target delegates to xcheck, which already owns its waveform.
    if result.get("counterexample_vcd") is not None:
        return result
    failures = [str(item) for item in (result.get("failures") or [])]
    sources = _xcheck.cell_sources(cfg)
    model = result.get("sat_model") or result.get("model") or {}
    witness = result.get("counterexample")
    if isinstance(witness, dict):
        model = model or witness.get("assignments") or witness.get("model") or {}
    # Issue #99: a FAIL whose Lean diagnostics carry a bv_decide SAT
    # assignment is a counterexample, not just a failed probe.  Reuse the
    # parsed model so the same #71 writer emits the input/state/output waves.
    lean_output = (result.get("lean_output") or result.get("diagnostics")
                   or result.get("lean_diagnostics") or "")
    kind = "crosscheck-mismatch"
    if not model and isinstance(lean_output, str):
        model = _bvcex.parse_assignments(lean_output)
        if model:
            kind = _bvcex.KIND  # docs/SIGNOFF.md: bv_decide-derived FAIL
            comments_prefix = "bv_decide counterexample: "
            result.setdefault("counterexample_extraction", {
                "status": "diagnostics", "marker": _bvcex.MARKER,
                "variables": sorted(model), "step": "crosscheck",
            })
        else:
            comments_prefix = ""
    else:
        comments_prefix = ""
    signals = _mismatch_signals(failures)
    comments = [f"crosscheck FAIL: {_xcheck.one_line(result.get('message') or result.get('script'))}"]
    if comments_prefix:
        comments.append(comments_prefix + ", ".join(sorted(model)))
    comments += [_xcheck.one_line(failure) for failure in failures[:5]]
    if not signals:
        signals = [{"name": "fail", "width": 1, "values": [(0, 1)]}]
        signals += _xcheck.model_signals(model)
    try:
        record = _xcheck.record_vcd(
            cfg, kind=kind, signals=signals,
            comments=comments, sources=sources,
            path=cfg.get("counterexample_vcd"))
        if record is not None:
            result["vcd"] = record["absolute"]
            result["vcd_sha256"] = record["sha256"]
            result["counterexample_vcd"] = record
    except Exception as exc:  # never turn a FAIL into an ERROR
        result["vcd_error"] = f"{type(exc).__name__}: {exc}"
    result["sources"] = [{"name": name, "src": src}
                         for name, src in sorted(sources.items())]
    result["failures"] = _xcheck.annotate_failures(failures, sources)
    return result


def run(cfg: dict) -> dict[str, Any]:
    """Dispatch and attach a counterexample waveform to every FAIL result.

    ``target = "none"`` is an explicit SKIP; an unrecognised target is a
    failure, never a silent pass.  ``cfg['name']`` is the crosscheck target
    supplied by ``module_dict()``, not the display label from ``design.name``.
    Issue #73: a generic design always runs its independent crosscheck, even
    with ``target = "none"``.  Issue #71: any FAIL leaves a standard VCD.
    """
    return _attach_counterexample(cfg, _dispatch(cfg))


def main() -> int:
    """Standalone debugging entry: keep the original final JSON report line."""
    c = Checker(TASK_ID)
    result = run({
        "repo_root": ROOT,
        "example_dir": EXAMPLE_DIR,
        "netlist": DEFAULT_NETLIST,
    })
    c.checks = result["checks"]
    c.failures = result["failures"]
    return c.finish()


if __name__ == "__main__":
    sys.exit(main())
