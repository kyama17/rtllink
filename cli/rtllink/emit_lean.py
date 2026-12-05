#!/usr/bin/env python3
"""Yosys-JSON -> Lean emitter for the pinned OpenTitan ``prim_fifo_sync`` image.

This is a stdlib-only port of the ``--prim-fifo-d2`` block of
``scripts/yosys_to_lean.py`` (SilicaMine).  Only the frozen Depth=2 / Width=8
image is accepted: the SHA-256 pin, the 49-cell census, the port/parameter map
and all 128 concrete control-assignment checks are kept verbatim.  A mismatch
raises :class:`Refusal` (CLI exit 2) and no output is written.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import sys
from pathlib import Path

# The repository root of this port: cli/rtllink/emit_lean.py -> rtllink/.
ROOT = Path(__file__).resolve().parents[2]


class Refusal(Exception):
    """The netlist is outside the contracted subset; emit nothing."""


def fail(msg: str) -> None:
    raise Refusal(msg)


def parse_bin(text: str, what: str) -> int:
    """Parse a Yosys binary literal; `x`/`z` and other characters refuse."""
    if not isinstance(text, str) or not text:
        fail(f"{what}: expected a non-empty binary literal, got {text!r}")
    if any(ch not in "01" for ch in text):
        fail(f"{what}: non-literal / x-z parameter or value {text!r}")
    return int(text, 2)


def rel(path) -> str:
    try:
        return str(Path(path).resolve().relative_to(ROOT))
    except ValueError:
        return str(path)


# ---------------------------------------------------------------------------
# Frozen image pin (P1, P2, P9): module, SHA-256, yosys version, pipeline,
# parameters, cell census, ports and net names.
# ---------------------------------------------------------------------------

PRIM_MODULE = "prim_fifo_sync"
PRIM_SHA256 = "7be1fd1f3ab16d52ac13b35cd8a83d20008d99c84f945019eda8b2f3e3da74b6"
PRIM_YOSYS_VERSION = (
    "0.71+164 (git sha1 9e75a4385, Release, Clang /usr/bin/clang++ 21.1.8), "
    "oss-cad-suite 2026-12-01"
)
PRIM_PIPELINE = (
    "read_verilog -sv -I upstream -I shim shim/prim_util_pkg.sv "
    "upstream/prim_fifo_sync_cnt.sv prim_fifo_sync.sv; "
    "chparam -set Depth 2 -set Width 8 -set Pass 0 -set OutputZeroIfEmpty 1 "
    "-set Secure 0 -set NeverClears 0 prim_fifo_sync; "
    "hierarchy -top prim_fifo_sync; proc; opt_clean; flatten; "
    "delete t:$scopeinfo; opt_clean; write_json "
    "research/tasks/opentitan-fifo/data/prim_fifo_d2_w8.json"
)
PRIM_PARAMS = {
    "Depth": 2,
    "Width": 8,
    "Pass": 0,
    "OutputZeroIfEmpty": 1,
    "Secure": 0,
    "NeverClears": 0,
}
PRIM_CELL_CENSUS = {
    "$add": 5, "$adff": 3, "$and": 7, "$dff": 1, "$eq": 3, "$mul": 2,
    "$mux": 11, "$neg": 2, "$not": 9, "$or": 1, "$shift": 2, "$shiftx": 1,
    "$sub": 2,
}
PRIM_ACCEPTED_CELLS = tuple(sorted(PRIM_CELL_CENSUS))
PRIM_PORTS = {
    "clk_i": ("input", 1),
    "rst_ni": ("input", 1),
    "clr_i": ("input", 1),
    "wvalid_i": ("input", 1),
    "wready_o": ("output", 1),
    "wdata_i": ("input", 8),
    "rvalid_o": ("output", 1),
    "rready_i": ("input", 1),
    "rdata_o": ("output", 8),
    "full_o": ("output", 1),
    "depth_o": ("output", 2),
    "err_o": ("output", 1),
}
PRIM_WPTR_NET = "genblk1.gen_normal_fifo.u_fifo_cnt.wptr_wrap_cnt_q"
PRIM_RPTR_NET = "genblk1.gen_normal_fifo.u_fifo_cnt.rptr_wrap_cnt_q"
PRIM_UNDER_NET = "genblk1.gen_normal_fifo.under_rst"
PRIM_STORAGE_NET = "genblk1.gen_normal_fifo.storage"


class PrimFifoD2Image:
    """The checked-in adapted OpenTitan `prim_fifo_sync` image (Depth 2, Width 8).

    `_analyze` derives the state, checks the asynchronous-reset values and the
    port map (P1-P2, P8-P9), then `_check_cones` exhaustively evaluates the
    netlist over the concrete control space and compares every D cone and
    output cone with the frozen laws (P3-P8).  The emitted text is
    deterministic and never blackboxes.
    """

    def __init__(self, json_path: Path) -> None:
        self.path = Path(json_path)
        try:
            raw = self.path.read_bytes()
        except OSError as exc:
            fail(f"{self.path}: cannot read the prim_fifo_sync image: {exc}")
        self.sha256 = hashlib.sha256(raw).hexdigest()
        if self.sha256 != PRIM_SHA256:
            fail(f"P9: image sha256 is {self.sha256}, the contract pins {PRIM_SHA256}")
        try:
            payload = json.loads(raw.decode("utf-8"))
            modules = payload["modules"]
        except (UnicodeDecodeError, json.JSONDecodeError, KeyError) as exc:
            fail(f"{self.path}: not a Yosys JSON with modules: {exc}")
        if set(modules) != {PRIM_MODULE}:
            fail(f"P1: the image has modules {sorted(modules)}, "
                 f"expected exactly {[PRIM_MODULE]}")
        self.module = modules[PRIM_MODULE]
        self.cells = self.module["cells"]
        self.ports = self.module["ports"]
        self.netnames = self.module["netnames"]
        self._check_parameters()
        self._check_ports()
        self._check_census()
        self._scan_producers()
        self._identify_state()
        self._check_reset()
        self._check_clr()
        self._check_cones()

    # -- P1 / P9 -------------------------------------------------------------

    def _check_parameters(self) -> None:
        defaults = self.module.get("parameter_default_values", {})
        got = {k: parse_bin(v, f"P1: parameter {k}") for k, v in defaults.items()}
        if got != PRIM_PARAMS:
            fail(f"P1: elaborated parameters are {got}, the contract pins {PRIM_PARAMS}")

    def _check_ports(self) -> None:
        if set(self.ports) != set(PRIM_PORTS):
            fail(f"P1: ports {sorted(self.ports)}, the frozen map is {sorted(PRIM_PORTS)}")
        for name, (direction, width) in sorted(PRIM_PORTS.items()):
            entry = self.ports[name]
            if entry.get("direction") != direction:
                fail(f"P1: port {name!r} is {entry.get('direction')}, not {direction}")
            if len(entry["bits"]) != width:
                fail(f"P1: port {name!r} has {len(entry['bits'])} bits, "
                     f"the frozen map says {width}")
        err = self.ports["err_o"]["bits"]
        if not (len(err) == 1 and err == ["0"]):
            fail(f"P8: err_o is {err}, not the constant 0")

    def _check_census(self) -> None:
        census: dict[str, int] = {}
        for cell in self.cells.values():
            census[cell["type"]] = census.get(cell["type"], 0) + 1
        if census != PRIM_CELL_CENSUS:
            fail(f"P9: cell census {census}, the contract pins {PRIM_CELL_CENSUS}")
        if len(self.cells) != sum(PRIM_CELL_CENSUS.values()):
            fail(f"P9: {len(self.cells)} cells, the census sums to "
                 f"{sum(PRIM_CELL_CENSUS.values())}")

    def _scan_producers(self) -> None:
        self.producers: dict = {}
        for name, entry in self.ports.items():
            if entry.get("direction") != "input":
                continue
            for idx, bit in enumerate(entry["bits"]):
                if isinstance(bit, str):
                    continue
                self.producers.setdefault(bit, ("port", name, idx))
        for name, cell in self.cells.items():
            for port in ("Y", "Q"):
                for idx, bit in enumerate(cell["connections"].get(port, [])):
                    if isinstance(bit, str):
                        continue
                    if bit in self.producers:
                        fail(f"P1: net bit {bit} is driven twice "
                             f"(second driver {name}.{port})")
                    self.producers[bit] = ("cell", name, idx)

    # -- P2 / P8 -------------------------------------------------------------

    def _state_cell(self, net: str, ctype: str, width: int) -> str:
        if net not in self.netnames:
            fail(f"P2: the netname {net!r} is missing")
        bits = self.netnames[net]["bits"]
        if len(bits) != width:
            fail(f"P2: {net!r} has {len(bits)} bits, expected {width}")
        hits = [n for n, c in self.cells.items()
                if c["type"] == ctype and c["connections"].get("Q") == bits]
        if len(hits) != 1:
            fail(f"P2: {len(hits)} {ctype} cells drive the Q bits of {net!r}")
        return hits[0]

    def _identify_state(self) -> None:
        depth = PRIM_PARAMS["Depth"]
        width = PRIM_PARAMS["Width"]
        self.depth = depth
        self.word_width = width
        self.wptr_cell = self._state_cell(PRIM_WPTR_NET, "$adff", 2)
        self.rptr_cell = self._state_cell(PRIM_RPTR_NET, "$adff", 2)
        self.under_cell = self._state_cell(PRIM_UNDER_NET, "$adff", 1)
        self.storage_cell = self._state_cell(PRIM_STORAGE_NET, "$dff", depth * width)
        self.wptr_bits = list(self.cells[self.wptr_cell]["connections"]["Q"])
        self.rptr_bits = list(self.cells[self.rptr_cell]["connections"]["Q"])
        self.under_bits = list(self.cells[self.under_cell]["connections"]["Q"])
        self.storage_bits = list(self.cells[self.storage_cell]["connections"]["Q"])
        adffs = [n for n, c in self.cells.items() if c["type"] == "$adff"]
        dffs = [n for n, c in self.cells.items() if c["type"] == "$dff"]
        if len(adffs) != 3 or len(dffs) != 1:
            fail(f"P2: expected three $adff and one $dff, got {len(adffs)} and {len(dffs)}")
        for cell in (self.wptr_cell, self.rptr_cell, self.under_cell):
            conns = self.cells[cell]["connections"]
            if conns["CLK"] != self.ports["clk_i"]["bits"]:
                fail(f"P2: {cell!r} is not on clk_i")
            if conns["ARST"] != self.ports["rst_ni"]["bits"]:
                fail(f"P2: {cell!r} is not on rst_ni")
        conns = self.cells[self.storage_cell]["connections"]
        if conns["CLK"] != self.ports["clk_i"]["bits"]:
            fail(f"P2: {self.storage_cell!r} is not on clk_i")

    def _check_reset(self) -> None:
        expectations = [
            (self.wptr_cell, 2, 0),
            (self.rptr_cell, 2, 0),
            (self.under_cell, 1, 1),
        ]
        for cell, width, value in expectations:
            params = self.cells[cell]["parameters"]
            if parse_bin(params["WIDTH"], f"P2: {cell}.WIDTH") != width:
                fail(f"P2: {cell!r} WIDTH is not {width}")
            if parse_bin(params["CLK_POLARITY"], f"P2: {cell}.CLK_POLARITY") != 1:
                fail(f"P2: {cell!r} is not rising-edge")
            if parse_bin(params["ARST_POLARITY"], f"P2: {cell}.ARST_POLARITY") != 0:
                fail(f"P2: {cell!r} is not active-low reset")
            got = parse_bin(params["ARST_VALUE"], f"P2: {cell}.ARST_VALUE")
            if got != value:
                fail(f"P2: {cell!r} ARST_VALUE is {got}, expected {value}")
        params = self.cells[self.storage_cell]["parameters"]
        if parse_bin(params["CLK_POLARITY"], "P2: $dff.CLK_POLARITY") != 1:
            fail("P2: the storage $dff is not rising-edge")
        if "ARST" in self.cells[self.storage_cell]["connections"]:
            fail("P2: the storage $dff has a reset; the contract says it has none")

    def _check_clr(self) -> None:
        """P8: `clr_i` is tied 0 in the model, so it may only drive the two
        counter-clear `$mux` selects (the `Secure = 0` clear path)."""
        clr = self.ports["clr_i"]["bits"]
        consumers = []
        for name, cell in self.cells.items():
            for port, bits in cell["connections"].items():
                if port in ("Y", "Q"):
                    continue
                if set(bits) & set(clr):
                    consumers.append((name, cell["type"], port))
        for name, ctype, port in consumers:
            if ctype != "$mux" or port != "S":
                fail(f"P8: clr_i reaches {name} ({ctype}.{port}); the model ties it 0")
        if len(consumers) != 2:
            fail(f"P8: clr_i drives {len(consumers)} select(s), expected the two "
                 f"counter-clear muxes")

    # -- exhaustive control evaluation --------------------------------------

    def _bit(self, bit):
        if isinstance(bit, str):
            if bit == "0":
                return ("c", 0)
            if bit == "1":
                return ("c", 1)
            fail(f"P1: x/z net constant {bit!r} in the image")
        if bit in self._ctrl:
            return ("c", self._ctrl[bit])
        if bit in self._pay:
            return self._pay[bit]
        prod = self.producers.get(bit)
        if prod is None:
            fail(f"P1: net bit {bit} is undriven")
        kind, name, idx = prod
        if kind == "port":
            fail(f"P1: input port {name!r} bit {idx} was not assigned")
        return self._cell_word(name)[idx]

    def _word(self, bits):
        return tuple(self._bit(b) for b in bits)

    @staticmethod
    def _extend(word, width: int, signed: bool):
        if len(word) >= width:
            return word[:width]
        if signed:
            top = word[-1]
            if top[0] != "c":
                fail("P1: sign extension of a symbolic payload word")
            fill = top
        else:
            fill = ("c", 0)
        return tuple(word) + tuple(fill for _ in range(width - len(word)))

    @staticmethod
    def _as_int(word, what: str) -> int:
        value = 0
        for idx, bit in enumerate(word):
            if bit[0] != "c":
                fail(f"P1: {what} is not constant under this control assignment")
            value |= bit[1] << idx
        return value

    @staticmethod
    def _const_word(value: int, width: int):
        return tuple(("c", (value >> i) & 1) for i in range(width))

    def _signed(self, params, port: str) -> bool:
        key = f"{port}_SIGNED"
        return parse_bin(params.get(key, "0"), f"P1: {key}") != 0

    def _cell_word(self, name: str):
        if name in self._cmemo:
            return self._cmemo[name]
        cell = self.cells[name]
        ctype = cell["type"]
        conns = cell["connections"]
        params = cell.get("parameters", {})
        if ctype in ("$adff", "$dff"):
            fail(f"P1: the register {name!r} was read as a combinational cell")
        Y = conns["Y"]
        width = len(Y)

        def operand(port: str):
            return self._extend(self._word(conns[port]), width,
                                self._signed(params, port))

        if ctype == "$not":
            a = operand("A")
            out = []
            for v in a:
                if v[0] != "c":
                    fail(f"P1: payload inversion in {name!r}")
                out.append(("c", 1 - v[1]))
        elif ctype in ("$and", "$or"):
            a, b = operand("A"), operand("B")
            out = []
            for va, vb in zip(a, b):
                if va[0] == "c" and vb[0] == "c":
                    out.append(("c", va[1] & vb[1] if ctype == "$and" else va[1] | vb[1]))
                elif ctype == "$and":
                    if va[0] == "c" and va[1] == 0:
                        out.append(("c", 0))
                    elif vb[0] == "c" and vb[1] == 0:
                        out.append(("c", 0))
                    elif va[0] == "c" and va[1] == 1:
                        out.append(vb)
                    elif vb[0] == "c" and vb[1] == 1:
                        out.append(va)
                    else:
                        fail(f"P1: payload $and of two non-constant bits in {name!r}")
                else:
                    if va[0] == "c" and va[1] == 1:
                        out.append(("c", 1))
                    elif vb[0] == "c" and vb[1] == 1:
                        out.append(("c", 1))
                    elif va[0] == "c" and va[1] == 0:
                        out.append(vb)
                    elif vb[0] == "c" and vb[1] == 0:
                        out.append(va)
                    else:
                        fail(f"P1: payload $or of two non-constant bits in {name!r}")
        elif ctype == "$mux":
            s = self._bit(conns["S"][0])
            if s[0] != "c":
                fail(f"P1: a payload bit selects the $mux {name!r}")
            out = tuple(operand("B") if s[1] else operand("A"))
        elif ctype == "$eq":
            width = max(len(conns["A"]), len(conns["B"]))
            a = self._extend(self._word(conns["A"]), width, self._signed(params, "A"))
            b = self._extend(self._word(conns["B"]), width, self._signed(params, "B"))
            value = 1 if a == b else 0
            for bit in a + b:
                if bit[0] != "c":
                    fail(f"P1: the payload is compared at {name!r}")
            out = [("c", value)]
        elif ctype in ("$add", "$sub", "$mul"):
            yw = parse_bin(params["Y_WIDTH"], f"P1: {name}.Y_WIDTH")
            aw = parse_bin(params["A_WIDTH"], f"P1: {name}.A_WIDTH")
            bw = parse_bin(params["B_WIDTH"], f"P1: {name}.B_WIDTH")
            a = self._extend(self._word(conns["A"]), aw, self._signed(params, "A"))
            b = self._extend(self._word(conns["B"]), bw, self._signed(params, "B"))
            av = self._as_int(a, name)
            bv = self._as_int(b, name)
            raw = av + bv if ctype == "$add" else av - bv if ctype == "$sub" else av * bv
            out = list(self._const_word(raw & ((1 << yw) - 1), width))
        elif ctype == "$neg":
            aw = parse_bin(params["A_WIDTH"], f"P1: {name}.A_WIDTH")
            a = self._extend(self._word(conns["A"]), aw, self._signed(params, "A"))
            av = self._as_int(a, name)
            out = list(self._const_word((-av) & ((1 << width) - 1), width))
        elif ctype in ("$shift", "$shiftx"):
            aw = parse_bin(params["A_WIDTH"], f"P1: {name}.A_WIDTH")
            bw = parse_bin(params["B_WIDTH"], f"P1: {name}.B_WIDTH")
            alen = max(aw, width)
            a = self._extend(self._word(conns["A"]), alen, self._signed(params, "A"))
            b = self._extend(self._word(conns["B"]), bw, self._signed(params, "B"))
            amount = self._as_int(b, f"{name}.B")
            if self._signed(params, "B") and amount >= (1 << (bw - 1)):
                amount -= 1 << bw
            # Yosys $shift: positive B shifts right, negative B shifts left.
            fill = ("c", 0) if ctype == "$shift" else ("x",)
            out = []
            for i in range(width):
                src = i + amount
                if 0 <= src < alen:
                    out.append(a[src])
                else:
                    if fill[0] == "x":
                        fail(f"P1: $shiftx {name!r} fills an x into an observed bit")
                    out.append(fill)
        else:
            fail(f"P1: no evaluation rule for {ctype!r} at {name!r}")
        result = tuple(out)
        self._cmemo[name] = result
        return result

    @staticmethod
    def _want(word, values) -> bool:
        return word == tuple(("c", v) for v in values)

    def _check_assignment(self, wp: int, rp: int, ur: int, wv: int, rr: int) -> None:
        depth = self.depth
        width = self.word_width
        self._ctrl = {
            self.ports["clk_i"]["bits"][0]: 0,
            self.ports["rst_ni"]["bits"][0]: 1,
            self.ports["clr_i"]["bits"][0]: 0,
            self.ports["wvalid_i"]["bits"][0]: wv,
            self.ports["rready_i"]["bits"][0]: rr,
        }
        for idx, bit in enumerate(self.wptr_bits):
            self._ctrl[bit] = (wp >> idx) & 1
        for idx, bit in enumerate(self.rptr_bits):
            self._ctrl[bit] = (rp >> idx) & 1
        self._ctrl[self.under_bits[0]] = ur
        self._pay = {}
        for idx, bit in enumerate(self.ports["wdata_i"]["bits"]):
            self._pay[bit] = ("l", "in", idx)
        for idx, bit in enumerate(self.storage_bits):
            self._pay[bit] = ("l", "mem", idx)
        self._cmemo = {}

        full = wp == (rp + 2) % (1 << len(self.wptr_bits))
        empty = wp == rp
        push = bool(wv and not full and not ur)
        pop = bool(rr and not empty and not ur)
        what = f"wptr={wp} rptr={rp} under_rst={ur} wvalid={wv} rready={rr}"

        # P3/P4: the two wrap pointers advance by +1 (mod 4) on push/pop and
        # are cleared by the active-low reset (checked separately, P2).
        want_wptr = ((wp + 1) % (1 << len(self.wptr_bits))) if push else wp
        want_rptr = ((rp + 1) % (1 << len(self.rptr_bits))) if pop else rp
        got_wptr = self._word(self.cells[self.wptr_cell]["connections"]["D"])
        got_rptr = self._word(self.cells[self.rptr_cell]["connections"]["D"])
        if not self._want(got_wptr, [(want_wptr >> i) & 1 for i in range(len(got_wptr))]):
            fail(f"P3: wptr' is not {want_wptr} for {what}")
        if not self._want(got_rptr, [(want_rptr >> i) & 1 for i in range(len(got_rptr))]):
            fail(f"P3: rptr' is not {want_rptr} for {what}")
        got_under = self._word(self.cells[self.under_cell]["connections"]["D"])
        if not self._want(got_under, [0] * len(got_under)):
            fail(f"P4: under_rst' is not 0 after reset is deasserted for {what}")

        # P5: the 16-bit storage D cone is hold-or-update at wptr % 2.
        got_mem = self._word(self.cells[self.storage_cell]["connections"]["D"])
        want_mem = []
        for i in range(depth * width):
            if push and i // width == wp % depth:
                want_mem.append(("l", "in", i % width))
            else:
                want_mem.append(("l", "mem", i))
        if got_mem != tuple(want_mem):
            fail(f"P5: the storage D cone is not the canonical write for {what}")

        # P6: rdata_o is `empty ? 0 : mem (rptr % 2)`; the empty 0 is required.
        got_read = self._word(self.ports["rdata_o"]["bits"])
        want_read = []
        for i in range(width):
            if empty:
                want_read.append(("c", 0))
            else:
                want_read.append(("l", "mem", (rp % depth) * width + i))
        if got_read != tuple(want_read):
            fail(f"P6: rdata_o is not the empty-zero / indexed read for {what}")

        # P7 (outValid on invariant states) and P8 (the other outputs).
        got_wready = self._bit(self.ports["wready_o"]["bits"][0])
        if got_wready != ("c", int(not full and not ur)):
            fail(f"P7: wready_o is not !full && !under_rst for {what}")
        got_rvalid = self._bit(self.ports["rvalid_o"]["bits"][0])
        if got_rvalid != ("c", int(not empty)):
            fail(f"P7: rvalid_o is not !empty for {what}")
        # The emitted `outValid` is `!empty && !underRst` (contract P7).  The
        # netlist's Pass = 0 `rvalid_o` is `!empty`; the two agree on every
        # state with `underRst = false`, i.e. on `primFifoInv`, and differ only
        # on the unreachable `underRst = true && !empty` states.
        if ur == 0 and got_rvalid != ("c", int((not empty) and (not ur))):
            fail(f"P7: outValid disagrees with rvalid_o on an invariant state for {what}")
        got_full = self._bit(self.ports["full_o"]["bits"][0])
        if got_full != ("c", int(full)):
            fail(f"P3: full_o is not wptr == rptr + 2 for {what}")
        got_depth = self._word(self.ports["depth_o"]["bits"])
        want_depth = self._expected_depth(wp, rp)
        if not self._want(got_depth, [(want_depth >> i) & 1 for i in range(len(got_depth))]):
            fail(f"P8: depth_o is not the prim_fifo_sync_cnt decode for {what}")
        self.checks += 1

    def _expected_depth(self, wp: int, rp: int) -> int:
        depth = self.depth
        full = wp == (rp + 2) % (1 << len(self.wptr_bits))
        wmsb, rmsb = (wp >> 1) & 1, (rp >> 1) & 1
        wlo, rlo = wp & 1, rp & 1
        if full:
            return depth
        if wmsb == rmsb:
            return (wlo - rlo) % 4
        return (depth - rlo + wlo) % 4

    def _check_cones(self) -> None:
        self.checks = 0
        for wp in range(1 << len(self.wptr_bits)):
            for rp in range(1 << len(self.rptr_bits)):
                for ur in (0, 1):
                    for wv in (0, 1):
                        for rr in (0, 1):
                            self._check_assignment(wp, rp, ur, wv, rr)
        if self.checks != 128:
            fail(f"P9: checked {self.checks} control assignments, expected 128")

    # -- emission ------------------------------------------------------------

    def body(self) -> str:
        d = self.depth
        w = self.word_width
        return (
            f"def step (s : GState) (rst_n : Bool) (i : FifoInput (BitVec {w})) : GState :=\n"
            f"  if !rst_n then\n"
            f"    {{ wptr := 0, rptr := 0, underRst := true, mem := s.mem }}\n"
            f"  else\n"
            f"    let push := i.inValid && (!(s.wptr == s.rptr + {d})) && (!s.underRst)\n"
            f"    let pop := i.outReady && (!(s.wptr == s.rptr)) && (!s.underRst)\n"
            f"    {{ wptr := if push then s.wptr + 1 else s.wptr\n"
            f"      rptr := if pop then s.rptr + 1 else s.rptr\n"
            f"      underRst := false\n"
            f"      mem := if push then\n"
            f"          Function.update s.mem ⟨s.wptr.toNat % {d}, Nat.mod_lt _ (by decide)⟩ i.inData\n"
            f"        else s.mem }}\n"
            f"\n"
            f"def out (s : GState) : FifoOutput (BitVec {w}) :=\n"
            f"  {{ outValid := (!(s.wptr == s.rptr)) && (!s.underRst)\n"
            f"    outData := if (!(s.wptr == s.rptr)) && (!s.underRst) then\n"
            f"        some (s.mem ⟨s.rptr.toNat % {d}, Nat.mod_lt _ (by decide)⟩)\n"
            f"      else none\n"
            f"    inReady := (!(s.wptr == s.rptr + {d})) && (!s.underRst) }}\n"
            f"\n"
            f"def init : GState :=\n"
            f"  {{ wptr := 0, rptr := 0, underRst := true, mem := fun _ => 0 }}"
        )

    def text(self) -> str:
        census = ", ".join(f"{t} {PRIM_CELL_CENSUS[t]}" for t in sorted(PRIM_CELL_CENSUS))
        d = self.depth
        w = self.word_width
        lines = [
            "-- Generated by cli/rtllink/emit_lean.py --prim-fifo-d2; DO NOT EDIT.",
            "-- DO NOT EDIT: re-run the emitter instead.",
            "--",
            "-- task: opentitan-fifo (issue #46), external OpenTitan prim_fifo_sync",
            "-- source: lowRISC/opentitan commit d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e",
            "--   adapted by external/opentitan/patches/prim_fifo_sync.patch",
            "--   (flat 16-bit storage) and external/opentitan/shim/prim_util_pkg.sv",
            "--   (vbits assignment form); the claim is about the adapted netlist.",
            f"-- image: {rel(self.path)}",
            f"-- image sha256: {self.sha256}",
            f"-- module: {PRIM_MODULE}  instance: Depth = {d}, Width = {w}, "
            f"Pass = 0, OutputZeroIfEmpty = 1,",
            f"--   Secure = 0, NeverClears = 0 (monomorphic)",
            f"-- yosys: {PRIM_YOSYS_VERSION}",
            f"-- pipeline: {PRIM_PIPELINE}",
            f"-- cells: {len(self.cells)} ({census})",
            "-- accepted cells: " + " ".join(PRIM_ACCEPTED_CELLS),
            "-- state: wptr_wrap_cnt_q (2-bit $adff, ARST 0), rptr_wrap_cnt_q "
            "(2-bit $adff, ARST 0),",
            "--   under_rst (1-bit $adff, ARST 1), storage (16-bit $dff, no reset,",
            f"--   split into {d} words of {w} bits).",
            "-- checked: every one of 4 x 4 x 2 x 2 x 2 = 128 concrete control",
            "--   assignments (wptr, rptr, under_rst, wvalid, rready; clr_i tied 0)",
            "--   is evaluated against P3-P8, with wdata_i and storage symbolic;",
            "--   the storage D cone is hold-or-update at wptr % 2, the read cone is",
            "--   empty ? 0 : mem (rptr % 2).",
            "-- convention: the storage register has no reset, so the generated step",
            "--   holds `mem` when rst_n is low; the write cone is checked on the",
            "--   reset-deasserted branch only.  rvalid_o is `!empty` (Pass = 0), so",
            "--   the model's extra `!underRst` in `outValid` is equivalent on every",
            "--   state with underRst = false (primFifoInv); the two differ only on",
            "--   the unreachable `underRst = true && !empty` states.",
            "-- no bv_decide, no native_decide, no custom axiom.",
            "",
            "import RTLLink.Spec.RtlSyncFifo",
            "",
            "set_option autoImplicit false",
            "",
            "namespace RTLLink.Spec.Gen.PrimFifoD2",
            "",
            "open RTLLink.Spec RTLLink.Protocol",
            "",
            f"/-- Generated state of the adapted OpenTitan `prim_fifo_sync` at",
            f"`Depth = {d}`, `Width = {w}`: the two 2-bit wrap pointers of",
            "`prim_fifo_sync_cnt`, the one-cycle `under_rst` flag and the flat",
            f"{d * w}-bit `storage` register split into {d} {w}-bit words.  The",
            "`$dff` storage carries no reset; `init` is the raw `$adff` ARST state. -/",
            "structure GState where",
            "  /-- `wptr_wrap_cnt_q`, the wrap write pointer. -/",
            f"  wptr : BitVec {len(self.wptr_bits)}",
            "  /-- `rptr_wrap_cnt_q`, the wrap read pointer. -/",
            f"  rptr : BitVec {len(self.rptr_bits)}",
            "  /-- `under_rst`, high for one cycle after reset. -/",
            "  underRst : Bool",
            f"  /-- `storage`, folded into {d} words of {w} bits. -/",
            f"  mem : Fin {d} → BitVec {w}",
            "",
            "/-- Netlist-derived clock-edge transition: the `$adff` cones with the",
            "active-low reset (`ARST_VALUE` 0/0/1) and the `$dff` storage with the",
            "checked canonical write (hold on reset).  `clr_i` is tied to `false`;",
            "`push`/`pop` use the checked `full`/`empty` decode. -/",
            self.body(),
            "",
            "end RTLLink.Spec.Gen.PrimFifoD2",
            "",
        ]
        return "\n".join(lines)

    def report(self) -> dict:
        return {
            "cells": len(self.cells),
            "sha256": self.sha256,
            "checks": self.checks,
            "depth": self.depth,
            "width": self.word_width,
        }


def emit(json_path: Path, out_path: Path, *, check: bool = False) -> dict:
    """Validate the pinned image and write (or byte-compare) the Lean output.

    On any validation failure :class:`Refusal` is raised before a write; in
    ``--check`` mode a missing or differing output is also a refusal.
    """
    im = PrimFifoD2Image(json_path)
    text = im.text()
    rep = im.report()
    out = Path(out_path)
    if check:
        try:
            existing = out.read_text(encoding="utf-8")
        except FileNotFoundError:
            fail(f"{out}: --check: output file is missing")
        except OSError as exc:
            fail(f"{out}: cannot read output for --check: {exc}")
        if existing != text:
            fail(f"{out}: --check: generated Lean differs from the checked-in file")
        message = f"check ok: {out} is byte-identical"
    else:
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(text, encoding="utf-8")
        message = f"wrote {out}"
    return {
        "ok": True,
        "sha256": rep["sha256"],
        "cells": rep["cells"],
        "checks": rep["checks"],
        "depth": rep["depth"],
        "width": rep["width"],
        "out": str(out),
        "check": check,
        "message": message,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="python3 -m rtllink.emit_lean",
        description="Emit the checked RTLLink.Spec.Gen.PrimFifoD2 Lean module.",
    )
    parser.add_argument("--json", required=True, type=Path, help="pinned Yosys JSON image")
    parser.add_argument("--out", required=True, type=Path, help="Lean output path")
    parser.add_argument("--check", action="store_true", help="compare without writing")
    args = parser.parse_args(argv)
    try:
        result = emit(args.json, args.out, check=args.check)
    except Refusal as exc:
        print(f"refusal: {exc}", file=sys.stderr)
        return 2
    print(result["message"])
    return 0


if __name__ == "__main__":
    sys.exit(main())
