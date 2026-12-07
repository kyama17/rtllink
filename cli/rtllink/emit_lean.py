#!/usr/bin/env python3
"""Yosys-JSON -> Lean emitter for the pinned OpenTitan images.

This is a stdlib-only port of the ``--prim-fifo-d2``, ``--prim-arbiter-ppc-n4``,
``--prim-fifo-async-d4-w8`` and larger-parameter ``prim_arbiter_ppc`` blocks of
``scripts/yosys_to_lean.py`` (SilicaMine).  Only the frozen images are accepted:
the SHA-256 pins, cell censuses, port/parameter maps, cell cones and all bit
checks are kept verbatim; emitted namespaces/imports use RTLLink instead of
SilicaMine.  A mismatch raises :class:`Refusal` (CLI exit 2) and no output is
written.
"""

from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any

from . import image_cache

# The repository root of this port: cli/rtllink/emit_lean.py -> rtllink/.
ROOT = Path(__file__).resolve().parents[2]


class Refusal(Exception):
    """The netlist is outside the contracted subset; emit nothing."""


def fail(msg: str) -> None:
    raise Refusal(msg)


# A declared image outside its contracted JSON shape is a configuration error
# (CLI exit 2), never a raw traceback.  The import is local: config.py imports
# this module to build EMITTERS.
_INPUT_SHAPE_ERRORS = (json.JSONDecodeError, UnicodeDecodeError,
                       KeyError, TypeError, AttributeError, IndexError)


def _bad_image(what: str, exc: BaseException) -> None:
    from .config import ConfigError
    raise ConfigError(f"{what}: {exc}") from exc


def _image_tables(module: Any, what: str) -> None:
    """Fail closed when cells / ports / netnames are not JSON objects."""
    for key in ("cells", "ports", "netnames"):
        if not isinstance(module.get(key), dict):
            _bad_image(f"{what}: invalid netlist JSON: {key} must be an object",
                       TypeError(f"{key} must be an object"))


# ---------------------------------------------------------------------------
# Port-level control/data classification (issue #2, additive only).
#
# A control cone may only reach control ports, register Q (`mask`) or the
# pinned helper word (`arb_req`); `data_i`/`data_o` are the sole data endpoints.
# The table is shared with rtllink.cones so both readers agree on the class of
# every terminal atom.  Nothing in the pre-existing emit path is renamed: the
# generated Lean, checks and reports stay byte-for-byte unchanged.
# ---------------------------------------------------------------------------

PORT_ATOMS = {
    "clk_i": "clk", "rst_ni": "rst", "req_chk_i": "req_chk",
    "req_i": "req", "sel_i": "sel", "ready_i": "ready",
    "data_i": "data", "data_o": "data",
}
CONTROL_PORTS = frozenset({"clk_i", "rst_ni", "req_chk_i", "req_i", "sel_i",
                           "ready_i"})
DATA_PORTS = frozenset({"data_i", "data_o"})
PORT_CLASSES = {port: ("data" if atom == "data" else "control")
                for port, atom in PORT_ATOMS.items()}
CONTROL_ATOM_KINDS = frozenset({"mask", "clk", "rst", "req_chk", "req", "sel",
                                "ready", "arb_req"})
DATA_ATOM_KINDS = frozenset({"data"})
ATOM_KINDS_ALL = CONTROL_ATOM_KINDS | DATA_ATOM_KINDS | {"const"}


def port_class(port: str) -> str:
    """Classify a netlist port; an unknown port refuses (fail-closed)."""
    try:
        return PORT_CLASSES[port]
    except (KeyError, TypeError):
        fail(f"port {port!r} is not classified as control or data")


def atom_class(atom) -> str:
    """Classify a terminal AST atom as ``control``, ``data`` or ``constant``."""
    kind = atom[0] if isinstance(atom, (tuple, list)) and atom else None
    if kind in DATA_ATOM_KINDS:
        return "data"
    if kind in CONTROL_ATOM_KINDS:
        return "control"
    if kind == "const":
        return "constant"
    fail(f"unknown atom kind {kind!r}")


def atoms_in(expr) -> tuple:
    """Terminal atoms of a bit AST, sorted deterministically."""
    acc: set = set()

    def walk(node) -> None:
        if isinstance(node, tuple) and node and node[0] in ATOM_KINDS_ALL:
            acc.add(node)
            return
        if isinstance(node, (tuple, list)):
            for sub in node:
                walk(sub)

    walk(expr)
    return tuple(sorted(acc, key=lambda atom: (atom[0], tuple(atom[1:]))))


def split_atoms(atoms) -> tuple[tuple, tuple]:
    """Partition atoms into ``(control, data)``; constants belong to neither."""
    return (tuple(a for a in atoms if atom_class(a) == "control"),
            tuple(a for a in atoms if atom_class(a) == "data"))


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
            blob = image_cache.load(self.path)
        except OSError as exc:
            fail(f"{self.path}: cannot read the prim_fifo_sync image: {exc}")
        self.sha256 = blob.sha256
        if self.sha256 != PRIM_SHA256:
            fail(f"P9: image sha256 is {self.sha256}, the contract pins {PRIM_SHA256}")
        try:
            payload = blob.json()
            modules = payload["modules"]
        except _INPUT_SHAPE_ERRORS as exc:
            _bad_image(f"{self.path}: not a Yosys JSON with modules", exc)
        if not isinstance(modules, dict):
            _bad_image(f"{self.path}: not a Yosys JSON with modules",
                       TypeError("modules is not an object"))
        if set(modules) != {PRIM_MODULE}:
            fail(f"P1: the image has modules {sorted(modules)}, "
                 f"expected exactly {[PRIM_MODULE]}")
        self.module = modules[PRIM_MODULE]
        if not isinstance(self.module, dict):
            _bad_image(f"{self.path}: not a Yosys JSON with modules",
                       TypeError("module is not an object"))
        _image_tables(self.module, str(self.path))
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


# ---------------------------------------------------------------------------
# Stateful external block mode (issue #50, task `prim-arbiter-curiosity`)
#
# The pre-existing paths above stay byte-frozen.  This additive mode consumes
# the checked-in 18-cell JSON of the adapted OpenTitan `prim_arbiter_ppc` at
# N=4, DW=32, EnDataPort=0 (Yosys 0.71, shimA/ layout).  It refuses any change
# in SHA, census, ports, parameters, cell type, register reset or net name.
# Every cell is simulated bit-accurately under all 16 masks x 16 requests x
# 2 ready values; the closed forms emitted below are accepted only when they
# agree with the cell simulation (and with the named nets) on all 512 points.
# No blackbox, no x/z, no hand-edited Lean.
# ---------------------------------------------------------------------------

PPC_JSON = (ROOT / "examples" / "prim_arbiter_ppc" / "data" /
            "prim_arbiter_ppc_n4_edp0.json")
PPC_MODULE = "prim_arbiter_ppc"
PPC_OUT = ROOT / "lean" / "RTLLink" / "Spec" / "Gen" / "PrimArbiterPpcN4.lean"
PPC_EXPECTED_JSON_SHA256 = (
    "ad9c1233b6296bd85181a036da8058bd309d0471654d6b0d61b3ba35a8064d1c"
)
PPC_YOSYS = "0.71+164 (git sha1 9e75a4385)"
PPC_PIPELINE = (
    "read_verilog -sv -I hw/ip/prim/rtl shimA/prim_util_pkg.sv "
    "shimA/prim_leading_one_ppc.sv shimA/prim_arbiter_ppc.sv; "
    "chparam -set N 4 -set EnDataPort 0 prim_arbiter_ppc; "
    "hierarchy -top prim_arbiter_ppc; proc; opt_clean; flatten; "
    "delete t:$scopeinfo; opt_clean; write_json <out>"
)
PPC_ACCEPTED_CELLS = (
    "$adff", "$and", "$logic_and", "$logic_not", "$mux", "$or",
    "$reduce_or", "$xor",
)
PPC_CENSUS = {
    "$adff": 1, "$and": 1, "$logic_and": 2, "$logic_not": 1,
    "$mux": 7, "$or": 3, "$reduce_or": 2, "$xor": 1,
}
PPC_PORTS = {
    "clk_i": ("input", 1), "rst_ni": ("input", 1), "req_chk_i": ("input", 1),
    "req_i": ("input", 4), "data_i": ("input", 32), "ready_i": ("input", 1),
    "gnt_o": ("output", 4), "idx_o": ("output", 2), "valid_o": ("output", 1),
    "data_o": ("output", 32),
}
PPC_NETS = (
    "gen_normal_case.mask", "gen_normal_case.mask_next",
    "gen_normal_case.masked_req", "gen_normal_case.arb_req",
    "gen_normal_case.ppc_out", "gen_normal_case.winner",
    "gnt_o", "idx_o", "valid_o", "data_o",
)


def ppc_word(bits: list[int] | int) -> int:
    """A Yosys bit list (LSB first) as an integer, or a constant 0/1."""
    if isinstance(bits, int):
        return bits
    return sum(int(b) << i for i, b in enumerate(bits))


class PpcN4Image:
    """Bit-accurate reader for the pinned `prim_arbiter_ppc` image."""

    def __init__(self, path: Path) -> None:
        self.path = Path(path)
        try:
            blob = image_cache.load(self.path)
        except OSError as exc:
            fail(f"{path}: cannot read the pinned JSON: {exc}")
        self.sha256 = blob.sha256
        if self.sha256 != PPC_EXPECTED_JSON_SHA256:
            fail(f"{rel(path)}: sha256 {self.sha256} != {PPC_EXPECTED_JSON_SHA256}")
        try:
            payload = blob.json()
            modules = payload["modules"]
        except _INPUT_SHAPE_ERRORS as exc:
            _bad_image(f"{rel(path)}: not a Yosys JSON with modules", exc)
        if not isinstance(modules, dict):
            _bad_image(f"{rel(path)}: not a Yosys JSON with modules",
                       TypeError("modules is not an object"))
        module_name = "prim_arbiter_ppc"
        if module_name not in modules:
            fail(f"{rel(path)}: module {module_name!r} not found")
        self.module = modules[module_name]
        if not isinstance(self.module, dict):
            _bad_image(f"{rel(path)}: not a Yosys JSON with modules",
                       TypeError("module is not an object"))
        _image_tables(self.module, str(path))
        defaults = self.module.get("parameter_default_values", {})
        if set(defaults) != {"N", "DW", "EnDataPort"}:
            fail(f"parameter set {sorted(defaults)} is not N/DW/EnDataPort")
        for key, want in (("N", 4), ("DW", 32), ("EnDataPort", 0)):
            got = parse_bin(defaults[key], f"parameter {key!r}")
            if got != want:
                fail(f"parameter {key} = {got}, expected {want}")
        self.cells = self.module.get("cells", {})
        self.ports = self.module.get("ports", {})
        self.netnames = self.module.get("netnames", {})
        self._check_structure()
        self._scan_producers()
        self.ast_memo: dict[str, list[tuple]] = {}
        self.concrete_memo: dict[str, list[int]] = {}
        self.checks = 0
        self._verify()

    # -- pin checks ---------------------------------------------------------

    def _check_structure(self) -> None:
        census: dict[str, int] = {}
        for name, cell in self.cells.items():
            ctype = cell.get("type")
            if ctype not in PPC_ACCEPTED_CELLS:
                fail(f"unsupported cell type {ctype!r} at {name!r}")
            census[ctype] = census.get(ctype, 0) + 1
        if census != PPC_CENSUS:
            fail(f"cell census {json.dumps(dict(sorted(census.items())))} != "
                 f"{json.dumps(dict(sorted(PPC_CENSUS.items())))}")
        if set(self.ports) != set(PPC_PORTS):
            fail(f"ports {sorted(self.ports)} != {sorted(PPC_PORTS)}")
        for port, (direction, width) in PPC_PORTS.items():
            entry = self.ports[port]
            if entry.get("direction") != direction:
                fail(f"port {port!r}: direction {entry.get('direction')!r} != {direction!r}")
            bits = entry.get("bits", [])
            if len(bits) != width:
                fail(f"port {port!r}: width {len(bits)} != {width}")
        for net in PPC_NETS:
            if net not in self.netnames:
                fail(f"missing pinned net name {net!r}")
        regs = [n for n, c in self.cells.items() if c["type"] == "$adff"]
        if len(regs) != 1:
            fail(f"expected exactly one $adff, found {len(regs)}")
        reg = self.cells[regs[0]]
        p = reg.get("parameters", {})
        if parse_bin(p["WIDTH"], "mask WIDTH") != 4:
            fail("the sole $adff is not 4 bits wide")
        if parse_bin(p["ARST_POLARITY"], "mask ARST_POLARITY") != 0:
            fail("mask reset is not active-low (ARST_POLARITY = 0)")
        if parse_bin(p["ARST_VALUE"], "mask ARST_VALUE") != 0:
            fail("mask ARST_VALUE is not zero")
        if parse_bin(p["CLK_POLARITY"], "mask CLK_POLARITY") != 1:
            fail("mask register is not rising-edge")
        if reg["connections"]["Q"] != self.netnames["gen_normal_case.mask"]["bits"]:
            fail("the $adff Q is not the pinned `gen_normal_case.mask` net")
        if reg["connections"]["ARST"] != self.ports["rst_ni"]["bits"]:
            fail("the $adff ARST is not rst_ni")
        if reg["connections"]["CLK"] != self.ports["clk_i"]["bits"]:
            fail("the $adff CLK is not clk_i")
        if self.netnames["data_o"]["bits"] != ["1"] * 32:
            fail("data_o is not the all-ones constant at EnDataPort = 0")
        self.reg_name = regs[0]

    def _scan_producers(self) -> None:
        producers: dict[object, tuple] = {}

        def add(bit, producer: tuple, what: str) -> None:
            if isinstance(bit, str):
                fail(f"{what}: constant {bit!r} where a net bit was expected")
            if bit in producers:
                fail(f"net bit {bit} is multi-driven: {producers[bit]} and {producer}")
            producers[bit] = producer

        for port, entry in self.ports.items():
            if entry["direction"] != "input":
                continue
            for idx, bit in enumerate(entry["bits"]):
                add(bit, ("input", port, idx), f"port {port!r}")
        for name, cell in self.cells.items():
            if cell["type"] == "$adff":
                for idx, bit in enumerate(cell["connections"]["Q"]):
                    add(bit, ("reg", idx), f"$adff {name!r} Q")
            else:
                for idx, bit in enumerate(cell["connections"]["Y"]):
                    add(bit, ("cell", name, idx), f"cell {name!r} Y")
        self.producers = producers

    # -- symbolic and concrete bit evaluators ------------------------------

    def bit_ast(self, bit, stack: frozenset) -> tuple:
        if isinstance(bit, str):
            if bit not in ("0", "1"):
                fail(f"x/z connection constant {bit!r}")
            return ("const", int(bit))
        prod = self.producers.get(bit)
        if prod is None:
            fail(f"net bit {bit} is undriven")
        if prod[0] == "reg":
            return ("mask", prod[1])
        if prod[0] == "input":
            port, idx = prod[1], prod[2]
            if port == "req_i":
                return ("req", idx)
            if port == "ready_i":
                return ("ready",)
            fail(f"the control cone reads {port!r}; only req_i and ready_i are allowed")
        name = prod[1]
        if name in stack:
            fail(f"combinational cycle through cell {name!r}")
        if name not in self.ast_memo:
            self.ast_memo[name] = self.cell_ast(name, frozenset(stack | {name}))
        return self.ast_memo[name][prod[2]]

    def cell_ast(self, name: str, stack: frozenset) -> list[tuple]:
        cell = self.cells[name]
        ctype = cell["type"]
        conns = cell["connections"]
        p = cell.get("parameters", {})
        a = [self.bit_ast(b, stack) for b in conns.get("A", [])]
        b = [self.bit_ast(b, stack) for b in conns.get("B", [])]
        s = [self.bit_ast(x, stack) for x in conns.get("S", [])]
        if ctype in ("$and", "$or", "$xor"):
            if len(a) != len(b):
                fail(f"{name}: operand width mismatch")
            out = [(ctype[1:], x, y) for x, y in zip(a, b)]
        elif ctype == "$mux":
            if len(s) != 1 or len(a) != len(b):
                fail(f"{name}: $mux select/word width mismatch")
            out = [("mux", s[0], x, y) for x, y in zip(a, b)]
        elif ctype == "$reduce_or":
            out = [("orall", a)]
        elif ctype == "$logic_not":
            out = [("not", ("orall", a))]
        elif ctype == "$logic_and":
            if len(a) != 1 or len(b) != 1:
                fail(f"{name}: logic_and is only accepted on control bits")
            out = [("and", a[0], b[0])]
        else:
            fail(f"unsupported control cell type {ctype!r} at {name!r}")
        y = conns.get("Y", [])
        if len(y) != len(out):
            fail(f"{name}: Y width {len(y)} != evaluated width {len(out)}")
        return out

    @staticmethod
    def eval_ast(expr: tuple, env: dict) -> bool:
        kind = expr[0]
        if kind == "const":
            return bool(expr[1])
        if kind == "req":
            return bool(env["req"][expr[1]])
        if kind == "mask":
            return bool(env["mask"][expr[1]])
        if kind == "ready":
            return bool(env["ready"])
        if kind == "and":
            return PpcN4Image.eval_ast(expr[1], env) and PpcN4Image.eval_ast(expr[2], env)
        if kind == "or":
            return PpcN4Image.eval_ast(expr[1], env) or PpcN4Image.eval_ast(expr[2], env)
        if kind == "xor":
            return PpcN4Image.eval_ast(expr[1], env) != PpcN4Image.eval_ast(expr[2], env)
        if kind == "not":
            return not PpcN4Image.eval_ast(expr[1], env)
        if kind == "orall":
            return any(PpcN4Image.eval_ast(x, env) for x in expr[1])
        if kind == "mux":
            # Y = S ? B : A (Yosys `$mux`: A is the false arm).
            return (PpcN4Image.eval_ast(expr[3], env) if PpcN4Image.eval_ast(expr[1], env)
                    else PpcN4Image.eval_ast(expr[2], env))
        fail(f"internal: unknown AST node {kind!r}")

    def concrete_bit(self, bit, env: dict, stack: frozenset) -> int:
        if isinstance(bit, str):
            if bit not in ("0", "1"):
                fail(f"x/z connection constant {bit!r}")
            return int(bit)
        prod = self.producers[bit]
        if prod[0] == "reg":
            return env["mask"][prod[1]]
        if prod[0] == "input":
            port, idx = prod[1], prod[2]
            if port == "req_i":
                return env["req"][idx]
            if port == "ready_i":
                return int(env["ready"])
            fail(f"the control cone reads {port!r}")
        name = prod[1]
        if name in stack:
            fail(f"combinational cycle through cell {name!r}")
        if name not in self.concrete_memo:
            self.concrete_memo[name] = self.concrete_cell(name, env,
                                                          frozenset(stack | {name}))
        return self.concrete_memo[name][prod[2]]

    def concrete_cell(self, name: str, env: dict, stack: frozenset) -> list[int]:
        cell = self.cells[name]
        ctype = cell["type"]
        p = cell.get("parameters", {})
        c = cell["connections"]

        def bits(port: str) -> list[int]:
            return [self.concrete_bit(x, env, stack) for x in c.get(port, [])]

        a, b, s = bits("A"), bits("B"), bits("S")
        if ctype in ("$and", "$or", "$xor"):
            op = {"$and": lambda x, y: x & y, "$or": lambda x, y: x | y,
                  "$xor": lambda x, y: x ^ y}[ctype]
            out = [op(x, y) for x, y in zip(a, b)]
        elif ctype == "$mux":
            out = [y if s[0] else x for x, y in zip(a, b)]
        elif ctype == "$reduce_or":
            out = [int(any(a))]
        elif ctype == "$logic_not":
            out = [int(not any(a))]
        elif ctype == "$logic_and":
            out = [a[0] & b[0]]
        else:
            fail(f"unsupported control cell type {ctype!r} at {name!r}")
        for port, key in (("A", "A_WIDTH"), ("B", "B_WIDTH"), ("Y", "Y_WIDTH")):
            if key in p and len(c.get(port, [])) != parse_bin(p[key], f"{name}.{key}"):
                fail(f"{name}: {port} width differs from its parameter")
        return out

    # -- exhaustive agreement check ----------------------------------------

    def _verify(self) -> None:
        d_bits = self.cells[self.reg_name]["connections"]["D"]
        ports_out = ("gnt_o", "idx_o", "valid_o", "data_o")
        for mask in range(1 << 4):
            for req in range(1 << 4):
                for ready in (False, True):
                    env = {"mask": [(mask >> i) & 1 for i in range(4)],
                           "req": [(req >> i) & 1 for i in range(4)],
                           "ready": ready}
                    self.concrete_memo = {}
                    self.ast_memo = {}
                    masked = mask & req
                    arb = masked if masked else req
                    # ppc_out[i] = OR_{j <= i} arb_req[j]
                    p = 0
                    for i in range(4):
                        if arb & ((1 << (i + 1)) - 1):
                            p |= 1 << i
                    winner = p ^ ((p << 1) & 0xF)
                    valid = req != 0
                    if valid and ready:
                        next_mask = (p << 1) & 0xF
                    elif valid and not ready:
                        next_mask = p
                    else:
                        next_mask = mask
                    gnt = winner if ready else 0
                    idx = (3 if winner & 8 else 2 if winner & 4
                           else 1 if winner & 2 else 0)
                    # 1. the emitted symbolic cone must equal the cell cone
                    for bit in d_bits:
                        want = self.concrete_bit(bit, env, frozenset())
                        got = int(self.eval_ast(self.bit_ast(bit, frozenset()), env))
                        if want != got:
                            fail(f"AST/cell mismatch on mask D at mask={mask} "
                                 f"req={req} ready={ready}")
                        self.checks += 1
                    for port in ports_out:
                        for i, bit in enumerate(self.ports[port]["bits"]):
                            want = self.concrete_bit(bit, env, frozenset())
                            got = int(self.eval_ast(self.bit_ast(bit, frozenset()), env))
                            if want != got:
                                fail(f"AST/cell mismatch on {port}[{i}] at "
                                     f"mask={mask} req={req} ready={ready}")
                            self.checks += 1
                    # 2. the named nets must be the closed forms we emit
                    named = {
                        "gen_normal_case.masked_req": (masked, 4),
                        "gen_normal_case.arb_req": (arb, 4),
                        "gen_normal_case.ppc_out": (p, 4),
                        "gen_normal_case.winner": (winner, 4),
                        "gen_normal_case.mask_next": ((p << 1) & 0xF, 4),
                        "gen_normal_case.mask": (mask, 4),
                        "gnt_o": (gnt, 4),
                        "idx_o": (idx, 2),
                        "valid_o": (int(valid), 1),
                        "data_o": (0xFFFFFFFF, 32),
                    }
                    for net, (want, width) in named.items():
                        bits = self.netnames[net]["bits"]
                        if len(bits) != width:
                            fail(f"net {net!r} has width {len(bits)}, expected {width}")
                        for i, bit in enumerate(bits):
                            got = self.concrete_bit(bit, env, frozenset())
                            if got != ((want >> i) & 1):
                                fail(f"net {net!r}[{i}] differs from the emitted "
                                     f"closed form at mask={mask} req={req} "
                                     f"ready={ready}")
                            self.checks += 1
                    # 3. the next-state word itself (before the async reset)
                    for i in range(4):
                        got = self.concrete_bit(d_bits[i], env, frozenset())
                        if got != ((next_mask >> i) & 1):
                            fail(f"mask D[{i}] differs from maskNext at mask={mask} "
                                 f"req={req} ready={ready}")
                        self.checks += 1

    # -- emission -----------------------------------------------------------

    def text(self) -> str:
        census = ", ".join(f"{t} {PPC_CENSUS[t]}" for t in sorted(PPC_CENSUS))
        trues = ", ".join(["true"] * 32)
        return "\n".join([
            "-- Generated by cli/rtllink/emit_lean.py --prim-arbiter-ppc-n4.",
            "-- DO NOT EDIT: re-run the emitter instead.",
            "--",
            f"-- source: {rel(self.path)}",
            f"-- json sha256: {self.sha256}",
            f"-- yosys: {PPC_YOSYS}",
            f"-- pipeline: {PPC_PIPELINE}",
            "-- module: prim_arbiter_ppc  parameters: N = 4, DW = 32, EnDataPort = 0",
            f"-- cells: {len(self.cells)} ({census})",
            f"-- accepted cells: {' '.join(PPC_ACCEPTED_CELLS)}",
            f"-- all {len(self.cells)} cells were simulated for all 16 masks x 16 "
            f"requests x 2 ready values ({self.checks} bit checks); the emitted",
            "-- closed forms agree with the cell cone and every pinned net name.",
            "-- no bv_decide, no native_decide, no custom axiom: the link file",
            "-- closes the one-step theorems over the 16x16x2 state/input space.",
            "",
            "import Mathlib.Tactic.DeriveFintype",
            "import Mathlib.Data.Fintype.Sigma",
            "import Mathlib.Data.FinEnum",
            "",
            "set_option autoImplicit false",
            "",
            "namespace RTLLink.Spec.Gen.PrimArbiterPpcN4",
            "",
            "/-- Combinational observables of the adapted OpenTitan block. -/",
            "structure PpcOut where",
            "  /-- `gnt_o`, LE: `gnt.getLsbD i` grants requester `i`. -/",
            "  gnt : BitVec 4",
            "  /-- `idx_o`, the leading-one index. -/",
            "  idx : BitVec 2",
            "  /-- `valid_o`, `req_i != 0`. -/",
            "  valid : Bool",
            "  /-- `data_o`, the constant all-ones word at `EnDataPort = 0`. -/",
            "  data : BitVec 32",
            "  deriving DecidableEq, Fintype, Repr",
            "",
            "/-- The sole `$adff`: the 4-bit rotating mask. -/",
            "structure GState where",
            "  mask : BitVec 4",
            "  deriving DecidableEq, Fintype, Repr",
            "",
            "/-- `masked_req = mask & req`; a zero mask lets the raw request through. -/",
            "def arbReq (s : GState) (req : BitVec 4) : BitVec 4 :=",
            "  let masked := s.mask &&& req",
            "  if masked = 0 then req else masked",
            "",
            "/-- Prefix OR of `arbReq`: `ppc[i] = OR_{j<=i} arbReq[j]`. -/",
            "def ppcOut (s : GState) (req : BitVec 4) : BitVec 4 :=",
            "  let a := arbReq s req",
            "  BitVec.ofBoolListLE",
            "    [a.getLsbD 0,",
            "     a.getLsbD 0 || a.getLsbD 1,",
            "     a.getLsbD 0 || a.getLsbD 1 || a.getLsbD 2,",
            "     a.getLsbD 0 || a.getLsbD 1 || a.getLsbD 2 || a.getLsbD 3]",
            "",
            "/-- `winner = ppc_out ^ {ppc_out[2:0], 0}`, one-hot-or-zero. -/",
            "def winner (s : GState) (req : BitVec 4) : BitVec 4 :=",
            "  (ppcOut s req) ^^^ ((ppcOut s req) <<< 1)",
            "",
            "/-- The leading-one index, priority 3 > 2 > 1 > 0. -/",
            "def index (s : GState) (req : BitVec 4) : BitVec 2 :=",
            "  let w := winner s req",
            "  if w.getLsbD 3 then 3 else if w.getLsbD 2 then 2",
            "  else if w.getLsbD 1 then 1 else 0",
            "",
            "/-- Mask update, before the asynchronous reset: on acceptance the",
            "-- prefix-OR word shifts left; under backpressure it is held whole. -/",
            "def maskNext (s : GState) (req : BitVec 4) (ready : Bool) : BitVec 4 :=",
            "  let p := ppcOut s req",
            "  let v := req != 0",
            "  if v && ready then BitVec.ofBoolListLE [false, p.getLsbD 0, p.getLsbD 1, p.getLsbD 2]",
            "  else if v && !ready then p else s.mask",
            "",
            "/-- Netlist-derived clock-edge transition (active-low async reset). -/",
            "def step (s : GState) (rst_n : Bool) (req : BitVec 4) (ready : Bool) : GState :=",
            "  { mask := if rst_n then maskNext s req ready else 0 }",
            "",
            "/-- Netlist-derived combinational output. -/",
            "def out (s : GState) (req : BitVec 4) (ready : Bool) : PpcOut :=",
            "  { gnt := if ready then winner s req else 0",
            "    idx := index s req",
            "    valid := req != 0",
            f"    data := BitVec.ofBoolListLE [{trues}] }}",
            "",
            "/-- The post-reset state: `ARST_VALUE = 0000`. -/",
            "def init : GState := { mask := 0 }",
            "",
            "end RTLLink.Spec.Gen.PrimArbiterPpcN4",
            "",
        ]) + ""

    def report(self) -> dict:
        return {
            "cells": len(self.cells),
            "sha256": self.sha256,
            "checks": self.checks,
            "n": 4,
            "dw": 32,
            "edp": 0,
        }


# ---------------------------------------------------------------------------
# Larger-parameter modes (issue #52, task `model-reduce-bench`)
#
# Additive only: the N=4/EnDataPort=0 path above and every pre-existing emitter
# path are byte-frozen.  Two new images use the SAME shimA/Yosys 0.71 pin as
# issue #50 (only chparam changes): N=4/EnDataPort=1/DW=8 (22 cells) and
# N=8/EnDataPort=0/DW=32 (26 cells).  The 34-cell both-on image is out of scope.
# Every cell is evaluated bit-accurately under ALL control assignments (mask x
# request x ready), and for the EDP=1 image under multiple data patterns; any
# SHA/census/port/name/closed-form mismatch refuses before writing any file.
# No blackbox, no x/z, no hand-edited Lean and no ASIClib code.
# ---------------------------------------------------------------------------

MRB_DATA = ROOT / "examples" / "prim_arbiter_wide" / "data"
MRB_YOSYS = "0.71+164 (git sha1 9e75a4385)"
MRB_ACCEPTED_CELLS = PPC_ACCEPTED_CELLS
MRB_IMAGES = {
    "n4_edp1_dw8": {
        "flag": "--prim-arbiter-ppc-n4-edp1-dw8",
        "json": MRB_DATA / "prim_arbiter_ppc_n4_edp1_dw8.json",
        "out": ROOT / "lean" / "RTLLink" / "Spec" / "Gen" /
               "PrimArbiterPpcN4Edp1Dw8.lean",
        "sha256": "8326c31769f6980f6667a74acd0c55c53dde44dc0c1342d9e04856b3d1d654f7",
        "n": 4, "dw": 8, "edp": 1, "idw": 2,
        "census": {"$adff": 1, "$and": 1, "$logic_and": 2, "$logic_not": 1,
                   "$mux": 11, "$or": 3, "$reduce_or": 2, "$xor": 1},
        "namespace": "RTLLink.Spec.Gen.PrimArbiterPpcN4Edp1Dw8",
        "pipeline": (
            "read_verilog -sv -I hw/ip/prim/rtl shimA/prim_util_pkg.sv "
            "shimA/prim_leading_one_ppc.sv shimA/prim_arbiter_ppc.sv; "
            "chparam -set N 4 -set EnDataPort 1 -set DW 8 prim_arbiter_ppc; "
            "hierarchy -top prim_arbiter_ppc; proc; opt_clean; flatten; "
            "delete t:$scopeinfo; opt_clean; write_json <out>"
        ),
    },
    "n8_edp0_dw32": {
        "flag": "--prim-arbiter-ppc-n8-edp0",
        "json": MRB_DATA / "prim_arbiter_ppc_n8_edp0_dw32.json",
        "out": ROOT / "lean" / "RTLLink" / "Spec" / "Gen" /
               "PrimArbiterPpcN8Edp0.lean",
        "sha256": "5e2e8d482a1858b9c65e0e1ad8bbd9b79bdfd7e7a42df7ce2c434970c349fafa",
        "n": 8, "dw": 32, "edp": 0, "idw": 3,
        "census": {"$adff": 1, "$and": 1, "$logic_and": 2, "$logic_not": 1,
                   "$mux": 11, "$or": 7, "$reduce_or": 2, "$xor": 1},
        "namespace": "RTLLink.Spec.Gen.PrimArbiterPpcN8Edp0",
        "pipeline": (
            "read_verilog -sv -I hw/ip/prim/rtl shimA/prim_util_pkg.sv "
            "shimA/prim_leading_one_ppc.sv shimA/prim_arbiter_ppc.sv; "
            "chparam -set N 8 -set EnDataPort 0 prim_arbiter_ppc; "
            "hierarchy -top prim_arbiter_ppc; proc; opt_clean; flatten; "
            "delete t:$scopeinfo; opt_clean; write_json <out>"
        ),
    },
}


class PpcLargeImage:
    """Bit-accurate reader/emitter for the two pinned larger prim_arbiter_ppc
    images.  The closed forms are accepted only after all cells have been
    evaluated on the whole control space (and, at EDP=1, on several data
    patterns that distinguish every lane of the mux chain)."""

    def __init__(self, key: str, json_path: Path | None = None) -> None:
        if key not in MRB_IMAGES:
            fail(f"unknown model-reduce-bench image {key!r}")
        self.key = key
        cfg = MRB_IMAGES[key]
        self.cfg = cfg
        self.n: int = cfg["n"]
        self.dw: int = cfg["dw"]
        self.edp: int = cfg["edp"]
        self.path = Path(json_path) if json_path is not None else Path(cfg["json"])
        try:
            blob = image_cache.load(self.path)
        except OSError as exc:
            fail(f"{self.path}: cannot read the pinned JSON: {exc}")
        self.sha256 = blob.sha256
        if self.sha256 != cfg["sha256"]:
            fail(f"{rel(self.path)}: sha256 {self.sha256} != {cfg['sha256']}")
        try:
            payload = blob.json()
            modules = payload["modules"]
        except _INPUT_SHAPE_ERRORS as exc:
            _bad_image(f"{rel(self.path)}: not a Yosys JSON with modules", exc)
        if not isinstance(modules, dict):
            _bad_image(f"{rel(self.path)}: not a Yosys JSON with modules",
                       TypeError("modules is not an object"))
        if "prim_arbiter_ppc" not in modules:
            fail(f"{rel(self.path)}: module prim_arbiter_ppc not found")
        self.module = modules["prim_arbiter_ppc"]
        if not isinstance(self.module, dict):
            _bad_image(f"{rel(self.path)}: not a Yosys JSON with modules",
                       TypeError("module is not an object"))
        _image_tables(self.module, str(self.path))
        defaults = self.module.get("parameter_default_values", {})
        if set(defaults) != {"N", "DW", "EnDataPort"}:
            fail(f"parameter set {sorted(defaults)} is not N/DW/EnDataPort")
        expect = {"N": self.n, "DW": self.dw, "EnDataPort": self.edp}
        for k, want in expect.items():
            got = parse_bin(defaults[k], f"parameter {k!r}")
            if got != want:
                fail(f"parameter {k} = {got}, expected {want}")
        self.cells = self.module.get("cells", {})
        self.ports = self.module.get("ports", {})
        self.netnames = self.module.get("netnames", {})
        self._check_structure()
        self._scan_producers()
        self.ast_memo: dict[str, list[tuple]] = {}
        self.concrete_memo: dict[str, list[int]] = {}
        self._control_checked: set = set()
        self.checks = 0
        self.assignments = 0
        self.data_patterns = 0
        self._verify()

    # -- pin checks ---------------------------------------------------------

    def _check_structure(self) -> None:
        census: dict[str, int] = {}
        for name, cell in self.cells.items():
            ctype = cell.get("type")
            if ctype not in MRB_ACCEPTED_CELLS:
                fail(f"unsupported cell type {ctype!r} at {name!r}")
            census[ctype] = census.get(ctype, 0) + 1
        if census != self.cfg["census"]:
            fail(f"cell census {json.dumps(dict(sorted(census.items())))} != "
                 f"{json.dumps(dict(sorted(self.cfg['census'].items())))}")
        expected_ports = {
            "clk_i": ("input", 1), "rst_ni": ("input", 1),
            "req_chk_i": ("input", 1), "req_i": ("input", self.n),
            "data_i": ("input", self.dw), "ready_i": ("input", 1),
            "gnt_o": ("output", self.n), "idx_o": ("output", self.cfg["idw"]),
            "valid_o": ("output", 1), "data_o": ("output", self.dw),
        }
        if set(self.ports) != set(expected_ports):
            fail(f"ports {sorted(self.ports)} != {sorted(expected_ports)}")
        for port, (direction, width) in expected_ports.items():
            entry = self.ports[port]
            if entry.get("direction") != direction:
                fail(f"port {port!r}: direction {entry.get('direction')!r} != {direction!r}")
            if len(entry.get("bits", [])) != width:
                fail(f"port {port!r}: width {len(entry.get('bits', []))} != {width}")
        pinned_nets = (
            "gen_normal_case.mask", "gen_normal_case.mask_next",
            "gen_normal_case.masked_req", "gen_normal_case.arb_req",
            "gen_normal_case.ppc_out", "gen_normal_case.winner",
            "gnt_o", "idx_o", "valid_o", "data_o",
        )
        for net in pinned_nets:
            if net not in self.netnames:
                fail(f"missing pinned net name {net!r}")
        regs = [n for n, c in self.cells.items() if c["type"] == "$adff"]
        if len(regs) != 1:
            fail(f"expected exactly one $adff, found {len(regs)}")
        reg = self.cells[regs[0]]
        p = reg.get("parameters", {})
        checks = (("WIDTH", self.n), ("ARST_POLARITY", 0), ("ARST_VALUE", 0),
                  ("CLK_POLARITY", 1))
        for key, want in checks:
            got = parse_bin(p[key], f"mask {key}")
            if got != want:
                fail(f"mask {key} = {got}, expected {want}")
        if reg["connections"]["Q"] != self.netnames["gen_normal_case.mask"]["bits"]:
            fail("the $adff Q is not the pinned `gen_normal_case.mask` net")
        if reg["connections"]["ARST"] != self.ports["rst_ni"]["bits"]:
            fail("the $adff ARST is not rst_ni")
        if reg["connections"]["CLK"] != self.ports["clk_i"]["bits"]:
            fail("the $adff CLK is not clk_i")
        if self.edp == 0 and self.netnames["data_o"]["bits"] != ["1"] * self.dw:
            fail("data_o is not the all-ones constant at EnDataPort = 0")
        if self.edp == 1 and self.netnames["data_o"]["bits"] == ["1"] * self.dw:
            fail("data_o is still the all-ones constant at EnDataPort = 1")
        self.reg_name = regs[0]

    def _scan_producers(self) -> None:
        producers: dict[object, tuple] = {}

        def add(bit, producer: tuple, what: str) -> None:
            if isinstance(bit, str):
                fail(f"{what}: constant {bit!r} where a net bit was expected")
            if bit in producers:
                fail(f"net bit {bit} is multi-driven: {producers[bit]} and {producer}")
            producers[bit] = producer

        for port, entry in self.ports.items():
            if entry["direction"] != "input":
                continue
            for idx, bit in enumerate(entry["bits"]):
                add(bit, ("input", port, idx), f"port {port!r}")
        for name, cell in self.cells.items():
            if cell["type"] == "$adff":
                for idx, bit in enumerate(cell["connections"]["Q"]):
                    add(bit, ("reg", idx), f"$adff {name!r} Q")
            else:
                for idx, bit in enumerate(cell["connections"]["Y"]):
                    add(bit, ("cell", name, idx), f"cell {name!r} Y")
        self.producers = producers

    # -- symbolic / concrete cell evaluation --------------------------------

    def bit_ast(self, bit, stack: frozenset, *, role: str = "any") -> tuple:
        """Symbolic cone of one bit.

        The default ``role="any"`` is the frozen emitter path.  With
        ``role="control"`` a data port refuses at the source, so a data atom
        can never be folded into a control cone (issue #2).
        """
        if isinstance(bit, str):
            if bit not in ("0", "1"):
                fail(f"x/z connection constant {bit!r}")
            return ("const", int(bit))
        prod = self.producers.get(bit)
        if prod is None:
            fail(f"net bit {bit} is undriven")
        if prod[0] == "reg":
            return ("mask", prod[1])
        if prod[0] == "input":
            port, idx = prod[1], prod[2]
            cls = port_class(port)
            atom = PORT_ATOMS[port]
            if cls == "data":
                if self.edp == 0 or role == "control":
                    fail(f"{role} cone reads data port {port!r}"
                         f"{' at EDP=0' if self.edp == 0 else ''}")
                return (atom, idx)
            if atom in ("clk", "rst", "req_chk"):
                fail(f"the cone does not model {port!r}")
            if atom == "req":
                return ("req", idx)
            if atom == "ready":
                return ("ready",)
            if atom == "sel":
                return ("sel", idx)
            fail(f"the cone reads unsupported control port {port!r}")
        name = prod[1]
        if name in stack:
            fail(f"combinational cycle through cell {name!r}")
        if name not in self.ast_memo:
            self.ast_memo[name] = self.cell_ast(
                name, frozenset(stack | {name}), role=role)
        return self.ast_memo[name][prod[2]]

    def control_ast(self, bit, stack: frozenset = frozenset()) -> tuple:
        """A control bit AST, re-checked after memoised cell expansion.

        The role guard in :meth:`bit_ast` refuses data ports at the source; the
        postcondition also covers the case where a cell AST was memoised by a
        data cone earlier and would otherwise leak data atoms through the memo.
        """
        ast = self.bit_ast(bit, stack, role="control")
        if bit not in self._control_checked:
            _, data = split_atoms(atoms_in(ast))
            if data:
                fail(f"control cone reads data atoms: {data}")
            # The netlist graph is static: one postcondition per bit is enough
            # even though `_verify` rebuilds the AST memo per assignment.
            self._control_checked.add(bit)
        return ast

    def cell_ast(self, name: str, stack: frozenset, *, role: str = "any") -> list[tuple]:
        cell = self.cells[name]
        ctype = cell["type"]
        conns = cell["connections"]
        a = [self.bit_ast(b, stack, role=role) for b in conns.get("A", [])]
        b = [self.bit_ast(b, stack, role=role) for b in conns.get("B", [])]
        s = [self.bit_ast(x, stack, role=role) for x in conns.get("S", [])]
        if ctype in ("$and", "$or", "$xor"):
            if len(a) != len(b):
                fail(f"{name}: operand width mismatch")
            out = [(ctype[1:], x, y) for x, y in zip(a, b)]
        elif ctype == "$mux":
            if len(s) != 1 or len(a) != len(b):
                fail(f"{name}: $mux select/word width mismatch")
            out = [("mux", s[0], x, y) for x, y in zip(a, b)]
        elif ctype == "$reduce_or":
            out = [("orall", a)]
        elif ctype == "$logic_not":
            out = [("not", ("orall", a))]
        elif ctype == "$logic_and":
            if len(a) != 1 or len(b) != 1:
                fail(f"{name}: logic_and is only accepted on control bits")
            out = [("and", a[0], b[0])]
        else:
            fail(f"unsupported control cell type {ctype!r} at {name!r}")
        y = conns.get("Y", [])
        if len(y) != len(out):
            fail(f"{name}: Y width {len(y)} != evaluated width {len(out)}")
        return out

    @staticmethod
    def eval_ast(expr: tuple, env: dict) -> bool:
        kind = expr[0]
        if kind == "const":
            return bool(expr[1])
        if kind == "req":
            return bool(env["req"][expr[1]])
        if kind == "mask":
            return bool(env["mask"][expr[1]])
        if kind == "ready":
            return bool(env["ready"])
        if kind == "data":
            return bool(env["data"][expr[1]])
        if kind == "and":
            return PpcLargeImage.eval_ast(expr[1], env) and PpcLargeImage.eval_ast(expr[2], env)
        if kind == "or":
            return PpcLargeImage.eval_ast(expr[1], env) or PpcLargeImage.eval_ast(expr[2], env)
        if kind == "xor":
            return PpcLargeImage.eval_ast(expr[1], env) != PpcLargeImage.eval_ast(expr[2], env)
        if kind == "not":
            return not PpcLargeImage.eval_ast(expr[1], env)
        if kind == "orall":
            return any(PpcLargeImage.eval_ast(x, env) for x in expr[1])
        if kind == "mux":
            # Y = S ? B : A (Yosys `$mux`: A is the false arm).
            return (PpcLargeImage.eval_ast(expr[3], env)
                    if PpcLargeImage.eval_ast(expr[1], env)
                    else PpcLargeImage.eval_ast(expr[2], env))
        fail(f"internal: unknown AST node {kind!r}")

    def concrete_bit(self, bit, env: dict, stack: frozenset) -> int:
        if isinstance(bit, str):
            if bit not in ("0", "1"):
                fail(f"x/z connection constant {bit!r}")
            return int(bit)
        prod = self.producers[bit]
        if prod[0] == "reg":
            return env["mask"][prod[1]]
        if prod[0] == "input":
            port, idx = prod[1], prod[2]
            if port == "req_i":
                return env["req"][idx]
            if port == "ready_i":
                return int(env["ready"])
            if port == "data_i" and self.edp == 1:
                return env["data"][idx]
            fail(f"the control cone reads {port!r}")
        name = prod[1]
        if name in stack:
            fail(f"combinational cycle through cell {name!r}")
        if name not in self.concrete_memo:
            self.concrete_memo[name] = self.concrete_cell(
                name, env, frozenset(stack | {name}))
        return self.concrete_memo[name][prod[2]]

    def concrete_cell(self, name: str, env: dict, stack: frozenset) -> list[int]:
        cell = self.cells[name]
        ctype = cell["type"]
        p = cell.get("parameters", {})
        c = cell["connections"]

        def bits(port: str) -> list[int]:
            return [self.concrete_bit(x, env, stack) for x in c.get(port, [])]

        a, b, s = bits("A"), bits("B"), bits("S")
        if ctype in ("$and", "$or", "$xor"):
            op = {"$and": lambda x, y: x & y, "$or": lambda x, y: x | y,
                  "$xor": lambda x, y: x ^ y}[ctype]
            out = [op(x, y) for x, y in zip(a, b)]
        elif ctype == "$mux":
            out = [y if s[0] else x for x, y in zip(a, b)]
        elif ctype == "$reduce_or":
            out = [int(any(a))]
        elif ctype == "$logic_not":
            out = [int(not any(a))]
        elif ctype == "$logic_and":
            out = [a[0] & b[0]]
        else:
            fail(f"unsupported control cell type {ctype!r} at {name!r}")
        for port, key in (("A", "A_WIDTH"), ("B", "B_WIDTH"), ("Y", "Y_WIDTH")):
            if key in p and len(c.get(port, [])) != parse_bin(p[key], f"{name}.{key}"):
                fail(f"{name}: {port} width differs from its parameter")
        return out

    # -- exhaustive agreement check ----------------------------------------

    def _patterns(self) -> list[list[int]]:
        # The pinned #50 shim declares `data_i` as a single [DW-1:0] word, so
        # `data_i[i]` is ONE bit (zero-extended into data_o).  Each lane word is
        # therefore restricted to a zero-extended bit; these patterns separate
        # every select of the mux chain and the no-request case.
        if self.edp == 0:
            return [[1] * self.dw]
        patterns = [[0] * self.n]
        for lane in range(self.n):
            patterns.append([1 if i == lane else 0 for i in range(self.n)])
        patterns.append([1] * self.n)
        return patterns

    def _verify(self) -> None:
        n = self.n
        allmask = (1 << n) - 1
        d_bits = self.cells[self.reg_name]["connections"]["D"]
        ports_out = ("gnt_o", "idx_o", "valid_o", "data_o")
        patterns = self._patterns()
        self.data_patterns = len(patterns)
        for mask in range(1 << n):
            for req in range(1 << n):
                for ready in (False, True):
                    for data in patterns:
                        env = {
                            "mask": [(mask >> i) & 1 for i in range(n)],
                            "req": [(req >> i) & 1 for i in range(n)],
                            "ready": ready,
                            # `data_i` is ONE [DW-1:0] word; lane i is bit i.
                            "data": [(data[i] & 1) if i < len(data) else 0
                                     for i in range(self.dw)],
                        }
                        self.concrete_memo = {}
                        self.ast_memo = {}
                        masked = mask & req
                        arb = masked if masked else req
                        p = 0
                        for i in range(n):
                            if arb & ((1 << (i + 1)) - 1):
                                p |= 1 << i
                        # The emitted bitwise prefix OR must equal the cell cone.
                        bit_ppc = 0
                        for k in range(n):
                            bit_ppc |= (arb << k) & allmask
                        if bit_ppc != p:
                            fail(f"emitted bitwise ppc {bit_ppc} != cell ppc {p} "
                                 f"at mask={mask} req={req}")
                        winner = p ^ ((p << 1) & allmask)
                        valid = req != 0
                        if valid and ready:
                            next_mask = (p << 1) & allmask
                        elif valid and not ready:
                            next_mask = p
                        else:
                            next_mask = mask
                        gnt = winner if ready else 0
                        idx = next(i for i in range(n - 1, -1, -1)
                                   if winner & (1 << i)) if winner else 0
                        data_o = ((1 << self.dw) - 1) if self.edp == 0 else (
                            0 if req == 0 else data[idx])
                        for bit in d_bits:
                            want = self.concrete_bit(bit, env, frozenset())
                            got = int(self.eval_ast(self.control_ast(bit), env))
                            if want != got:
                                fail(f"AST/cell mismatch on mask D at mask={mask} "
                                     f"req={req} ready={ready}")
                            self.checks += 1
                        for port in ports_out:
                            for i, bit in enumerate(self.ports[port]["bits"]):
                                want = self.concrete_bit(bit, env, frozenset())
                                # `data_o` is the one data cone at EDP=1; all
                                # other observables must stay control-only.
                                ast = (self.bit_ast(bit, frozenset())
                                       if port == "data_o" else self.control_ast(bit))
                                got = int(self.eval_ast(ast, env))
                                if want != got:
                                    fail(f"AST/cell mismatch on {port}[{i}] at "
                                         f"mask={mask} req={req} ready={ready}")
                                self.checks += 1
                        named = {
                            "gen_normal_case.masked_req": (masked, n),
                            "gen_normal_case.arb_req": (arb, n),
                            "gen_normal_case.ppc_out": (p, n),
                            "gen_normal_case.winner": (winner, n),
                            "gen_normal_case.mask_next": ((p << 1) & allmask, n),
                            "gen_normal_case.mask": (mask, n),
                            "gnt_o": (gnt, n),
                            "idx_o": (idx, self.cfg["idw"]),
                            "valid_o": (int(valid), 1),
                            "data_o": (data_o, self.dw),
                        }
                        for net, (want, width) in named.items():
                            bits = self.netnames[net]["bits"]
                            if len(bits) != width:
                                fail(f"net {net!r} has width {len(bits)}, "
                                     f"expected {width}")
                            for i, bit in enumerate(bits):
                                got = self.concrete_bit(bit, env, frozenset())
                                if got != ((want >> i) & 1):
                                    fail(f"net {net!r}[{i}] differs from the emitted "
                                         f"closed form at mask={mask} req={req} "
                                         f"ready={ready}")
                                self.checks += 1
                        for i in range(n):
                            got = self.concrete_bit(d_bits[i], env, frozenset())
                            if got != ((next_mask >> i) & 1):
                                fail(f"mask D[{i}] differs from maskNext at "
                                     f"mask={mask} req={req} ready={ready}")
                            self.checks += 1
                        self.assignments += 1

    # -- emission -----------------------------------------------------------

    def text(self) -> str:
        cfg = self.cfg
        n, dw, idw = self.n, self.dw, self.cfg["idw"]
        census = ", ".join(f"{t} {cfg['census'][t]}" for t in sorted(cfg["census"]))
        # Bitwise prefix OR: bit i is set iff any arbReq[j] with j<=i is set.
        # This is cell-equivalent to ofBoolListLE and is reflectable by
        # bv_decide (a kernel-checked terminal), unlike ofBoolListLE.
        ppc_expr = " ||| ".join([f"a <<< {k}" for k in range(n)])
        idx_ifs = " else ".join(
            f"if w.getLsbD {i} then {i}" for i in range(n - 1, 0, -1)) + " else 0"
        trues = ", ".join(["true"] * dw)
        mask_bits = "false, " + ", ".join(f"p.getLsbD {i}" for i in range(n - 1))
        if self.edp == 1:
            # The shim's `data_i` is a single [DW-1:0] word and `data_i[idx]`
            # is one bit, so the faithful closed form zero-extends that bit;
            # `data i` supplies bit i of the shim word in its LSB.
            data_law = "    data := if req = 0 then 0 else data ⟨(index s req).toNat, by omega⟩ &&& 1 }"
            out_sig = "def out (s : GState) (req : BitVec 4) (data : Fin 4 → BitVec 8) (ready : Bool) : PpcOut :="
            data_doc = "  /-- `data_o`, zero-extended `data_i[idx]` (one shim bit) under a non-zero request. -/"
            ops = [
                f"-- Generated by cli/rtllink/emit_lean.py {cfg['flag']}.",
                "-- DO NOT EDIT: re-run the emitter instead.",
                "--",
                f"-- source: {rel(self.path)}",
                f"-- json sha256: {self.sha256}",
                f"-- yosys: {MRB_YOSYS}",
                f"-- pipeline: {cfg['pipeline']}",
                f"-- module: prim_arbiter_ppc  parameters: N = {n}, DW = {dw}, EnDataPort = {self.edp}",
                f"-- cells: {len(self.cells)} ({census})",
                f"-- accepted cells: {' '.join(MRB_ACCEPTED_CELLS)}",
                f"-- all {len(self.cells)} cells were evaluated under all {1 << n} masks x "
                f"{1 << n} requests x 2 ready values x {self.data_patterns} data patterns",
                f"-- ({self.checks} bit checks); the emitted closed forms agree with the",
                "-- cell cone and every pinned net name. No bv_decide, no native_decide,",
                "-- no custom axiom: the link file closes the regression laws.",
            ]
        else:
            data_law = f"    data := BitVec.ofBoolListLE [{trues}] }}"
            out_sig = f"def out (s : GState) (req : BitVec {n}) (ready : Bool) : PpcOut :="
            data_doc = "  /-- `data_o`, the constant all-ones word at `EnDataPort = 0`. -/"
            ops = [
                f"-- Generated by cli/rtllink/emit_lean.py {cfg['flag']}.",
                "-- DO NOT EDIT: re-run the emitter instead.",
                "--",
                f"-- source: {rel(self.path)}",
                f"-- json sha256: {self.sha256}",
                f"-- yosys: {MRB_YOSYS}",
                f"-- pipeline: {cfg['pipeline']}",
                f"-- module: prim_arbiter_ppc  parameters: N = {n}, DW = {dw}, EnDataPort = {self.edp}",
                f"-- cells: {len(self.cells)} ({census})",
                f"-- accepted cells: {' '.join(MRB_ACCEPTED_CELLS)}",
                f"-- all {len(self.cells)} cells were evaluated under all {1 << n} masks x "
                f"{1 << n} requests x 2 ready values ({self.checks} bit checks);",
                "-- the emitted closed forms agree with the cell cone and every pinned",
                "-- net name. No bv_decide, no native_decide, no custom axiom.",
            ]
        lines = ops + [
            "",
            "import Mathlib.Tactic.DeriveFintype",
            "import Mathlib.Data.Fintype.Sigma",
            "import Mathlib.Data.FinEnum",
            "import Lean.Elab.Tactic.Omega",
            "",
            "set_option autoImplicit false",
            "",
            f"namespace {cfg['namespace']}",
            "",
            "/-- Combinational observables of the adapted OpenTitan block. -/",
            "structure PpcOut where",
            f"  /-- `gnt_o`, LE: `gnt.getLsbD i` grants requester `i`. -/",
            f"  gnt : BitVec {n}",
            "  /-- `idx_o`, the leading-one index. -/",
            f"  idx : BitVec {idw}",
            "  /-- `valid_o`, `req_i != 0`. -/",
            "  valid : Bool",
            data_doc,
            f"  data : BitVec {dw}",
            "  deriving DecidableEq, Fintype, Repr",
            "",
            f"/-- The sole `$adff`: the {n}-bit rotating mask. -/",
            "structure GState where",
            f"  mask : BitVec {n}",
            "  deriving DecidableEq, Fintype, Repr",
            "",
            "/-- `masked_req = mask & req`; a zero mask lets the raw request through. -/",
            f"def arbReq (s : GState) (req : BitVec {n}) : BitVec {n} :=",
            "  let masked := s.mask &&& req",
            "  if masked = 0 then req else masked",
            "",
            f"/-- Prefix OR of `arbReq`: `ppc[i] = OR_{{j<=i}} arbReq[j]`. -/",
            f"def ppcOut (s : GState) (req : BitVec {n}) : BitVec {n} :=",
            "  let a := arbReq s req",
            f"  {ppc_expr}",
        ] + [
            "",
            "/-- `winner = ppc_out ^ {ppc_out[2:0], 0}`, one-hot-or-zero. -/",
            f"def winner (s : GState) (req : BitVec {n}) : BitVec {n} :=",
            f"  (ppcOut s req) ^^^ ((ppcOut s req) <<< 1)",
            "",
            f"/-- The leading-one index, priority {n-1} > ... > 0. -/",
            f"def index (s : GState) (req : BitVec {n}) : BitVec {idw} :=",
            "  let w := winner s req",
            f"  {idx_ifs}",
            "",
            "/-- Mask update before the asynchronous reset: on acceptance the",
            "-- prefix-OR word shifts left; under backpressure it is held whole. -/",
            f"def maskNext (s : GState) (req : BitVec {n}) (ready : Bool) : BitVec {n} :=",
            "  let p := ppcOut s req",
            "  let v := req != 0",
            "  if v && ready then p <<< 1",
            "  else if v && !ready then p else s.mask",
            "",
            "/-- Netlist-derived clock-edge transition (active-low async reset). -/",
            f"def step (s : GState) (rst_n : Bool) (req : BitVec {n}) (ready : Bool) : GState :=",
            "  { mask := if rst_n then maskNext s req ready else 0 }",
            "",
            "/-- Netlist-derived combinational output. -/",
            out_sig,
            "  { gnt := if ready then winner s req else 0",
            "    idx := index s req",
            "    valid := req != 0",
            data_law,
            "",
            "/-- The post-reset state: `ARST_VALUE = 0`. -/",
            "def init : GState := { mask := 0 }",
            "",
            f"end {cfg['namespace']}",
            "",
        ]
        return "\n".join(lines) + ""

    def report(self) -> dict:
        """The validated result, in the same shape as the other images."""
        return {
            "cells": len(self.cells),
            "sha256": self.sha256,
            "checks": self.checks,
            "n": self.n,
            "dw": self.dw,
            "edp": self.edp,
            "key": self.key,
            "assignments": self.assignments,
            "data_patterns": self.data_patterns,
        }


# -- larger-parameter image selection ---------------------------------------

WIDE_MODULE = "prim_arbiter_wide"


def _wide_int(value, what: str) -> int:
    """A pin parameter, either a binary literal string or a plain integer."""
    if isinstance(value, bool):
        fail(f"{what}: expected a binary literal, got {value!r}")
    if isinstance(value, int):
        return value
    if isinstance(value, str):
        return parse_bin(value, what)
    fail(f"{what}: expected a binary literal, got {value!r}")


_WIDE_CFG_PIN = {"N": "n", "EnDataPort": "edp", "DW": "dw"}


def _wide_matching_keys(values: dict[str, int]) -> list[str]:
    """Pinned images consistent with the supplied N / EnDataPort / DW subset."""
    return [
        key for key, cfg in MRB_IMAGES.items()
        if all(values[pin] == cfg[_WIDE_CFG_PIN[pin]]
               for pin in ("N", "EnDataPort", "DW") if pin in values)
    ]


def _wide_key_from_params(params: dict | None) -> str | None:
    """Identify a pinned image from explicit parameters, if they are decisive."""
    if not params:
        return None
    values = {
        pin: _wide_int(params[pin], f"parameter {pin}")
        for pin in ("N", "EnDataPort", "DW") if pin in params
    }
    if not values:
        return None
    matches = _wide_matching_keys(values)
    if len(matches) == 1:
        return matches[0]
    if not matches:
        fail(f"no pinned prim_arbiter_wide image matches parameters {values}")
    return None  # ambiguous: the caller must disambiguate from the image


def wide_key(json_path: Path, params: dict | None = None) -> str:
    """Choose the pinned image key: params, then JSON parameters, then filename."""
    given = {}
    if params:
        given = {
            pin: _wide_int(params[pin], f"parameter {pin}")
            for pin in ("N", "EnDataPort", "DW") if pin in params
        }
    matches = _wide_matching_keys(given)
    if len(matches) == 1 and len(given) == 3:
        return matches[0]
    defaults: dict[str, int] = {}
    try:
        blob = image_cache.load(json_path)
        module = blob.json()["modules"]["prim_arbiter_ppc"]
        if not isinstance(module, dict):
            raise TypeError("module is not an object")
        defaults = {
            pin: _wide_int(value, f"parameter {pin}")
            for pin, value in module.get("parameter_default_values", {}).items()
            if pin in ("N", "EnDataPort", "DW")
        }
    except (*_INPUT_SHAPE_ERRORS, OSError):
        pass  # the constructor will refuse an unreadable / wrong image anyway
    for pin, want in given.items():
        if pin in defaults and defaults[pin] != want:
            fail(f"parameter {pin} = {want} conflicts with the JSON default "
                 f"{defaults[pin]} in {rel(json_path)}")
    merged = dict(defaults)
    merged.update(given)
    matches = _wide_matching_keys(merged)
    if len(matches) == 1:
        return matches[0]
    if not matches:
        fail(f"{rel(json_path)}: no pinned prim_arbiter_wide image matches "
             f"parameters {merged}")
    by_name = [key for key in MRB_IMAGES if key in Path(json_path).stem]
    if len(by_name) == 1:
        return by_name[0]
    fail(f"{rel(json_path)}: cannot identify the pinned prim_arbiter_wide image "
         f"(parameters {merged}); expected one of {list(MRB_IMAGES)}")


# Async-FIFO mode (issue #58, task `cdc-fifo-async`)
# ---------------------------------------------------------------------------
# Additive only: every emitter path above (including all `--prim-*` paths) is
# byte-frozen.  This mode consumes the checked-in 59-cell JSON of the
# two-item-shim adapted OpenTitan `prim_fifo_async` at Depth=4, Width=8
# (Yosys 0.71, `shim/` + `upstream/` layout).  SHA, census, ports, parameters,
# cell types, register resets and pinned net names are all refused on change.
# Every cell is evaluated bit-accurately and the emitted closed forms are
# accepted only when they agree with the cell cone.  No blackbox, no x/z, no
# hand-edited Lean.
# ---------------------------------------------------------------------------

ASYNC_JSON = (ROOT / "examples" / "prim_fifo_async" / "data" /
              "prim_fifo_async_d4_w8.json")
ASYNC_MODULE = "prim_fifo_async"
ASYNC_OUT = ROOT / "lean" / "RTLLink" / "Spec" / "Gen" / "PrimFifoAsyncD4W8.lean"
ASYNC_EXPECTED_JSON_SHA256 = (
    "290a762bae2606e2605c7f2bc39c7c5d3b1a7bb4ee048215b320dd9710025d08"
)
ASYNC_YOSYS = "0.71+164 (git sha1 9e75a4385)"
ASYNC_PIPELINE = (
    "read_verilog -sv -I upstream -I shim shim/prim_util_pkg.sv "
    "shim/prim_flop_2sync.sv upstream/prim_fifo_async.sv; "
    "chparam -set Depth 4 -set Width 8 -set OutputZeroIfEmpty 0 "
    "-set OutputZeroIfInvalid 0 prim_fifo_async; "
    "hierarchy -top prim_fifo_async; proc; opt_clean; flatten; "
    "delete t:$scopeinfo; opt_clean; write_json <out>"
)
ASYNC_ACCEPTED_CELLS = (
    "$add", "$adff", "$and", "$eq", "$memrd", "$memwr_v2", "$mux",
    "$not", "$sub", "$xor",
)
ASYNC_CENSUS = {
    "$add": 4, "$adff": 9, "$and": 2, "$eq": 5, "$memrd": 1,
    "$memwr_v2": 1, "$mux": 17, "$not": 4, "$sub": 12, "$xor": 4,
}
ASYNC_PORTS = {
    "clk_wr_i": ("input", 1), "rst_wr_ni": ("input", 1),
    "wvalid_i": ("input", 1), "wready_o": ("output", 1),
    "wdata_i": ("input", 8), "wdepth_o": ("output", 3),
    "clk_rd_i": ("input", 1), "rst_rd_ni": ("input", 1),
    "rvalid_o": ("output", 1), "rready_i": ("input", 1),
    "rdata_o": ("output", 8), "rdepth_o": ("output", 3),
}
# $adff cell -> emitted field.  `rsync2`/`wsync2` are the FIRST stages (intq),
# `rsync1`/`wsync1` the second stages (the cross-domain q_o nets).
ASYNC_REG_FIELDS = {
    "$flatten\\sync_rptr.$procdff$282": "rsync1",
    "$flatten\\sync_rptr.$procdff$287": "rsync2",
    "$flatten\\sync_wptr.$procdff$282": "wsync1",
    "$flatten\\sync_wptr.$procdff$287": "wsync2",
    "$procdff$257": "rptrSync",
    "$procdff$262": "rgray",
    "$procdff$267": "rptr",
    "$procdff$272": "wgray",
    "$procdff$277": "wptr",
}
ASYNC_QNETS = {
    "wptr": "fifo_wptr_q", "wgray": "fifo_wptr_gray_q",
    "rptr": "fifo_rptr_q", "rgray": "fifo_rptr_gray_q",
    "wsync1": "fifo_wptr_gray_sync", "wsync2": "sync_wptr.intq",
    "rsync1": "fifo_rptr_gray_sync", "rsync2": "sync_rptr.intq",
    "rptrSync": "fifo_rptr_sync_q",
}
ASYNC_RESULT_NETS = (
    "g_full_gray_conversion.dec2gray$func$upstream/prim_fifo_async.sv:271$111.$result",
    "g_full_gray_conversion.dec2gray$func$upstream/prim_fifo_async.sv:272$112.$result",
)


def async_dec2gray(d: int) -> int:
    """Closed form of the pinned netlist `dec2gray` at PTR_WIDTH=3, Depth=4."""
    sub = (4 - (d & 3) - 1) & 7
    din = sub if d & 4 else d
    din &= 3
    return (din ^ (din >> 1)) | (d & 4)


def async_gray2dec(g: int) -> int:
    """Closed form of the pinned netlist `gray2dec` at PTR_WIDTH=3, Depth=4."""
    b1 = (g >> 1) & 1
    tmp = (b1 << 1) | (b1 ^ (g & 1))
    return (((3 - tmp) & 3) | 4) if (g & 4) else tmp


class AsyncD4W8Image:
    """Bit-accurate reader and verifier for the pinned async-FIFO image."""

    def __init__(self, path: Path) -> None:
        self.path = Path(path)
        try:
            blob = image_cache.load(self.path)
        except OSError as exc:
            fail(f"{path}: cannot read the pinned async JSON: {exc}")
        self.sha256 = blob.sha256
        if self.sha256 != ASYNC_EXPECTED_JSON_SHA256:
            fail(f"{rel(path)}: sha256 {self.sha256} != {ASYNC_EXPECTED_JSON_SHA256}")
        try:
            payload = blob.json()
            modules = payload["modules"]
        except _INPUT_SHAPE_ERRORS as exc:
            _bad_image(f"{rel(path)}: not a Yosys JSON with modules", exc)
        if not isinstance(modules, dict):
            _bad_image(f"{rel(path)}: not a Yosys JSON with modules",
                       TypeError("modules is not an object"))
        if "prim_fifo_async" not in modules:
            fail(f"{rel(path)}: module 'prim_fifo_async' not found")
        self.module = modules["prim_fifo_async"]
        if not isinstance(self.module, dict):
            _bad_image(f"{rel(path)}: not a Yosys JSON with modules",
                       TypeError("module is not an object"))
        _image_tables(self.module, str(path))
        defaults = self.module.get("parameter_default_values", {})
        want_params = {"Depth": 4, "Width": 8, "OutputZeroIfEmpty": 0,
                       "OutputZeroIfInvalid": 0}
        if set(defaults) != set(want_params):
            fail(f"parameter set {sorted(defaults)} != {sorted(want_params)}")
        for key, want in want_params.items():
            got = parse_bin(defaults[key], f"parameter {key!r}")
            if got != want:
                fail(f"parameter {key} = {got}, expected {want}")
        self.cells = self.module.get("cells", {})
        self.ports = self.module.get("ports", {})
        self.netnames = self.module.get("netnames", {})
        self._check_structure()
        self._scan_producers()
        self.checks = 0
        self._verify()

    # -- pin checks ---------------------------------------------------------

    def _check_structure(self) -> None:
        census: dict[str, int] = {}
        for name, cell in self.cells.items():
            ctype = cell.get("type")
            if ctype not in ASYNC_ACCEPTED_CELLS:
                fail(f"unsupported cell type {ctype!r} at {name!r}")
            census[ctype] = census.get(ctype, 0) + 1
        if census != ASYNC_CENSUS:
            fail(f"cell census {json.dumps(dict(sorted(census.items())))} != "
                 f"{json.dumps(dict(sorted(ASYNC_CENSUS.items())))}")
        if set(self.ports) != set(ASYNC_PORTS):
            fail(f"ports {sorted(self.ports)} != {sorted(ASYNC_PORTS)}")
        for port, (direction, width) in ASYNC_PORTS.items():
            entry = self.ports[port]
            if entry.get("direction") != direction:
                fail(f"port {port!r}: direction {entry.get('direction')!r} != {direction!r}")
            if len(entry.get("bits", [])) != width:
                fail(f"port {port!r}: width {len(entry.get('bits', []))} != {width}")
        for net in list(ASYNC_QNETS.values()) + list(ASYNC_RESULT_NETS):
            if net not in self.netnames:
                fail(f"missing pinned net name {net!r}")
            if len(self.netnames[net]["bits"]) != 3:
                fail(f"pinned net {net!r} is not 3 bits wide")
        regs = [n for n, c in self.cells.items() if c["type"] == "$adff"]
        if set(regs) != set(ASYNC_REG_FIELDS):
            fail(f"$adff cell set {sorted(regs)} != {sorted(ASYNC_REG_FIELDS)}")
        self.reg_bits: dict[str, list] = {}
        for cell_name, field in ASYNC_REG_FIELDS.items():
            cell = self.cells[cell_name]
            p = cell.get("parameters", {})
            if parse_bin(p["WIDTH"], f"{cell_name}.WIDTH") != 3:
                fail(f"{cell_name}: $adff is not 3 bits wide")
            if parse_bin(p["ARST_POLARITY"], f"{cell_name}.ARST_POLARITY") != 0:
                fail(f"{cell_name}: reset is not active-low")
            if parse_bin(p["ARST_VALUE"], f"{cell_name}.ARST_VALUE") != 0:
                fail(f"{cell_name}: ARST_VALUE is not 000")
            if parse_bin(p["CLK_POLARITY"], f"{cell_name}.CLK_POLARITY") != 1:
                fail(f"{cell_name}: not rising-edge")
            q = cell["connections"]["Q"]
            if q != self.netnames[ASYNC_QNETS[field]]["bits"]:
                fail(f"{cell_name}: Q is not the pinned net {ASYNC_QNETS[field]!r}")
            want_clk = "clk_wr_i" if field in (
                "rsync1", "rsync2", "rptrSync", "wgray", "wptr") else "clk_rd_i"
            want_rst = "rst_wr_ni" if want_clk == "clk_wr_i" else "rst_rd_ni"
            if cell["connections"]["CLK"] != self.ports[want_clk]["bits"]:
                fail(f"{cell_name}: CLK is not {want_clk}")
            if cell["connections"]["ARST"] != self.ports[want_rst]["bits"]:
                fail(f"{cell_name}: ARST is not {want_rst}")
            self.reg_bits[field] = q
        memrd = [n for n, c in self.cells.items() if c["type"] == "$memrd"]
        memwr = [n for n, c in self.cells.items() if c["type"] == "$memwr_v2"]
        if len(memrd) != 1 or len(memwr) != 1:
            fail("expected exactly one $memrd and one $memwr_v2")
        rd, wr = self.cells[memrd[0]], self.cells[memwr[0]]
        for cell in (rd, wr):
            p = cell["parameters"]
            if parse_bin(p["ABITS"], "memory ABITS") != 2:
                fail("storage is not a 4-word array")
            if parse_bin(p["WIDTH"], "memory WIDTH") != 8:
                fail("storage words are not 8 bits")
            if p["MEMID"] != "\\storage":
                fail("memory is not the pinned \\storage")
        if rd["connections"]["ADDR"] != self.netnames["fifo_rptr_q"]["bits"][:2]:
            fail("$memrd ADDR is not fifo_rptr_q[1:0]")
        if rd["connections"]["DATA"] != self.ports["rdata_o"]["bits"]:
            fail("$memrd DATA is not rdata_o")
        if wr["connections"]["CLK"] != self.ports["clk_wr_i"]["bits"]:
            fail("$memwr_v2 is not on clk_wr_i")
        for port in ("EN", "CLK"):
            if any(b != "x" for b in rd["connections"][port]):
                fail(f"$memrd {port} is not pinned to x")
        self.memrd_name, self.memwr_name = memrd[0], memwr[0]

    def _scan_producers(self) -> None:
        producers: dict[object, tuple] = {}

        def add(bit, producer: tuple, what: str) -> None:
            if isinstance(bit, str):
                fail(f"{what}: constant {bit!r} where a net bit was expected")
            if bit in producers:
                fail(f"net bit {bit} is multi-driven: {producers[bit]} and {producer}")
            producers[bit] = producer

        for port, entry in self.ports.items():
            if entry["direction"] != "input":
                continue
            for idx, bit in enumerate(entry["bits"]):
                add(bit, ("input", port, idx), f"port {port!r}")
        for name, cell in self.cells.items():
            ctype = cell["type"]
            if ctype == "$adff":
                for idx, bit in enumerate(cell["connections"]["Q"]):
                    add(bit, ("reg", ASYNC_REG_FIELDS[name], idx), f"$adff {name!r} Q")
            elif ctype == "$memwr_v2":
                continue
            elif ctype == "$memrd":
                for idx, bit in enumerate(cell["connections"]["DATA"]):
                    add(bit, ("memrd", idx), f"$memrd {name!r} DATA")
            else:
                for idx, bit in enumerate(cell["connections"]["Y"]):
                    add(bit, ("cell", name, idx), f"cell {name!r} Y")
        self.producers = producers

    # -- concrete bit-level evaluation --------------------------------------

    def bit(self, bit, env: dict, stack: frozenset) -> int:
        if isinstance(bit, str):
            if bit not in ("0", "1"):
                fail(f"x/z connection constant {bit!r}")
            return int(bit)
        prod = self.producers.get(bit)
        if prod is None:
            fail(f"net bit {bit} is undriven")
        kind = prod[0]
        if kind == "input":
            return env["in"][prod[1]][prod[2]]
        if kind == "reg":
            return env["reg"][prod[1]][prod[2]]
        if kind == "memrd":
            addr_bits = [self.bit(b, env, stack) for b in
                         self.cells[self.memrd_name]["connections"]["ADDR"]]
            addr = sum(v << i for i, v in enumerate(addr_bits))
            return (env["mem"][addr] >> prod[1]) & 1
        name = prod[1]
        if name in stack:
            fail(f"combinational cycle through cell {name!r}")
        key = (name, prod[2])
        if key not in env["memo"]:
            env["memo"][key] = self.cell(name, env, frozenset(stack | {name}))
        return env["memo"][key][prod[2]]

    def cell(self, name: str, env: dict, stack: frozenset) -> list[int]:
        cell = self.cells[name]
        ctype = cell["type"]
        c = cell["connections"]
        p = cell.get("parameters", {})

        def bits(port: str) -> list[int]:
            return [self.bit(b, env, stack) for b in c.get(port, [])]

        a, b, s = bits("A"), bits("B"), bits("S")
        if ctype in ("$and", "$or", "$xor"):
            if len(a) != len(b):
                fail(f"{name}: operand width mismatch")
            op = {"$and": lambda x, y: x & y, "$or": lambda x, y: x | y,
                  "$xor": lambda x, y: x ^ y}[ctype]
            out = [op(x, y) for x, y in zip(a, b)]
        elif ctype == "$eq":
            if len(a) != len(b):
                fail(f"{name}: $eq operand width mismatch")
            av = sum(v << i for i, v in enumerate(a))
            bv = sum(v << i for i, v in enumerate(b))
            out = [int(av == bv)]
        elif ctype == "$mux":
            if len(s) != 1 or len(a) != len(b):
                fail(f"{name}: $mux select/word width mismatch")
            out = [y if s[0] else x for x, y in zip(a, b)]
        elif ctype == "$not":
            out = [1 - x for x in a]
        elif ctype in ("$add", "$sub"):
            av = sum(v << i for i, v in enumerate(a))
            bv = sum(v << i for i, v in enumerate(b))
            val = (av + bv) if ctype == "$add" else (av - bv)
            out = [(val >> i) & 1 for i in range(len(c["Y"]))]
            for port, key in (("A", "A_WIDTH"), ("B", "B_WIDTH"), ("Y", "Y_WIDTH")):
                if key in p and len(c[port]) != parse_bin(p[key], f"{name}.{key}"):
                    fail(f"{name}: {port} width differs from its parameter")
        else:
            fail(f"unsupported cell type {ctype!r} at {name!r}")
        if len(out) != len(c["Y"]):
            fail(f"{name}: evaluated Y width {len(out)} != {len(c['Y'])}")
        return out

    # -- closed-form verification -------------------------------------------

    def _env(self, fields: dict[str, int], inputs: dict[str, list[int]],
             mem: list[int]) -> dict:
        reg = {k: [(v >> i) & 1 for i in range(3)] for k, v in fields.items()}
        return {"in": inputs, "reg": reg, "mem": mem, "memo": {}}

    def _bitval(self, bit, env: dict) -> int:
        return self.bit(bit, env, frozenset())

    def _check_bits(self, bits: list, want: int, env: dict, what: str) -> None:
        got = sum(self._bitval(b, env) << i for i, b in enumerate(bits))
        if got != want:
            fail(f"{what}: netlist gives {got}, emitted closed form gives {want}")
        self.checks += 1

    def _one_assignment(self, wptr: int, rptr: int, rsync1: int, wsync1: int,
                        rsync2: int, wsync2: int, inc_w: bool, inc_r: bool,
                        mem: list[int]) -> None:
        fields = {
            "wptr": wptr, "wgray": async_dec2gray(wptr),
            "rptr": rptr, "rgray": async_dec2gray(rptr),
            "rsync1": rsync1, "rsync2": rsync2,
            "wsync1": wsync1, "wsync2": wsync2,
            "rptrSync": async_gray2dec(rsync1),
        }
        inputs = {"wvalid_i": [int(inc_w)], "rready_i": [int(inc_r)],
                  "wdata_i": [1, 0, 1, 1, 0, 0, 1, 0]}
        env = self._env(fields, inputs, mem)
        d = async_gray2dec(rsync1)
        wready = int(not (wptr == (d ^ 4)))
        empty = int(async_gray2dec(wsync1) == rptr)
        wp = ((wptr + 1) & 7) if (inc_w and wready) else wptr
        rp = ((rptr + 1) & 7) if (inc_r and not empty) else rptr
        want_d = {
            "wptr": wp, "wgray": async_dec2gray(wp),
            "rptr": rp, "rgray": async_dec2gray(rp),
            "rptrSync": d,
            "rsync1": rsync2, "rsync2": async_dec2gray(rptr),
            "wsync1": wsync2, "wsync2": async_dec2gray(wptr),
        }
        for name, field in ASYNC_REG_FIELDS.items():
            self._check_bits(self.cells[name]["connections"]["D"],
                             want_d[field], env, f"D[{field}]")
        full_w = int(wptr == (d ^ 4))
        dw = async_gray2dec(rsync1)
        dr = async_gray2dec(wsync1)
        full_r = int(dr == (rptr ^ 4))
        wd = (4 if full_w else
              ((wptr & 3) - (dw & 3)) & 7
              if (wptr >> 2) == (dw >> 2)
              else (4 - (dw & 3) + (wptr & 3)) & 7)
        rd = (4 if full_r else
              ((dr & 3) - (rptr & 3)) & 7
              if (dr >> 2) == (rptr >> 2)
              else (4 - (rptr & 3) + (dr & 3)) & 7)
        want_out = {
            "wready_o": (wready, 1), "rvalid_o": (1 - empty, 1),
            "wdepth_o": (wd, 3), "rdepth_o": (rd, 3),
            "rdata_o": (mem[rptr & 3], 8),
        }
        for port, (want, width) in want_out.items():
            bits = self.ports[port]["bits"]
            got = sum(self._bitval(b, env) << i for i, b in enumerate(bits))
            if got != want:
                fail(f"port {port!r} gives {got}, emitted closed form gives "
                     f"{want} at wptr={wptr} rptr={rptr}")
            self.checks += 1

    def _verify(self) -> None:
        mem = [((k * 37 + 11) & 0xFF) for k in range(4)]
        # 1. The two dec2gray result cones are the emitted closed form.
        for d in range(8):
            fields = {k: 0 for k in ASYNC_QNETS}
            fields["wptr"], fields["wgray"] = d, async_dec2gray(d)
            fields["rptr"], fields["rgray"] = d, async_dec2gray(d)
            env = self._env(fields, {"wvalid_i": [0], "rready_i": [0],
                                     "wdata_i": [0] * 8}, mem)
            for idx, net in enumerate(ASYNC_RESULT_NETS):
                # `$result` is dec2gray(ptr + 1) (the increment cone), not dec2gray(ptr).
                self._check_bits(self.netnames[net]["bits"],
                                 async_dec2gray((d + 1) & 7), env,
                                 f"dec2gray[{idx}] at d={d}")
        # 2. Every register D cone and every output port, all pointer pairs.
        for wptr in range(8):
            for rptr in range(8):
                g_w, g_r = async_dec2gray(wptr), async_dec2gray(rptr)
                for inc_w, inc_r in ((0, 0), (0, 1), (1, 0), (1, 1)):
                    self._one_assignment(wptr, rptr, g_r, g_w, g_r, g_w,
                                         bool(inc_w), bool(inc_r), mem)
        # 3. Cover arbitrary Gray sync codes too (they can be metastable).
        for rsync1 in range(8):
            for wsync1 in range(8):
                for inc_w, inc_r in ((0, 0), (1, 1)):
                    self._one_assignment(3, 2, rsync1, wsync1, 0, 0,
                                         bool(inc_w), bool(inc_r), mem)

    # -- emission -----------------------------------------------------------

    def text(self) -> str:
        census = ", ".join(f"{t} {ASYNC_CENSUS[t]}" for t in sorted(ASYNC_CENSUS))
        return "\n".join([
            "-- Generated by cli/rtllink/emit_lean.py --prim-fifo-async-d4-w8.",
            "-- DO NOT EDIT: re-run the emitter instead.",
            "--",
            f"-- source: {rel(self.path)}",
            f"-- json sha256: {self.sha256}",
            f"-- yosys: {ASYNC_YOSYS}",
            f"-- pipeline: {ASYNC_PIPELINE}",
            "-- module: prim_fifo_async  parameters: Depth = 4, Width = 8, "
            "OutputZeroIfEmpty = 0, OutputZeroIfInvalid = 0",
            f"-- cells: {len(self.cells)} ({census})",
            f"-- accepted cells: {' '.join(ASYNC_ACCEPTED_CELLS)}",
            f"-- all {self.checks} bit checks agree with the emitted closed forms;",
            "-- the conversion nets, all nine $adff D cones and all six output",
            "-- ports were evaluated bit-accurately for all pointer pairs and",
            "-- a covering set of Gray sync codes on both clocks.",
            "-- no bv_decide, no native_decide, no custom axiom: the protocol link",
            "-- is in Spec.CdcFifoAsync.",
            "",
            "import Mathlib.Tactic.DeriveFintype",
            "import Mathlib.Data.Fintype.Sigma",
            "import Mathlib.Data.Fintype.Pi",
            "import Mathlib.Data.FinEnum",
            "import Mathlib.Data.Fin.VecNotation",
            "import Lean.Elab.Tactic.Omega",
            "",
            "set_option autoImplicit false",
            "",
            "namespace RTLLink.Spec.Gen.PrimFifoAsyncD4W8",
            "",
            "/-- Netlist-derived two-clock state.  `wptr`/`wgray` and `rptr`/`rgray`",
            "-- are the binary and Gray pointer registers of the two domains;",
            "-- `rsync2`/`rsync1` are sync_rptr stage 1/2 (write clock) and",
            "-- `wsync2`/`wsync1` are sync_wptr stage 1/2 (read clock); `rptrSync`",
            "-- is the registered synced read pointer used by the full test.",
            "-- All nine $adff reset to 000. -/",
            "structure GState where",
            "  wptr : BitVec 3",
            "  wgray : BitVec 3",
            "  rptr : BitVec 3",
            "  rgray : BitVec 3",
            "  rsync1 : BitVec 3",
            "  rsync2 : BitVec 3",
            "  wsync1 : BitVec 3",
            "  wsync2 : BitVec 3",
            "  rptrSync : BitVec 3",
            "  mem : Fin 4 → BitVec 8",
            "  deriving DecidableEq, Fintype, Repr",
            "",
            "/-- The netlist's `dec2gray` closed form at Depth=4, PTR_WIDTH=3:",
            "-- `4 - {0, d[1:0]} - 1` for the upper half, reflected Gray, MSB = d[2]. -/",
            "def dec2gray (d : BitVec 3) : BitVec 3 :=",
            "  let s : BitVec 3 := 3 - (d &&& 7)",
            "  let v : BitVec 3 := if d.getLsbD 2 then s else d",
            "  ((v &&& 3) ^^^ ((v &&& 3) >>> 1)) ||| (d &&& 4)",
            "",
            "/-- The netlist's `gray2dec` closed form at PTR_WIDTH=3. -/",
            "def gray2dec (g : BitVec 3) : BitVec 3 :=",
            "  let b1 := g.getLsbD 1",
            "  let b0 := g.getLsbD 0",
            "  let t : BitVec 3 := (if b1 then 2 else 0) ||| (if b1 != b0 then 1 else 0)",
            "  if g.getLsbD 2 then (3 - t) ||| 4 else t",
            "",
            "/-- Netlist `full_wclk`: `wptr == (gray2dec rsync1) ^ 4`. -/",
            "def fullW (s : GState) : Bool := s.wptr == (gray2dec s.rsync1 ^^^ 4)",
            "",
            "/-- Netlist `full_rclk` / `empty_rclk` in the read clock domain. -/",
            "def fullR (s : GState) : Bool := gray2dec s.wsync1 == (s.rptr ^^^ 4)",
            "def emptyR (s : GState) : Bool := gray2dec s.wsync1 == s.rptr",
            "",
            "/-- Netlist-derived writer clock edge (after reset; `init` is reset). -/",
            "def step_w (s : GState) (wvalid : Bool) (wdata : BitVec 8) : GState :=",
            "  let inc := wvalid && !fullW s",
            "  let wptr := if inc then s.wptr + 1 else s.wptr",
            "  let wgray := if inc then dec2gray wptr else s.wgray",
            "  { s with",
            "    wptr := wptr,",
            "    wgray := wgray,",
            "    rsync1 := s.rsync2,",
            "    rsync2 := s.rgray,",
            "    rptrSync := gray2dec s.rsync2,",
            "    mem := if inc then Function.update s.mem ⟨s.wptr.toNat % 4, Nat.mod_lt _ (by omega)⟩ wdata",
            "      else s.mem }",
            "",
            "/-- Netlist-derived reader clock edge. -/",
            "def step_r (s : GState) (rready : Bool) : GState :=",
            "  let inc := rready && !emptyR s",
            "  let rptr := if inc then s.rptr + 1 else s.rptr",
            "  let rgray := if inc then dec2gray rptr else s.rgray",
            "  { s with",
            "    rptr := rptr,",
            "    rgray := rgray,",
            "    wsync1 := s.wsync2,",
            "    wsync2 := s.wgray }",
            "",
            "/-- Writer-domain outputs: (`wready_o`, `wdepth_o`). -/",
            "def out_w (s : GState) : Bool × BitVec 3 :=",
            "  let d := gray2dec s.rsync1",
            "  let dep := if fullW s then 4",
            "    else if s.wptr.getLsbD 2 = d.getLsbD 2 then (s.wptr &&& 3) - (d &&& 3)",
            "    else 4 - (d &&& 3) + (s.wptr &&& 3)",
            "  (!fullW s, dep)",
            "",
            "/-- Reader-domain outputs: (`rvalid_o`, `rdata_o`, `rdepth_o`). -/",
            "def out_r (s : GState) : Bool × BitVec 8 × BitVec 3 :=",
            "  let d := gray2dec s.wsync1",
            "  let dep := if fullR s then 4",
            "    else if d.getLsbD 2 = s.rptr.getLsbD 2 then (d &&& 3) - (s.rptr &&& 3)",
            "    else 4 - (s.rptr &&& 3) + (d &&& 3)",
            "  (!emptyR s, s.mem ⟨s.rptr.toNat % 4, Nat.mod_lt _ (by omega)⟩, dep)",
            "",
            "/-- The post-reset state: all nine `$adff` ARST_VALUE = 000. -/",
            "def init : GState :=",
            "  { wptr := 0, wgray := 0, rptr := 0, rgray := 0,",
            "    rsync1 := 0, rsync2 := 0, wsync1 := 0, wsync2 := 0,",
            "    rptrSync := 0, mem := fun _ => 0 }",
            "",
            "end RTLLink.Spec.Gen.PrimFifoAsyncD4W8",
            "",
        ]) + ""

    def report(self) -> dict:
        return {
            "cells": len(self.cells),
            "sha256": self.sha256,
            "checks": self.checks,
            "depth": 4,
            "width": 8,
        }


# ---------------------------------------------------------------------------
# Writing / reporting (shared by all three frozen images)
# ---------------------------------------------------------------------------

def _emit_image(im, out_path: Path, *, check: bool, module: str,
                extra: dict | None = None) -> dict:
    """Validate-by-construction image -> Lean text, then write or byte-compare."""
    text = im.text()
    rep = im.report()
    out = Path(out_path)
    if check:
        try:
            existing = out.read_text(encoding="utf-8")
        except FileNotFoundError:
            fail(f"{out}: --check: output file is missing")
        except (OSError, UnicodeDecodeError) as exc:
            fail(f"{out}: cannot read output for --check: {exc}")
        if existing != text:
            fail(f"{out}: --check: generated Lean differs from the checked-in file")
        message = f"check ok: {out} is byte-identical"
    else:
        out.parent.mkdir(parents=True, exist_ok=True)
        out.write_text(text, encoding="utf-8")
        message = f"wrote {out}"
    result = {
        "ok": True,
        "sha256": rep["sha256"],
        "cells": rep["cells"],
        "checks": rep["checks"],
        "module": module,
    }
    if extra:
        result.update(extra)
    result.update({"out": str(out), "check": check, "message": message})
    return result


def emit(json_path: Path, out_path: Path, *, check: bool = False) -> dict:
    """Validate the pinned prim_fifo_sync image and write (or byte-compare)."""
    im = PrimFifoD2Image(json_path)
    rep = im.report()
    return _emit_image(im, out_path, check=check, module=PRIM_MODULE,
                       extra={"depth": rep["depth"], "width": rep["width"]})


def emit_arbiter(json_path: Path, out_path: Path, *, check: bool = False) -> dict:
    """Validate the pinned N=4 / EnDataPort=0 prim_arbiter_ppc image and emit."""
    im = PpcN4Image(json_path)
    return _emit_image(im, out_path, check=check, module=PPC_MODULE)


def emit_async(json_path: Path, out_path: Path, *, check: bool = False) -> dict:
    """Validate the pinned Depth=4 / Width=8 prim_fifo_async image and emit."""
    im = AsyncD4W8Image(json_path)
    return _emit_image(im, out_path, check=check, module=ASYNC_MODULE)


def emit_ppc_wide(json_path: Path, out_path: Path, *, check: bool = False,
                  params: dict | None = None) -> dict:
    """Validate a pinned N/DW prim_arbiter_wide image and write (or byte-compare).

    The key comes from ``params`` when they identify one of the two pinned
    images, otherwise from the JSON parameters, otherwise from the filename.
    A wrong image, SHA, census or closed-form bit refuses before any file is
    written.
    """
    key = wide_key(json_path, params)
    im = PpcLargeImage(key, json_path)
    rep = im.report()
    return _emit_image(
        im, out_path, check=check, module=WIDE_MODULE,
        extra={"n": rep["n"], "dw": rep["dw"], "edp": rep["edp"], "key": key},
    )


def emit_skid(json_path: Path, out_path: Path, *, check: bool = False) -> dict:
    """M2: the skid X check uses the checked-in `RTLLink.XVal` model.

    There is no netlist-to-Lean emitter for the skid buffer in M2, so `gen`
    validates the pinned JSON image and reports SKIP rather than pretending to
    regenerate a model.  M3 adds a word-level emitter for this path.
    """
    image = Path(json_path)
    if not image.is_file():
        fail(f"{image}: pinned skid image not found")
    try:
        blob = image_cache.load(image)
    except OSError as exc:
        _bad_image(f"{image}: cannot read image", exc)
    sha = blob.sha256
    pin = "71ebba827987aab0ef981bc3529be53a1c1946fcf00474cd402b996d6f26265d"
    if sha != pin:
        fail(f"{image}: sha256 {sha} does not match the pin {pin}")
    try:
        modules = blob.json()["modules"]
        if not isinstance(modules, dict):
            raise TypeError("modules is not an object")
        cells = next(iter(modules.values()))["cells"]
    except (*_INPUT_SHAPE_ERRORS, StopIteration) as exc:
        _bad_image(f"{image}: not a Yosys JSON with modules", exc)
    return {
        "ok": True,
        "status": "SKIP",
        "message": "skid_buffer_x uses the checked-in RTLLink.XVal model; no netlist emitter in M2",
        "sha256": sha,
        "cells": len(cells),
        "checks": 0,
        "out": str(out_path),
        "check": check,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        prog="python3 -m rtllink.emit_lean",
        description="Emit a checked RTLLink.Spec.Gen Lean module from a pinned image.",
    )
    parser.add_argument(
        "--module", choices=(PRIM_MODULE, PPC_MODULE, ASYNC_MODULE, WIDE_MODULE),
        default=PRIM_MODULE, help="frozen image to emit (default: prim_fifo_sync)",
    )
    parser.add_argument(
        "--prim-arbiter-ppc-n4", action="store_true",
        help="alias for --module prim_arbiter_ppc (N=4, EnDataPort=0, 18 cells)",
    )
    parser.add_argument(
        "--prim-fifo-async-d4-w8", action="store_true",
        help="alias for --module prim_fifo_async (Depth=4, Width=8, 59 cells)",
    )
    parser.add_argument(
        "--ppc-wide", action="store_true",
        help="alias for --module prim_arbiter_wide (N=4/EDP=1/DW=8 or N=8/EDP=0/DW=32)",
    )
    parser.add_argument("--n", type=int, default=None, help="N for --ppc-wide")
    parser.add_argument("--edp", type=int, default=None, help="EnDataPort for --ppc-wide")
    parser.add_argument("--dw", type=int, default=None, help="DW for --ppc-wide")
    parser.add_argument("--json", type=Path, default=None,
                        help="pinned Yosys JSON image (default: the example image)")
    parser.add_argument("--out", required=True, type=Path, help="Lean output path")
    parser.add_argument("--check", action="store_true", help="compare without writing")
    args = parser.parse_args(argv)
    if sum((args.prim_arbiter_ppc_n4, args.prim_fifo_async_d4_w8, args.ppc_wide)) > 1:
        print("refusal: choose exactly one image flag", file=sys.stderr)
        return 2
    if args.prim_arbiter_ppc_n4:
        module = PPC_MODULE
    elif args.prim_fifo_async_d4_w8:
        module = ASYNC_MODULE
    elif args.ppc_wide:
        module = WIDE_MODULE
    else:
        module = args.module
    wide_params = None
    if module == WIDE_MODULE:
        wide_params = {
            pin: value for pin, value in
            (("N", args.n), ("EnDataPort", args.edp), ("DW", args.dw))
            if value is not None
        } or None
    default_json = {
        PRIM_MODULE: ROOT / "examples" / "prim_fifo_sync" / "data" /
                     "prim_fifo_d2_w8.json",
        PPC_MODULE: PPC_JSON,
        ASYNC_MODULE: ASYNC_JSON,
        WIDE_MODULE: MRB_IMAGES["n4_edp1_dw8"]["json"],
    }[module]
    try:
        if module == WIDE_MODULE and args.json is None and wide_params:
            key = _wide_key_from_params(wide_params)
            if key is None:
                print("refusal: --n/--edp/--dw do not identify a pinned image; "
                      "pass --json", file=sys.stderr)
                return 2
            default_json = MRB_IMAGES[key]["json"]
    except Refusal as exc:
        print(f"refusal: {exc}", file=sys.stderr)
        return 2
    json_path = args.json or default_json
    try:
        if module == PRIM_MODULE:
            result = emit(json_path, args.out, check=args.check)
        elif module == PPC_MODULE:
            result = emit_arbiter(json_path, args.out, check=args.check)
        elif module == WIDE_MODULE:
            result = emit_ppc_wide(json_path, args.out, check=args.check,
                                   params=wide_params)
        else:
            result = emit_async(json_path, args.out, check=args.check)
    except Refusal as exc:
        print(f"refusal: {exc}", file=sys.stderr)
        return 2
    print(result["message"])
    return 0


if __name__ == "__main__":
    sys.exit(main())
