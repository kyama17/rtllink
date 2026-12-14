"""Mechanical Yosys-JSON -> Lean 4 BitVec emitter for ordinary RTL (issue #73).

Unlike :mod:`~rtllink.emit_lean`, this emitter claims no closed-form law and
pins no benchmark image.  It lowers every supported standard cell into a Lean
expression and derives ``step`` / ``out`` / ``init`` from the netlist itself.

Scope: one clock, two-valued nets, no X/Z, no delays, no hierarchy.  A
non-``$`` cell (a blackbox such as an SRAM) is abstract: its outputs become
extra ``Input`` fields and no combinational behaviour is claimed.  Anything
outside the contracted cell set, an x/z constant, a multi-driven or undriven
net, a combinational cycle or more than one clock is refused before a byte is
written (``Refusal`` / CLI exit 2).
"""

from __future__ import annotations

import re
from collections import Counter
from pathlib import Path
from typing import Any, Iterable

from . import cell_semantics, image_cache
try:  # shared stdlib helper from the x checker (issue #71)
    from .xcheck import src_location
except ImportError:  # standalone script invocation
    from xcheck import src_location
from .emit_lean import (
    _emit_image,
    _image_tables,
    _INPUT_SHAPE_ERRORS,
    fail,
    parse_bin,
)

# Cell sets and the operand-width acceptor are projections of the single
# checked-in semantics table (issue #123).  The module-level names stay for
# callers and tests; their *values* now have one definition.
SEQ_CELLS = cell_semantics.SEQ_CELLS
COMB_CELLS = cell_semantics.COMB_CELLS
ACCEPTED_CELLS = cell_semantics.ACCEPTED_CELLS
METADATA_CELLS = cell_semantics.METADATA_CELLS
MEMORY_CELLS = cell_semantics.MEMORY_CELLS
MEMORY_CELL_TYPES = cell_semantics.MEMORY_CELL_TYPES


def cell_width_problem(cell: dict) -> str | None:
    """Why this cell cannot be lowered on width grounds, or ``None``.

    Thin alias of the shared table-driven acceptor so every caller (emitter
    validation, ``ir``'s census, tests) sees one rule set.  Lowering reads the
    *connections*, which Yosys keeps consistent with the declared ``*_WIDTH``
    parameters.  Non-``$`` cells are abstract blackboxes: they have no
    combinational width contract here.
    """
    return cell_semantics.cell_width_problem(cell)


_ID_SANITISE = re.compile(r"[^A-Za-z0-9_]")


def _ident(name: str) -> str:
    """Turn a Yosys name into a valid, deterministic Lean identifier."""
    text = _ID_SANITISE.sub("_", str(name)).strip("_") or "net"
    if text[0].isdigit():
        text = "n_" + text
    return text


def _namespace(module: str) -> str:
    parts = [p for p in _ident(module).split("_") if p]
    camel = "".join(p[0].upper() + p[1:] if p else "" for p in parts) or "Generic"
    if camel[0].isdigit():
        camel = "N" + camel
    return f"RTLLink.Spec.Gen.{camel}"


def _src(value: Any) -> str | None:
    """One-line source attribute, or None when absent."""
    if value is None:
        return None
    text = " ".join(str(value).split())
    return text or None


def _src_of(entry: Any) -> str | None:
    """Normalised ``file:line`` of a Yosys cell / net / module entry."""
    if not isinstance(entry, dict):
        return None
    attributes = entry.get("attributes")
    if not isinstance(attributes, dict):
        return None
    return src_location(attributes.get("src"))


def _with_src(message: str, *entries: Any) -> str:
    """Add the first available RTL line to a refusal message (issue #71)."""
    for entry in entries:
        src = _src_of(entry)
        if src:
            return f"{message} [src: {src}]"
    return message


def _bit_expr(bit: Any) -> str:
    """A constant bit as a Lean Bool expression (refuse x/z)."""
    if isinstance(bit, str):
        if bit == "0":
            return "false"
        if bit == "1":
            return "true"
        fail(f"x/z or malformed connection constant {bit!r}")
    if isinstance(bit, int) and not isinstance(bit, bool):
        return "true" if bit else "false"
    fail(f"unsupported net bit {bit!r}")


def _const_bits(value: int, width: int) -> list[str]:
    return ["true" if (value >> i) & 1 else "false" for i in range(width)]


def _not(x: str) -> str:
    return f"(!{x})"


def _bin(op: str, a: str, b: str) -> str:
    return f"({a} {op} {b})"


def _ite(cond: str, yes: str, no: str) -> str:
    return f"(if {cond} then {yes} else {no})"


def _bv(bits: list[str]) -> str:
    if not bits:
        fail("zero-width BitVec has no two-valued meaning")
    return "BitVec.ofBoolListLE [" + ", ".join(bits) + "]"


def _ext(bits: list[str], width: int, signed: bool = False) -> list[str]:
    if len(bits) >= width:
        return bits[:width]
    fill = bits[-1] if signed and bits else "false"
    return list(bits) + [fill] * (width - len(bits))


def _word_of(bits: list[str], width: int, signed: bool = False) -> str:
    return _bv(_ext(bits, width, signed))


def _bits_of(expr: str, width: int) -> list[str]:
    return [f"({expr}).getLsbD {i}" for i in range(width)]


def _fold(op: str, bits: list[str]) -> str:
    if not bits:
        return "false" if op in ("&&", "==") else "true" if op == "||" else "false"
    acc = bits[0]
    for bit in bits[1:]:
        acc = _bin(op, acc, bit)
    return acc


def _truth(bits: list[str]) -> str:
    """The Verilog truth value of a word: non-zero (reduce-or), as a Bool.

    ``&&`` / ``||`` accept operands of any width because Verilog converts each
    to a truth value first.  A one-bit operand reduces to itself, so this is a
    strict generalisation of the old one-bit-only lowering (issue #114).
    """
    if not bits:
        return "false"
    acc = bits[0]
    for bit in bits[1:]:
        acc = _bin("||", acc, bit)
    return acc


class GenericImage:
    """Validated Yosys JSON with a mechanical Lean lowering.

    Construction performs all fail-closed checks; ``text()`` only renders the
    already-validated image.  ``report()`` feeds the shared ``_emit_image``
    writer so ``emit`` keeps the repository's ``--check`` byte-identity
    contract.
    """

    def __init__(self, json_path: Path, module: str | None = None, *,
                 blackbox: Iterable[str] = (),
                 memory_blackbox: Iterable[str] = ()) -> None:
        self.path = Path(json_path)
        for name in blackbox:
            if not isinstance(name, str) or not re.fullmatch(
                    r"[A-Za-z_][A-Za-z0-9_]*", name):
                fail(f"design.blackbox type {name!r} is not an identifier")
        self.blackbox = frozenset(blackbox)
        try:
            self.memory_blackbox = cell_semantics.normalize_memory_blackbox(
                memory_blackbox)
        except ValueError as exc:
            fail(str(exc))
        try:
            blob = image_cache.load(self.path)
        except OSError as exc:
            fail(f"{self.path}: cannot read the netlist image: {exc}")
        self.sha256 = blob.sha256
        try:
            modules = blob.json()["modules"]
        except _INPUT_SHAPE_ERRORS as exc:
            from .config import ConfigError  # local: config imports this module
            raise ConfigError(f"{self.path}: not a Yosys JSON with modules: {exc}") from exc
        if not isinstance(modules, dict) or not modules:
            fail(f"{self.path}: the Yosys JSON has no modules")
        if module in modules:
            self.module_name = module
        elif len(modules) == 1:
            self.module_name = next(iter(modules))
        else:
            fail(f"{self.path}: ambiguous modules {sorted(modules)}; "
                 "set netlist.module")
        mod = modules[self.module_name]
        if not isinstance(mod, dict):
            fail(f"{self.path}: module {self.module_name!r} is not an object")
        _image_tables(mod, str(self.path))
        self.mod = mod
        self.cells: dict[str, dict] = mod["cells"]
        self.ports: dict[str, dict] = mod["ports"]
        self.netnames: dict[str, dict] = mod["netnames"]
        self.census = dict(sorted(Counter(
            c.get("type", "") for c in self.cells.values()).items()))
        self.namespace = _namespace(self.module_name)
        self.checks = 0
        self.input_fields: dict[str, str] = {}
        self.input_sources: dict[str, str] = {}
        self._validate()
        self._analyse()

    def _fail_cell(self, name: str, message: str, cell: Any = None) -> None:
        """Refuse with the cell's RTL line when Yosys recorded ``src``."""
        fail(_with_src(message, cell if cell is not None else self.cells.get(name)))

    # ---- validation -------------------------------------------------------
    def _validate(self) -> None:
        for name, entry in sorted(self.ports.items()):
            if not isinstance(entry, dict) or entry.get("direction") not in (
                    "input", "output") or not isinstance(entry.get("bits"), list):
                fail(f"port {name!r} has no valid direction/bits")
            if entry["direction"] == "input":
                field = _ident(name)
                source = f"port:{name}"
                previous = self.input_sources.get(field)
                if previous is not None and previous != source:
                    fail(f"input port {name!r} sanitizes to {field!r}, already "
                         f"used by {previous}; refusing a colliding field")
                self.input_fields[name] = field
                self.input_sources[field] = source
        for name, entry in sorted(self.netnames.items()):
            if not isinstance(entry, dict) or not isinstance(entry.get("bits"), list):
                fail(f"netname {name!r} has no bits")
        for name, cell in sorted(self.cells.items()):
            if not isinstance(cell, dict) or not isinstance(
                    cell.get("connections"), dict):
                self._fail_cell(name, f"cell {name!r} has no connections", cell)
            ctype = cell.get("type", "")
            if not ctype.startswith("$") and self.blackbox \
                    and ctype not in self.blackbox:
                self._fail_cell(
                    name, f"blackbox cell type {ctype!r} at {name!r} is not "
                    f"declared in design.blackbox {sorted(self.blackbox)}", cell)
            params = cell.get("parameters", {})
            if not isinstance(params, dict):
                self._fail_cell(name, f"cell {name!r} has malformed parameters", cell)
            # Only standard cells carry Yosys binary literals.  A non-`$`
            # blackbox (SRAM etc.) may carry arbitrary string parameters and
            # is abstracted as input ports, so its parameters are not decoded.
            # Metadata cells ($scopeinfo, Yosys 0.48) likewise carry string
            # parameters (TYPE=module) and no logic; they are skipped here and
            # in every later pass (issue #123 corpus).
            if (cell.get("type", "").startswith("$")
                    and cell.get("type") not in METADATA_CELLS):
                # Issue #130: only memory's string parameters (MEMID /
                # PRIORITY_MASK / INIT) are skipped -- they are paths, masks
                # and unclaimed initial contents, not binary literals.  Every
                # other parameter (including memory ABITS / WIDTH / clock
                # polarity) is still parsed, so x/z never slips through.
                is_memory = cell_semantics.is_memory(cell.get("type", ""))
                for key, value in sorted(params.items()):
                    if is_memory and key in cell_semantics.MEMORY_STRING_PARAMS:
                        continue
                    try:
                        parse_bin(value, f"{name}.{key}")
                    except Exception as exc:  # Refusal: re-raise with the RTL line
                        self._fail_cell(name, str(exc), cell)
        # x/z anywhere in a connection is refused, including unused ports.
        for name, cell in sorted(self.cells.items()):
            for port, bits in sorted(cell["connections"].items()):
                if not isinstance(bits, list):
                    self._fail_cell(
                        name, f"cell {name!r} port {port!r} is not a bit vector", cell)
                for bit in bits:
                    try:
                        _bit_expr(bit)
                    except Exception as exc:  # Refusal: re-raise with the RTL line
                        self._fail_cell(name, str(exc), cell)

        # Operand widths are checked for *every* cell, not only the ones the
        # lowering happens to reach.  `ir`'s generic census calls the same
        # helper, so a cell/gen refusal is also an inventory anomaly (issue #114).
        for name, cell in sorted(self.cells.items()):
            problem = cell_width_problem(cell)
            if problem:
                self._fail_cell(name, f"{name}: {problem}", cell)

        clocks: dict[tuple, list[str]] = {}
        for name, cell in sorted(self.cells.items()):
            ctype = cell["type"]
            if ctype in METADATA_CELLS:
                continue  # $scopeinfo: hierarchy metadata, no logic to lower
            if cell_semantics.is_memory(ctype):
                if cell_semantics.memory_disposition(
                        ctype, self.memory_blackbox) != "abstract":
                    self._fail_cell(name, cell_semantics.memory_refusal(ctype), cell)
                continue  # abstract memory port bundle: no logic to lower
            if ctype not in ACCEPTED_CELLS and not ctype.startswith("$"):
                continue  # blackbox: abstracted as inputs
            if ctype not in ACCEPTED_CELLS:
                self._fail_cell(name, f"unsupported cell type {ctype!r} at {name!r}",
                                cell)
            if ctype in SEQ_CELLS:
                clk = cell["connections"].get("CLK")
                if not clk:
                    self._fail_cell(name, f"sequential cell {name!r} has no CLK", cell)
                pol = self._param(cell, "CLK_POLARITY", 1)
                if pol != 1:
                    self._fail_cell(
                        name, f"cell {name!r} is not rising-edge (CLK_POLARITY={pol})",
                        cell)
                clocks.setdefault(tuple(clk), []).append(name)
        if len(clocks) > 1:
            detail = ", ".join(str(k) for k in sorted(clocks, key=str))
            fail(f"multiple clock domains are out of scope: {detail}")

        # Driver map.  Blackbox outputs are abstract inputs, never equations.
        self.abstract: dict[str, tuple[str, int]] = {}
        self.producers: dict[Any, tuple] = {}
        for port, entry in sorted(self.ports.items()):
            if entry["direction"] != "input":
                continue
            self.input_fields.setdefault(port, _ident(port))
            for idx, bit in enumerate(entry["bits"]):
                if isinstance(bit, str):
                    _bit_expr(bit)  # a tied input constant
                    continue
                self._drive(bit, ("port", port, idx))
        for name, cell in sorted(self.cells.items()):
            ctype = cell["type"]
            memory = cell_semantics.is_memory(ctype)
            abstract = memory or not ctype.startswith("$")
            # Issue #130: a memory's declared read-data port is an abstract
            # input, just like a blackbox output.  Write-only memory has none.
            ports = ((MEMORY_CELLS[ctype].output,) if memory
                     and MEMORY_CELLS[ctype].output else ("Y", "Q"))
            for port in ports:
                for idx, bit in enumerate(cell["connections"].get(port, [])):
                    if isinstance(bit, str):
                        continue
                    if abstract:
                        field = "abstract_" + _ident(name) + "_" + port.lower()
                        source = f"blackbox:{name}.{port}"
                        previous = self.input_sources.get(field)
                        if previous is not None and previous != source:
                            fail(f"blackbox {name!r} output port {port!r} "
                                 f"sanitizes to {field!r}, already used by "
                                 f"{previous}; refusing a colliding field")
                        self.abstract.setdefault(field, (name, port))
                        self.input_fields[field] = field
                        self.input_sources[field] = source
                        self._drive(bit, ("abstract", field, idx))
                    else:
                        self._drive(bit, ("cell", name, idx))

    def _drive(self, bit: Any, driver: tuple) -> None:
        if bit in self.producers:
            previous = self.producers[bit]
            cell = self.cells.get(previous[1]) if previous[0] == "cell" else None
            fail(_with_src(f"net bit {bit!r} is driven twice "
                           f"(second driver {driver[0]}.{driver[1]})", cell))
        self.producers[bit] = driver

    @staticmethod
    def _param(cell: dict, key: str, default: int) -> int:
        raw = cell.get("parameters", {}).get(key)
        if raw is None:
            return default
        return parse_bin(raw, f"{cell.get('type', 'cell')}.{key}")

    # ---- analysis ---------------------------------------------------------
    def _analyse(self) -> None:
        self.output_fields: dict[str, str] = {}
        self.state_fields: dict[str, str] = {}
        self.regs: list[dict] = []
        self._cmemo: dict[str, list[str]] = {}
        self._used: set[str] = set()
        # Issue #95: each cell word is defined once in the generated Lean.
        # `_cmemo` holds the short reference bits handed to consumers; `_cdefs`
        # holds the single word expression and `_corder` fixes a deterministic,
        # dependency-first order for the emitted `let` block.
        self._cdefs: dict[str, tuple[int, str]] = {}
        self._corder: list[str] = []
        self._word_names: dict[str, str] = {}
        self._cdeps: dict[str, set[str]] = {}

        for port, entry in sorted(self.ports.items()):
            if entry["direction"] == "output":
                self.output_fields[port] = self._field(port)

        for cell_name, cell in sorted(self.cells.items()):
            ctype = cell["type"]
            if ctype not in SEQ_CELLS:
                continue
            q = cell["connections"].get("Q", [])
            if not q:
                self._fail_cell(cell_name, f"sequential cell {cell_name!r} has no Q",
                                cell)
            width = self._param(cell, "WIDTH", len(q))
            if width != len(q):
                self._fail_cell(
                    cell_name, f"cell {cell_name!r}: WIDTH {width} != {len(q)} Q bits",
                    cell)
            for port in ("D", "CLK"):
                if len(cell["connections"].get(port, [])) != width and port == "D":
                    fail(f"cell {cell_name!r}: D width does not match Q")
            candidates = sorted(
                name for name, entry in self.netnames.items()
                if entry.get("bits") == q and not name.startswith("$"))
            net_name = candidates[0] if candidates else cell_name
            field = self._state_field(net_name)
            for idx, qbit in enumerate(q):
                self.producers[qbit] = ("reg", field, idx)
            reg: dict[str, Any] = {
                "cell": cell_name, "type": ctype, "field": field,
                "width": width, "bits": q, "reset": None,
            }
            if ctype in ("$adff", "$adffe"):
                reg["reset"] = self._async_reset(cell, width)
            elif ctype in ("$sdff", "$sdffe"):
                reg["reset"] = self._sync_reset(cell, width)
            if ctype == "$aldff":
                reg["aload"] = self._async_load(cell, width)
            if ctype in ("$dffe", "$adffe", "$sdffe"):
                reg["enable"] = self._enable(cell, width)
            self.regs.append(reg)
        if not self.regs:
            fail("the netlist has no state-holding cell; there is no step to emit")

    def _field(self, name: str) -> str:
        base = _ident(name)
        field = base
        idx = 2
        while field in self._used:
            field = f"{base}_{idx}"
            idx += 1
        self._used.add(field)
        return field

    def _state_field(self, name: str) -> str:
        return self._field("r_" + name)

    def _async_reset(self, cell: dict, width: int) -> dict:
        arst = cell["connections"].get("ARST", [])
        if len(arst) != 1:
            fail(f"{cell['type']} needs a one-bit ARST")
        value = self._param(cell, "ARST_VALUE", 0)
        pol = self._param(cell, "ARST_POLARITY", 0)
        return {"kind": "async", "net": arst[0], "polarity": pol,
                "value": value, "width": width}

    def _sync_reset(self, cell: dict, width: int) -> dict:
        sync = cell["connections"].get("S", [])
        if len(sync) != 1:
            fail(f"{cell['type']} needs a one-bit S")
        value = self._param(cell, "S_VALUE", 0)
        pol = self._param(cell, "S_POLARITY", 1)
        return {"kind": "sync", "net": sync[0], "polarity": pol,
                "value": value, "width": width}

    def _async_load(self, cell: dict, width: int) -> dict:
        """Yosys `$aldff`: ALOAD asserts and AD (a net word) becomes Q.

        Unlike `$adff`'s ARST_VALUE there is no reset constant: the loaded
        value is the connected AD word, so init stays 0 and `step` overrides
        Q with AD while ALOAD is active (same priority as an async reset).
        """
        aload = cell["connections"].get("ALOAD", [])
        if len(aload) != 1:
            fail(f"{cell['type']} needs a one-bit ALOAD")
        ad = cell["connections"].get("AD", [])
        if len(ad) != width:
            fail(f"{cell['type']}: AD width does not match Q")
        pol = self._param(cell, "ALOAD_POLARITY", 1)
        return {"kind": "async-load", "net": aload[0], "polarity": pol,
                "ad": ad, "width": width}

    def _enable(self, cell: dict, width: int) -> dict:
        en = cell["connections"].get("EN", [])
        if len(en) != 1:
            fail(f"{cell['type']} needs a one-bit EN")
        pol = self._param(cell, "ENABLE_POLARITY", 1)
        return {"net": en[0], "polarity": pol, "width": width}

    def _fire(self, net: Any, polarity: int) -> str:
        expr = f"({self.bit(net)})"
        return expr if polarity else _not(expr)

    # ---- lowering ---------------------------------------------------------
    def bit(self, bit: Any, stack: frozenset[str] = frozenset()) -> str:
        if isinstance(bit, str) and bit in ("0", "1"):
            return _bit_expr(bit)
        self.checks += 1
        driver = self.producers.get(bit)
        if driver is None:
            fail(f"net bit {bit!r} is undriven")
        kind, name, idx = driver
        if kind == "port":
            return f"i.{self.input_fields[name]}.getLsbD {idx}"
        if kind == "abstract":
            return f"i.{self.input_fields[name]}.getLsbD {idx}"
        if kind == "reg":
            return f"s.{name}.getLsbD {idx}"
        if name in stack:
            fail(f"combinational cycle through cell {name!r}")
        return self.cell_bits(name, stack | {name})[idx]

    def word(self, bits: list[Any], stack: frozenset[str]) -> list[str]:
        return [self.bit(bit, stack) for bit in bits]

    def _direct_word(self, bits: list[str], width: int, signed: bool) -> str | None:
        """Reference a whole word when `bits` are one source's consecutive LSBs.

        Rebuilding `BitVec.ofBoolListLE [w.getLsbD 0, ...]` for a word-level
        operand makes Lean elaborate a large reducible term for every bit.
        The whole-word reference is definitionally the same value and keeps
        both the generated term and elaboration cost small (issue #95).
        """
        # Keep the source width too: `bits[0..n)` may be only the low slice of
        # a wider port / cell word, in which case the whole word is *not* the
        # same value and the bit-level lowering must be used instead.
        sources: dict[str, tuple[str, int]] = {}
        for field in set(self.input_fields.values()):
            sources[f"i.{field}"] = (f"i.{field}", self._input_width(field))
        for reg in self.regs:
            sources[f"s.{reg['field']}"] = (f"s.{reg['field']}", reg["width"])
        for cell, wn in self._word_names.items():
            sources[f"({wn})"] = (f"({wn})", self._cdefs[cell][0])
        match: tuple[str, int] | None = None
        for idx, bit in enumerate(bits):
            hit = next((src for pre, src in sources.items()
                        if bit == f"{pre}.getLsbD {idx}"), None)
            if hit is None or (match is not None and hit[0] != match[0]):
                return None
            match = hit
        if match is None or match[1] != len(bits):
            return None  # a slice (or width mismatch) needs the bit-level form
        expr = match[0]
        if len(bits) == width:
            return expr
        if signed:
            return f"({expr}).signExtend {width}"
        return f"({expr}).setWidth {width}"

    def cell_bits(self, name: str, stack: frozenset[str]) -> list[str]:
        if name in self._cmemo:
            return self._cmemo[name]
        cell = self.cells[name]
        ctype = cell["type"]
        if ctype in SEQ_CELLS:
            fail(f"sequential cell {name!r} was read as a combinational cell")
        if cell_semantics.is_memory(ctype):
            fail(f"memory cell {name!r} is abstract; no combinational law "
                 "(held values are not claimed)")
        if ctype.startswith("$") and ctype not in COMB_CELLS:
            fail(f"unsupported cell type {ctype!r} at {name!r}")
        if not ctype.startswith("$"):
            fail(f"blackbox {name!r} was read as a combinational cell")
        con = cell["connections"]
        problem = cell_width_problem(cell)
        if problem:
            fail(f"{name}: {problem}")
        p = cell.get("parameters", {})
        y = con.get("Y", [])
        yw = len(y)
        if yw == 0:
            fail(f"cell {name!r} has no Y")
        a_bits = con.get("A", [])
        b_bits = con.get("B", [])
        a_signed = self._param(cell, "A_SIGNED", 0) != 0
        b_signed = self._param(cell, "B_SIGNED", 0) != 0
        a_width = self._param(cell, "A_WIDTH", len(a_bits))
        b_width = self._param(cell, "B_WIDTH", len(b_bits))
        # Word-level cells already compute a `BitVec`; keep that expression as
        # the single `let` body instead of re-emitting it once per output bit.
        word_expr: str | None = None
        expr_width = yw

        def word(port: str) -> list[str]:
            return self.word(con.get(port, []), stack)

        def operand(port: str, width: int, signed: bool) -> str:
            bits = word(port)
            direct = self._direct_word(bits, width, signed)
            return direct if direct is not None else _word_of(bits, width, signed)

        # Issue #123: dispatch on the declared family / op / reduction / arms
        # rather than on a parallel `ctype` ladder.  The rendered expressions
        # are byte-identical to the old lowering (frozen models stay frozen).
        spec = cell_semantics.spec(ctype)
        family, op = spec.family, spec.op
        if family == "bitwise-unary":
            out = [_not(x) for x in _ext(word("A"), yw, a_signed)]
        elif family == "bitwise":
            width = max(len(a_bits), len(b_bits))
            aa = _ext(word("A"), width, a_signed)
            bb = _ext(word("B"), width, b_signed)
            lean_op = {"and": "&&", "or": "||", "xor": "!=",
                       "nand": "&&", "nor": "||", "xnor": "!="}[op]
            out = [_bin(lean_op, x, y) for x, y in zip(aa, bb)]
            if op in ("nand", "nor", "xnor"):
                out = [_not(x) for x in out]
            out = _ext(out, yw)
        elif family == "reduce":
            aa = word("A")
            if spec.reduction == "and":
                val = _fold("&&", aa)
            elif spec.reduction in ("or", "bool"):
                # Yosys `$reduce_bool` is Y = (A != 0) = |A, i.e. the same
                # truth-value lowering as `$reduce_or` (issue #121).  A_SIGNED
                # is irrelevant; Y_WIDTH is applied by `_ext` below.
                val = _fold("||", aa)
            elif spec.reduction == "xor":
                val = _fold("!=", aa)
            else:
                val = _not(_fold("!=", aa))
            out = _ext([val], yw)
        elif family == "logic":
            if op == "not":
                val = _not(_fold("||", word("A")))
            else:
                # Verilog && / || compare truth values, not bit 0: reduce each
                # operand with || (non-zero) before the Bool operation.  This
                # accepts multi-bit / mixed-width operands (Yosys 0.33 emits
                # e.g. A_WIDTH=1, B_WIDTH=8, Y_WIDTH=1) without changing the
                # one-bit case (issue #114).
                val = _bin("&&" if op == "and" else "||",
                           _truth(word("A")), _truth(word("B")))
            out = _ext([val], yw)
        elif family == "mux":
            sel = word("S")
            aa = _ext(word("A"), yw, a_signed)
            bb = _ext(word("B"), yw, b_signed)
            out = [_ite(sel[0], y, x) for x, y in zip(aa, bb)]
        elif family == "pmux":
            # Yosys `$pmux`: A is the WIDTH-bit default, B holds N arms of
            # WIDTH bits (N = S_WIDTH), S is the N-bit one-hot select and Y
            # is the WIDTH-bit output.  There is no `P` port (issue #119).
            # simlib.v applies arms in ascending index order, so a later
            # asserted select overrides an earlier one ("backmost wins").
            if spec.arms != "ascending-last-wins":
                fail(f"no lowering for pmux arms rule {spec.arms!r}")
            sel = word("S")
            arms = word("B")
            base = _ext(word("A"), yw, a_signed)
            for i, s in enumerate(sel):
                arm = _ext(arms[i * yw:(i + 1) * yw], yw, b_signed)
                base = [_ite(s, new, old) for old, new in zip(base, arm)]
            out = _ext(base, yw)
        elif family == "bwmux":
            # Issue #135: Yosys `$bwmux` is a column of 1-bit `$mux` cells,
            # selected per bit by the S mask (not one-hot): Y[i] = S[i] ? B[i] : A[i].
            sel = _ext(word("S"), yw)
            aa = _ext(word("A"), yw)
            bb = _ext(word("B"), yw)
            out = [_ite(s, b, a) for a, b, s in zip(aa, bb, sel)]
        elif family == "bmux":
            # `$bmux` decodes S as an unsigned binary index into WIDTH-bit
            # slices of A: Y = A[S*WIDTH +: WIDTH].  Rendered with the same
            # ascending `_ite` override chain as `$pmux`'s arms.
            sel = word("S")
            arms = word("A")
            if not sel:
                out = _ext(arms, yw)  # S_WIDTH = 0: simlib pass-through
            else:
                index = _word_of(sel, len(sel))
                out = ["false"] * yw
                for k in range(1 << len(sel)):
                    cond = f"({index} == {k})"
                    arm = _ext(arms[k * yw:(k + 1) * yw], yw)
                    out = [_ite(cond, p, o) for o, p in zip(out, arm)]
        elif family == "demux":
            # `$demux` is the decode inverse: only slice S of Y carries A,
            # every other WIDTH-bit slice is zero (S_WIDTH = 0 passes A).
            sel = word("S")
            a_bits = word("A")
            aw = len(a_bits)
            if not sel:
                out = _ext(a_bits, yw)
            else:
                index = _word_of(sel, len(sel))
                out = ["false"] * yw
                for k in range(1 << len(sel)):
                    cond = f"({index} == {k})"
                    for j in range(aw):
                        out[k * aw + j] = _ite(cond, a_bits[j], "false")
        elif family == "arith":
            width = max(a_width, b_width, yw) if op != "neg" else max(a_width, yw)
            aa = operand("A", width, a_signed)
            if op == "add":
                expr = _bin("+", aa, operand("B", width, b_signed))
            elif op == "sub":
                expr = _bin("-", aa, operand("B", width, b_signed))
            elif op == "mul":
                expr = _bin("*", aa, operand("B", width, b_signed))
            else:
                expr = _bin("-", "0", aa)
            out = _bits_of(expr, yw)
            word_expr, expr_width = expr, width
        elif family == "compare":
            width = max(a_width, b_width)
            signed = a_signed and b_signed
            aa = operand("A", width, a_signed)
            bb = operand("B", width, b_signed)
            left, right = (f"(({aa}).toInt)", f"(({bb}).toInt)") if signed else (
                f"(({aa}).toNat)", f"(({bb}).toNat)")
            lean_op = {"eq": "==", "ne": "!=", "lt": "<", "le": "<=",
                       "gt": ">", "ge": ">=", "ult": "<", "ule": "<=",
                       "ugt": ">", "uge": ">="}[op]
            out = _ext([_bin(lean_op, left, right)], yw)
        elif family == "shift":
            width = max(a_width, yw)
            aa = operand("A", width, a_signed)
            raw_b = word("B")
            amount = f"(({_word_of(raw_b, max(b_width, len(raw_b)))}).toNat)"
            if op in ("shift", "shiftx"):
                negative = raw_b[-1] if b_signed and raw_b else "false"
                neg_amount = f"({(1 << b_width)} - {amount})"
                if op == "shift":
                    expr = _ite(negative, _bin("<<<", aa, neg_amount),
                                _bin(">>>", aa, amount))
                else:
                    # Yosys `$shiftx` also interprets a signed negative B as
                    # a left shift.  Out-of-range fills read as zero in the
                    # two-state model (same as the Python crosscheck).
                    right = _ite(_bin("<", amount, str(width)),
                                 _bin(">>>", aa, amount), "0")
                    left = _ite(_bin("<", neg_amount, str(width)),
                                _bin("<<<", aa, neg_amount), "0")
                    expr = _ite(negative, left, right)
            elif op in ("shl", "sshl"):
                expr = _bin("<<<", aa, amount)
            elif op == "shr":
                expr = _bin(">>>", aa, amount)
            else:
                expr = f"(BitVec.sshiftRight ({aa}) {amount})"
            out = _bits_of(expr, yw)
            word_expr, expr_width = expr, width
        else:  # pragma: no cover - guarded by ACCEPTED_CELLS
            fail(f"no lowering for cell type {ctype!r} at {name!r}")
        if len(out) != yw:
            fail(f"cell {name!r}: produced {len(out)} bits for {yw} Y bits")
        # Issue #95: `out` is built from short references to upstream cell
        # words, so this expression is emitted once and never re-inlined at
        # its consumers.  Consumers receive `(w_<name>).getLsbD i` instead.
        if word_expr is None:
            word_expr = _bv(out)
        elif expr_width != yw:
            word_expr = f"({word_expr}).setWidth {yw}"
        joined = ", ".join(out) + ", " + word_expr
        deps = {other for other, wn in self._word_names.items()
                if f"({wn}).getLsbD" in joined or f"({wn})" in word_expr}
        word_name = self._field("w_" + _ident(name))
        self._word_names[name] = word_name
        self._cdefs[name] = (yw, word_expr)
        self._corder.append(name)
        self._cdeps[name] = deps
        self._cmemo[name] = [f"({word_name}).getLsbD {i}" for i in range(yw)]
        self.checks += 1
        return self._cmemo[name]

    # ---- rendering --------------------------------------------------------
    def _next_reg(self, reg: dict) -> list[str]:
        cell = self.cells[reg["cell"]]
        con = cell["connections"]
        d = self.word(con.get("D", []), frozenset())
        if len(d) != reg["width"]:
            fail(f"{reg['cell']}: D width does not match Q")
        result = d
        # Yosys `$adffe` / `$sdffe`: reset has priority over the enable.  Hold
        # first, then override with the reset value (the reverse order made an
        # asserted reset ineffective while EN was inactive).
        enable = reg.get("enable")
        if enable is not None:
            fire = self._fire(enable["net"], enable["polarity"])
            held = [f"s.{reg['field']}.getLsbD {i}" for i in range(reg["width"])]
            result = [_ite(fire, x, old) for x, old in zip(result, held)]
        reset = reg.get("reset")
        if reset is not None:
            fire = self._fire(reset["net"], reset["polarity"])
            value = _const_bits(reset["value"] & ((1 << reg["width"]) - 1),
                                reg["width"])
            result = [_ite(fire, v, x) for x, v in zip(result, value)]
        # Issue #135: `$aldff` async load has the highest priority (it is an
        # asynchronous event like `$adff`'s reset), but the loaded word is the
        # AD port rather than a constant parameter.  Applied last so it wins.
        aload = reg.get("aload")
        if aload is not None:
            fire = self._fire(aload["net"], aload["polarity"])
            ad = self.word(aload["ad"], frozenset())
            if len(ad) != reg["width"]:
                fail(f"{aload.get('kind', '$aldff')}: AD width does not match Q")
            result = [_ite(fire, x, old) for old, x in zip(result, ad)]
        return result

    def _field_literal(self, name: str, bits: list[str]) -> str:
        return f"{name} := {_bv(bits)}"

    def _closure(self, names: Iterable[str]) -> set[str]:
        seen: set[str] = set()
        todo = list(names)
        while todo:
            name = todo.pop()
            if name in seen:
                continue
            seen.add(name)
            todo.extend(self._cdeps[name])
        return seen

    def _let_lines(self, fields: list[tuple[str, list[str]]]) -> list[str]:
        """Issue #95: one `let` per used cell word, dependencies first."""
        bits = ", ".join(bit for _, group in fields for bit in group)
        used = self._closure(
            name for name, wn in self._word_names.items()
            if f"({wn}).getLsbD" in bits)
        return [
            f"  let {self._word_names[name]} : BitVec {width} := {expr}"
            for name in self._corder if name in used
            for width, expr in (self._cdefs[name],)
        ]

    def text(self) -> str:
        # Render the field bodies first.  This discovers every cell word that
        # `step` / `out` consume and fills `_cdefs` / `_corder` in a deterministic
        # dependency-first order (combinational cycles are already refused).
        step_fields = [(reg["field"], self._next_reg(reg)) for reg in self.regs]
        out_fields = [
            (field, self.word(self.ports[port]["bits"], frozenset()))
            for port, field in sorted(self.output_fields.items())
        ]
        inits = []
        for reg in self.regs:
            value = 0
            if reg.get("reset") is not None:
                value = reg["reset"]["value"]
            inits.append((reg["field"], _const_bits(value, reg["width"])))
        census = ", ".join(f"{t} {n}" for t, n in self.census.items())
        lines = [
            "-- Generated by cli/rtllink/emit_generic.py; DO NOT EDIT.",
            "-- DO NOT EDIT: re-run the emitter instead.",
            "--",
            # Issue #102: a project-relative image name keeps the emitted
            # model byte-identical across checkouts; an absolute path here
            # made standalone golden models impossible to check in.
            f"-- image: {self.path.name}",
            f"-- image sha256: {self.sha256}",
            f"-- module: {self.module_name}",
            f"-- cells: {len(self.cells)} ({census})",
            "-- accepted cells: " + " ".join(sorted(ACCEPTED_CELLS)),
            "-- scope: one clock, two-valued nets, no X/Z, no delays, no hierarchy.",
            "-- blackbox cells are abstract inputs; no combinational law is claimed.",
        ]
        if self.blackbox:
            lines.append("-- declared blackbox cell types: "
                         + " ".join(sorted(self.blackbox)))
        if self.memory_blackbox:
            lines.append("-- declared abstract memory cell types: "
                         + " ".join(sorted(self.memory_blackbox)))
            lines.append("-- memory read data is an abstract input; "
                         "held-value equivalence is not claimed.")
        src = _src(self.mod.get("attributes", {}).get("src"))
        if src:
            lines.append(f"-- src (module): {src}")
        for name, cell in sorted(self.cells.items()):
            value = _src(cell.get("attributes", {}).get("src"))
            if value:
                lines.append(f"-- src (cell {name}): {value}")
        for name, entry in sorted(self.netnames.items()):
            value = _src(entry.get("attributes", {}).get("src"))
            if value:
                lines.append(f"-- src (net {name}): {value}")
        lines += [
            "-- no bv_decide, no native_decide, no custom axiom.",
            "",
            # Issue #102: the emitted BitVec terms only need Lean's Std
            # library.  Mathlib.Data.BitVec pulled the whole mathlib build
            # into standalone projects (and every crosscheck probe), which
            # made a dogfood checkout without a mathlib cache unusable.
            "import Std",
            "",
            "set_option autoImplicit false",
            "set_option linter.unusedVariables false",
            "",
            f"namespace {self.namespace}",
            "",
            "/-- Netlist-derived state: one `BitVec` per register. -/",
            "structure GState where",
        ]
        for reg in self.regs:
            lines.append(f"  {reg['field']} : BitVec {reg['width']}")
        lines += ["  deriving DecidableEq, Repr", "",
                  "/-- Primary inputs plus abstract blackbox outputs (clock excluded). -/",
                  "structure Input where"]
        for field in sorted(set(self.input_fields.values())):
            width = self._input_width(field)
            lines.append(f"  {field} : BitVec {width}")
        lines += ["  deriving DecidableEq, Repr", "",
                  "/-- Primary outputs of the module. -/",
                  "structure Output where"]
        for port, field in sorted(self.output_fields.items()):
            lines.append(f"  {field} : BitVec {len(self.ports[port]['bits'])}")
        lines += ["  deriving DecidableEq, Repr", "",
                  "def step (s : GState) (i : Input) : GState :="]
        lines += self._let_lines(step_fields)
        lines += ["  {"]
        rendered = [self._field_literal(field, bits)
                    for field, bits in step_fields]
        lines.append("    " + "\n    ".join(rendered))
        lines += ["  }", "",
                  "def out (s : GState) (i : Input) : Output :="]
        lines += self._let_lines(out_fields)
        lines += ["  {"]
        outs = [self._field_literal(field, bits) for field, bits in out_fields]
        lines.append("    " + "\n    ".join(outs))
        lines += ["  }", "", "def init : GState :=", "  {"]
        init_literals = [self._field_literal(field, bits)
                         for field, bits in inits]
        lines.append("    " + "\n    ".join(init_literals))
        lines += ["  }", "",
                  "/-- Flattened state/output values for the independent crosscheck. -/",
                  "def probe (s : GState) (i : Input) : List Nat :=",
                  "  let s' := step s i",
                  "  let o := out s i",
                  "  [" + ", ".join(
                      [f"s'.{r['field']}.toNat" for r in self.regs]
                      + [f"o.{f}.toNat" for _, f in sorted(self.output_fields.items())]
                  ) + "]", "",
                  "def probeInit (i : Input) : List Nat := probe init i", "",
                  f"end {self.namespace}", ""]
        return "\n".join(lines)

    def _input_width(self, field: str) -> int:
        # Abstract blackbox outputs are not primary ports: check them first,
        # otherwise the `input_fields` alias would be mistaken for a 1-bit port.
        for mapped, (cell_name, port) in self.abstract.items():
            if mapped == field:
                cell = self.cells[cell_name]
                return len(cell["connections"].get(port, []))
        for port, mapped in self.input_fields.items():
            if mapped == field and port in self.ports:
                return len(self.ports[port]["bits"])
        fail(f"input field {field!r} has no width")

    def report(self) -> dict:
        return {"cells": len(self.cells), "sha256": self.sha256,
                "checks": self.checks, "state": len(self.regs)}


def emit(json_path: Path, out_path: Path, *, check: bool = False,
         module: str | None = None, blackbox: Iterable[str] = (),
         memory_blackbox: Iterable[str] = ()) -> dict:
    """Validate the netlist and write (or byte-compare) its generic Lean model."""
    im = GenericImage(json_path, module=module, blackbox=blackbox,
                      memory_blackbox=memory_blackbox)
    return _emit_image(im, out_path, check=check, module=im.module_name,
                       extra={"state": len(im.regs), "emitter": "generic"})
