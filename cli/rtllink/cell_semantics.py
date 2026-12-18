"""Declarative semantics of the Yosys ``simlib.v`` standard cells (issue #123).

This module is the **single source of truth** for the generic emitter stack:

* :mod:`~rtllink.emit_generic` derives its accepted-cell sets, its shared
  operand-width acceptor and its Lean lowering dispatch from :data:`CELLS`;
* :mod:`~rtllink.generic_xcheck` derives its evaluator's cell set and its
  two-state combinational kernel from the same table (it stays independent at
  the *comparison* level: Python values are checked against Lean ``#eval``);
* :mod:`~rtllink.ir` derives the law-free inventory's acceptor from it.

A cell is added here once, with its ports / width rule / signedness /
truthiness / reduction / mux arms, and is then covered by the three consumers
and the cross-module consistency tests.  Cells outside the table are refused
rather than guessed: X/Z, multiple clocks and undeclared blackboxes stay
outside the contracted two-state boundary.

Yosys memory cells (issue #130) are a separate, *abstract* category in
:data:`MEMORY_CELLS`: their address / data / write-enable ports are bundled as
declared, but no equivalence of held values is claimed.  A memory read's data
word is an external input, never a function of earlier writes.  Memory cells
are accepted only when explicitly declared via ``design.memory_blackbox``;
otherwise they are refused fail-closed.
"""

from __future__ import annotations

import re
from dataclasses import dataclass


@dataclass(frozen=True)
class CellSpec:
    """One Yosys cell's two-state contract, independent of any output language."""

    type: str
    kind: str                 # "seq" (state-holding) or "comb"
    ports: tuple[str, ...]    # connected inputs (the output port is separate)
    output: str               # "Y" for combinational, "Q" for registers
    width: str                # key into WIDTH_RULES
    signed: tuple[str, ...]   # signedness parameters this cell actually reads
    truthy: tuple[str, ...]   # ports reduced to their Verilog truth value
    reduction: str            # "" or "and" / "or" / "bool" / "xor" / "xnor"
    arms: str                 # "" or "ascending-last-wins" for `$pmux`
    family: str               # lowering / evaluation family
    op: str                   # operation within that family


def _seq(ctype: str, *ports: str) -> CellSpec:
    return CellSpec(ctype, "seq", ports, "Q", "any", (), (), "", "",
                    "register", ctype[1:])


def _comb(ctype: str, family: str, op: str, ports: tuple[str, ...],
          width: str, signed: tuple[str, ...] = (), *, truthy: tuple[str, ...] = (),
          reduction: str = "", arms: str = "") -> CellSpec:
    return CellSpec(ctype, "comb", ports, "Y", width, signed, truthy,
                    reduction, arms, family, op)


_SIGNED_AB = ("A_SIGNED", "B_SIGNED")
_SIGNED_A = ("A_SIGNED",)

CELLS: dict[str, CellSpec] = {spec.type: spec for spec in (
    # Registers: `step` handles CLK / reset / enable; their width contract is
    # validated against Q by GenericImage._analyse, not by WIDTH_RULES.
    _seq("$dff", "CLK", "D"),
    _seq("$adff", "CLK", "ARST", "D"),
    # Issue #135: `$aldff` is an async-*load* DFF.  When ALOAD fires, Q takes
    # the AD word (a net, not a reset constant); otherwise the clock edge takes
    # D.  Ports follow Yosys' simlib order: CLK, ALOAD, AD, D, Q.
    _seq("$aldff", "CLK", "ALOAD", "AD", "D"),
    _seq("$sdff", "CLK", "S", "D"),
    _seq("$dffe", "CLK", "EN", "D"),
    _seq("$adffe", "CLK", "ARST", "EN", "D"),
    _seq("$sdffe", "CLK", "S", "EN", "D"),

    # Bitwise (Yosys pads the shorter operand, sign-extending when declared).
    _comb("$and", "bitwise", "and", ("A", "B"), "equal-ab", _SIGNED_AB),
    _comb("$or", "bitwise", "or", ("A", "B"), "equal-ab", _SIGNED_AB),
    _comb("$xor", "bitwise", "xor", ("A", "B"), "equal-ab", _SIGNED_AB),
    _comb("$nand", "bitwise", "nand", ("A", "B"), "equal-ab", _SIGNED_AB),
    _comb("$nor", "bitwise", "nor", ("A", "B"), "equal-ab", _SIGNED_AB),
    _comb("$xnor", "bitwise", "xnor", ("A", "B"), "equal-ab", _SIGNED_AB),
    _comb("$not", "bitwise-unary", "not", ("A",), "any", _SIGNED_A),

    # Reductions: A_SIGNED is irrelevant, Y_WIDTH is applied after the fold.
    # `$reduce_bool` is Yosys' truth-value twin of `$reduce_or` (#121).
    _comb("$reduce_and", "reduce", "and", ("A",), "any",
          reduction="and"),
    _comb("$reduce_or", "reduce", "or", ("A",), "any",
          reduction="or"),
    _comb("$reduce_bool", "reduce", "bool", ("A",), "any",
          reduction="bool"),
    _comb("$reduce_xor", "reduce", "xor", ("A",), "any",
          reduction="xor"),
    _comb("$reduce_xnor", "reduce", "xnor", ("A",), "any",
          reduction="xnor"),

    # Verilog truth operators: each operand is reduced to "non-zero" first,
    # so multi-bit / mixed-width operands are legal (#114).
    _comb("$logic_and", "logic", "and", ("A", "B"), "truthy-ab",
          truthy=("A", "B")),
    _comb("$logic_or", "logic", "or", ("A", "B"), "truthy-ab",
          truthy=("A", "B")),
    _comb("$logic_not", "logic", "not", ("A",), "truthy-a", truthy=("A",)),

    # Muxes.  `$pmux` has no `P` port: A = default, B = N arms of WIDTH bits,
    # S = N selects, arms applied in ascending index order (#119).
    _comb("$mux", "mux", "mux", ("A", "B", "S"), "mux-onebit"),
    _comb("$pmux", "pmux", "pmux", ("A", "B", "S"), "pmux-arms",
          arms="ascending-last-wins"),
    # Issue #135: the remaining simlib mux shapes.  `$bwmux` is a column of
    # one-bit muxes selected by a per-bit mask; `$bmux` decodes a binary index
    # to slice A; `$demux` is its inverse (one slice of Y gets A, rest are 0).
    # All three are sign-insensitive: only bit positions / index values matter.
    _comb("$bwmux", "bwmux", "bwmux", ("A", "B", "S"), "bwmux-equal"),
    _comb("$bmux", "bmux", "bmux", ("A", "S"), "bmux-slices"),
    _comb("$demux", "demux", "demux", ("A", "S"), "demux-slices"),

    # Arithmetic and comparison.  Comparisons honour signedness only when both
    # operands are declared signed (`$eq` / `$ne` are sign-insensitive).
    _comb("$add", "arith", "add", ("A", "B"), "any", _SIGNED_AB),
    _comb("$sub", "arith", "sub", ("A", "B"), "any", _SIGNED_AB),
    _comb("$mul", "arith", "mul", ("A", "B"), "any", _SIGNED_AB),
    _comb("$neg", "arith", "neg", ("A",), "any", _SIGNED_A),
    _comb("$eq", "compare", "eq", ("A", "B"), "any", _SIGNED_AB),
    _comb("$ne", "compare", "ne", ("A", "B"), "any", _SIGNED_AB),
    _comb("$lt", "compare", "lt", ("A", "B"), "any", _SIGNED_AB),
    _comb("$le", "compare", "le", ("A", "B"), "any", _SIGNED_AB),
    _comb("$gt", "compare", "gt", ("A", "B"), "any", _SIGNED_AB),
    _comb("$ge", "compare", "ge", ("A", "B"), "any", _SIGNED_AB),
    _comb("$ult", "compare", "ult", ("A", "B"), "any", _SIGNED_AB),
    _comb("$ule", "compare", "ule", ("A", "B"), "any", _SIGNED_AB),
    _comb("$ugt", "compare", "ugt", ("A", "B"), "any", _SIGNED_AB),
    _comb("$uge", "compare", "uge", ("A", "B"), "any", _SIGNED_AB),

    # Shifts: B is an unsigned amount except for `$shift` / `$shiftx`, which
    # read B's sign to choose the direction (out-of-range fills zero).
    _comb("$shl", "shift", "shl", ("A", "B"), "any", _SIGNED_A),
    _comb("$shr", "shift", "shr", ("A", "B"), "any", _SIGNED_A),
    _comb("$sshl", "shift", "sshl", ("A", "B"), "any", _SIGNED_AB),
    _comb("$sshr", "shift", "sshr", ("A", "B"), "any", _SIGNED_AB),
    _comb("$shift", "shift", "shift", ("A", "B"), "any", _SIGNED_AB),
    _comb("$shiftx", "shift", "shiftx", ("A", "B"), "any", _SIGNED_AB),
)}

SEQ_CELLS = frozenset(t for t, s in CELLS.items() if s.kind == "seq")
COMB_CELLS = frozenset(t for t, s in CELLS.items() if s.kind == "comb")
ACCEPTED_CELLS = frozenset(CELLS)

# Metadata cells with no connections and no logic semantics.  Yosys 0.48
# emits `$scopeinfo` hierarchy markers that 0.33 images do not carry (the
# bundled prim pipelines delete them explicitly).  The generic stack ignores
# them wherever they appear instead of requiring a pipeline delete, so a
# plain 0.48 `synth` image lowers exactly like its 0.33 twin (issue #123
# corpus).  They stay out of ACCEPTED_CELLS: they are not logic cells and
# must never be lowered or evaluated.
METADATA_CELLS = frozenset({"$scopeinfo"})


# ---- Yosys memory cells: abstract port bundles (issue #130) -------------
#
# A memory is *not* a two-state logic cell.  We declare its port shape and a
# structural width rule only so the three consumers agree on how to bundle
# the nets; the stored values and their time behaviour are never modelled.
# A read-data port is exposed as an independent abstract input ("blackbox
# output"), so no read-after-write / MEMID-sharing / held-value law exists.

@dataclass(frozen=True)
class MemorySpec:
    """Declarative shape of an abstract Yosys memory cell."""

    type: str
    family: str             # "memrd", "memwr" or "mem"
    ports: tuple[str, ...]  # every connected port, as Yosys names them
    output: str             # read-data output port, "" for write-only cells
    width: str              # key into MEMORY_WIDTH_RULES (structural only)


MEMORY_CELLS: dict[str, MemorySpec] = {spec.type: spec for spec in (
    MemorySpec("$memrd", "memrd", ("ADDR", "CLK", "EN", "DATA"), "DATA", "memrd"),
    MemorySpec("$memrd_v2", "memrd",
               ("ADDR", "CLK", "EN", "ARST", "DATA"), "DATA", "memrd"),
    MemorySpec("$memwr", "memwr", ("ADDR", "CLK", "EN", "DATA"), "", "memwr"),
    MemorySpec("$memwr_v2", "memwr", ("ADDR", "CLK", "EN", "DATA"), "", "memwr"),
    MemorySpec("$mem", "mem",
               ("RD_ADDR", "RD_CLK", "RD_EN", "RD_DATA",
                "WR_ADDR", "WR_CLK", "WR_EN", "WR_DATA"), "RD_DATA", "mem"),
    MemorySpec("$meminit", "mem", (), "", "meminit"),
)}

MEMORY_CELL_TYPES = frozenset(MEMORY_CELLS)
MEMORY_WIDTH_RULES = {
    "memrd": "ADDR == ABITS, DATA == WIDTH, EN/CLK at most one bit",
    "memwr": "ADDR == ABITS, DATA == WIDTH, EN in {0, 1, WIDTH}, CLK one bit",
    "mem": "RD_ADDR/WR_ADDR == ABITS, RD_DATA/WR_DATA == WIDTH",
    "meminit": "no connected data port; INIT contents are not claimed",
}
# A family declaration covers every cell of that shape; "mem" is the broad
# spelling (e.g. [design] memory_blackbox = ["mem"] declares the whole table).
MEMORY_FAMILIES: dict[str, frozenset[str]] = {
    "mem": MEMORY_CELL_TYPES,
    "memrd": frozenset(t for t, s in MEMORY_CELLS.items()
                       if s.family == "memrd"),
    "memwr": frozenset(t for t, s in MEMORY_CELLS.items()
                       if s.family == "memwr"),
}
_MEMORY_NAME = re.compile(r"\$?[A-Za-z_][A-Za-z0-9_]*\Z")
# Memory parameters that are paths / masks / initial contents, not Yosys
# binary literals.  All other memory parameters still go through parse_bin so
# an x/z in ABITS / WIDTH / clock polarity is refused like any other cell.
MEMORY_STRING_PARAMS = frozenset({"MEMID", "PRIORITY_MASK", "INIT"})


def is_memory(cell_type: str) -> bool:
    """True for a Yosys memory cell (abstract, never lowered as logic)."""
    return cell_type in MEMORY_CELLS


def normalize_memory_blackbox(names) -> frozenset[str]:
    """Expand a ``design.memory_blackbox`` declaration to concrete cell types.

    Accepts a family name (``mem`` / ``memrd`` / ``memwr``) or an exact cell
    type.  A leading ``$`` always means one exact type (``$memrd``), while a
    bare ``memrd`` is the family; a bare type with no family (``memrd_v2``)
    is also exact.  Raises ``ValueError`` for a bad declaration so the config
    loader and the emitters refuse it uniformly.
    """
    declared: set[str] = set()
    for name in names:
        if not isinstance(name, str) or not _MEMORY_NAME.fullmatch(name):
            raise ValueError(
                f"memory_blackbox type {name!r} is not a valid identifier")
        exact = name.startswith("$")  # "$memrd" = one cell; "memrd" = family
        key = name.lstrip("$")
        if not exact and key in MEMORY_FAMILIES:
            declared |= set(MEMORY_FAMILIES[key])
        elif "$" + key in MEMORY_CELLS:
            declared.add("$" + key)
        else:
            raise ValueError(
                f"unknown memory cell/family {name!r} in memory_blackbox")
    return frozenset(declared)


def declared_memory_types(names) -> frozenset[str]:
    """Alias used by the inventory to project the declaration into an acceptor."""
    return normalize_memory_blackbox(names)


def memory_disposition(cell_type: str, declared: frozenset[str]) -> str:
    """One decision shared by all three consumers: how to treat a cell type."""
    if cell_type not in MEMORY_CELLS:
        return "not-memory"
    return "abstract" if cell_type in declared else "undeclared"


def memory_refusal(cell_type: str) -> str:
    return (f"unsupported memory cell {cell_type!r}; declare it in "
            "design.memory_blackbox (memory contents are not claimed) or "
            "use external SBY + --sva-evidence (see docs/cell_coverage.md)")


def _binary_param(params: dict, key: str) -> int | None:
    """A Yosys binary parameter as int, or None when absent/malformed."""
    raw = params.get(key)
    if raw is None:
        return None
    if isinstance(raw, bool):
        return int(raw)
    if isinstance(raw, int):
        return raw
    if isinstance(raw, str) and raw and all(ch in "01" for ch in raw):
        return int(raw, 2)
    return None


def memory_width_problem(cell: dict) -> str | None:
    """Structural width check for a declared memory cell, or ``None``.

    This checks only that the connected ports agree with the declared ABITS /
    WIDTH parameters.  It never reads or constrains the *values* on those
    ports: read data stays an abstract input and held-value equivalence is
    explicitly not claimed.
    """
    spec = MEMORY_CELLS.get(cell.get("type", "")) if isinstance(cell, dict) else None
    if spec is None:
        return None
    rule = spec.width
    if rule == "meminit":
        return None
    con = cell.get("connections", {})
    if not isinstance(con, dict):
        con = {}

    def size(port: str) -> int:
        bits = con.get(port, [])
        return len(bits) if isinstance(bits, list) else -1

    params = cell.get("parameters", {})
    if not isinstance(params, dict):
        params = {}
    abits = _binary_param(params, "ABITS")
    width = _binary_param(params, "WIDTH")

    def mismatch(port: str, expected: int, *, optional: bool = False) -> str | None:
        got = size(port)
        if got < 0 or got == 0 and optional:
            return None
        return (f"{spec.type} {port} is {got} bits, expected {expected}"
                if got != expected else None)

    if rule in ("memrd", "memwr"):
        if abits is not None:
            problem = mismatch("ADDR", abits)
            if problem:
                return problem
        if width is not None:
            problem = mismatch("DATA", width)
            if problem:
                return problem
            if rule == "memwr" and size("EN") not in (0, 1, width):
                return f"{spec.type} EN is {size('EN')} bits, expected 0/1/{width}"
        for port in ("CLK", "EN"):
            if rule == "memrd" and size(port) > 1:
                return f"{spec.type} {port} is more than one bit"
        return None
    if rule == "mem":
        for port in ("RD_ADDR", "WR_ADDR"):
            if abits is not None:
                problem = mismatch(port, abits, optional=True)
                if problem:
                    return problem
        for port in ("RD_DATA", "WR_DATA"):
            if width is not None:
                problem = mismatch(port, width, optional=True)
                if problem:
                    return problem
        return None
    raise ValueError(f"unknown memory width rule {rule!r} for {spec.type!r}")


def spec(cell_type: str) -> CellSpec:
    """The declared semantics of ``cell_type`` (KeyError when undeclared)."""
    return CELLS[cell_type]


def is_seq(cell_type: str) -> bool:
    return cell_type in SEQ_CELLS


# ---- width rules ---------------------------------------------------------

def cell_width_problem(cell: dict) -> str | None:
    """Why a declared cell cannot be lowered on width grounds, or ``None``.

    Shared verbatim by the emitter (during validation) and the inventory.  A
    logic type outside :data:`CELLS` has no width contract here: it is refused
    by the cell-set check instead, preserving the fail-closed boundary in one
    place.  Memory types route to :func:`memory_width_problem` (issue #130).
    """
    if not isinstance(cell, dict) or not cell.get("type", "").startswith("$"):
        return None
    ctype = cell["type"]
    # Issue #130: a memory cell has a structural width rule in its own table;
    # it stays fail-closed in the cell-set check until it is declared.
    if ctype in MEMORY_CELLS:
        return memory_width_problem(cell)
    rule = CELLS[ctype].width if ctype in CELLS else "any"
    if rule == "any":
        return None
    con = cell.get("connections", {})
    if not isinstance(con, dict):
        con = {}

    def size(port: str) -> int:
        bits = con.get(port, [])
        return len(bits) if isinstance(bits, list) else -1

    if rule == "truthy-ab":
        for port in ("A", "B"):
            if size(port) < 1:
                return f"{ctype} needs a non-empty {port} operand for truthiness"
        return None
    if rule == "truthy-a":
        return None if size("A") >= 1 else f"{ctype} needs a non-empty A operand"
    if rule == "equal-ab":
        return None if size("A") == size("B") else "operand width mismatch"
    if rule == "mux-onebit":
        return None if size("S") == 1 else "$mux select is not one bit"
    if rule == "pmux-arms":
        width = size("A")
        if width < 1 or size("Y") != width:
            return "$pmux A/Y width mismatch"
        if size("B") != size("S") * width:
            return "$pmux B/S width mismatch"
        return None
    if rule in ("bwmux-equal", "bmux-slices", "demux-slices"):
        # Issue #135.  `$bwmux` is a per-bit mask: A/B/S/Y are all WIDTH bits.
        # `$bmux` / `$demux` are decode/slice duals: one side is WIDTH bits and
        # the other is WIDTH * 2**S_WIDTH bits (S_WIDTH = len(S), possibly 0).
        selects = size("S")
        if selects < 0:
            return f"{ctype} S is not a bit vector"
        if rule == "bwmux-equal":
            width = size("Y")
            if width < 1:
                return "$bwmux needs a non-empty Y"
            for port in ("A", "B", "S"):
                if size(port) != width:
                    return f"$bwmux {port}/Y width mismatch"
            return None
        if rule == "bmux-slices":
            width = size("Y")
            if width < 1:
                return "$bmux needs a non-empty Y"
            if size("A") != width * (1 << selects):
                return "$bmux A/S width mismatch"
            return None
        width = size("A")
        if width < 1:
            return "$demux needs a non-empty A"
        if size("Y") != width * (1 << selects):
            return "$demux A/S width mismatch"
        return None
    raise ValueError(f"unknown width rule {rule!r} for {ctype!r}")


# ---- two-state evaluator kernel -----------------------------------------

def _word(bits: list[int]) -> int:
    return sum((b & 1) << i for i, b in enumerate(bits))


def _bits(value: int, width: int) -> list[int]:
    return [(value >> i) & 1 for i in range(width)]


def _signed(value: int, width: int) -> int:
    return value - (1 << width) if width and value >> (width - 1) & 1 else value


def _extend(bits: list[int], width: int, signed: bool = False) -> list[int]:
    if len(bits) >= width:
        return bits[:width]
    return bits + [bits[-1] if signed and bits else 0] * (width - len(bits))


_BITWISE = {"and": lambda x, y: x & y, "or": lambda x, y: x | y,
            "xor": lambda x, y: x ^ y, "nand": lambda x, y: 1 - (x & y),
            "nor": lambda x, y: 1 - (x | y), "xnor": lambda x, y: 1 - (x ^ y)}
_REDUCTION = {"and": lambda xs: int(all(xs)), "or": lambda xs: int(any(xs)),
              "bool": lambda xs: int(any(xs)),
              "xor": lambda xs: sum(xs) & 1,
              "xnor": lambda xs: 1 - (sum(xs) & 1)}
_COMPARE = {
    "eq": lambda x, y: x == y, "ne": lambda x, y: x != y,
    "lt": lambda x, y: x < y, "le": lambda x, y: x <= y,
    "gt": lambda x, y: x > y, "ge": lambda x, y: x >= y,
    "ult": lambda x, y: x < y, "ule": lambda x, y: x <= y,
    "ugt": lambda x, y: x > y, "uge": lambda x, y: x >= y,
}


def evaluate_comb(spec: CellSpec, *, a: list[int], b: list[int],
                  s: list[int], y_width: int, a_signed: bool,
                  b_signed: bool, a_width: int, b_width: int) -> list[int]:
    """Two-state value of a combinational cell, driven only by ``spec``.

    ``a`` / ``b`` / ``s`` are the connected operand bits; ``*_width`` are the
    Yosys parameters.  This is the representation-independent kernel shared by
    the Python cross-check evaluator.  The emitter renders the same contract
    into Lean separately, which is what crosscheck actually compares.
    """
    if spec.kind != "comb":
        raise ValueError(f"{spec.type} is sequential, not combinational")
    aa, bb = list(a), list(b)
    family, op = spec.family, spec.op
    if family == "bitwise-unary":
        out = [v ^ 1 for v in _extend(aa, y_width, a_signed)]
    elif family == "bitwise":
        width = max(len(aa), len(bb))
        xs = _extend(aa, width, a_signed)
        ys = _extend(bb, width, b_signed)
        fn = _BITWISE[op]
        out = _extend([fn(x, y) for x, y in zip(xs, ys)], y_width)
    elif family == "reduce":
        out = _extend([_REDUCTION[spec.reduction](aa)], y_width)
    elif family == "logic":
        if "A" not in spec.truthy:
            raise ValueError(f"{spec.type}: no declared truthy operand")
        # Verilog truth value: any non-zero bit, for operands of any width.
        at = int(any(aa))
        if op == "not":
            val = 1 - at
        else:
            if "B" not in spec.truthy:
                raise ValueError(f"{spec.type}: no declared truthy B operand")
            bt = int(any(bb))
            val = at & bt if op == "and" else at | bt
        out = _extend([val], y_width)
    elif family == "mux":
        xs = _extend(aa, y_width, a_signed)
        ys = _extend(bb, y_width, b_signed)
        out = [y if s[0] else x for x, y in zip(xs, ys)]
    elif family == "pmux":
        if spec.arms != "ascending-last-wins":
            raise ValueError(f"{spec.type}: unknown pmux arms rule {spec.arms!r}")
        out = _extend(aa, y_width, a_signed)
        for i, sel in enumerate(s):
            arm = _extend(bb[i * y_width:(i + 1) * y_width], y_width, b_signed)
            out = [p if sel else o for o, p in zip(out, arm)]
        out = _extend(out, y_width)
    elif family == "bwmux":
        # Yosys simlib: Y[i] = S[i] ? B[i] : A[i] (a column of 1-bit $muxes).
        # The shared width rule makes A/B/S/Y all y_width bits.
        aa = _extend(aa, y_width)
        bb = _extend(bb, y_width)
        ss = _extend(list(s), y_width)
        out = [b if sel else a for a, b, sel in zip(aa, bb, ss)]
    elif family == "bmux":
        # Binary-decoded slice: Y = A[index*WIDTH +: WIDTH], index = unsigned S.
        index = _word(list(s))
        out = _extend(aa[index * y_width:(index + 1) * y_width], y_width)
    elif family == "demux":
        # Decode inverse: slice `index` of Y gets A, all other slices are 0.
        index = _word(list(s))
        width = len(aa)
        out = [0] * y_width
        if 0 <= index < (1 << len(s)):
            out[index * width:(index + 1) * width] = aa[:width]
    elif family == "arith":
        width = max(a_width, y_width) if op == "neg" else max(a_width, b_width, y_width)
        av = _word(_extend(aa, width, a_signed))
        bv = _word(_extend(bb, width, b_signed))
        val = {"add": av + bv, "sub": av - bv, "mul": av * bv,
               "neg": -av}[op]
        out = _bits(val & ((1 << y_width) - 1), y_width)
    elif family == "compare":
        width = max(a_width, b_width)
        av = _extend(aa, width, a_signed)
        bv = _extend(bb, width, b_signed)
        if a_signed and b_signed:
            x, y = _signed(_word(av), width), _signed(_word(bv), width)
        else:
            x, y = _word(av), _word(bv)
        out = _extend([int(_COMPARE[op](x, y))], y_width)
    elif family == "shift":
        width = max(a_width, y_width)
        av = _word(_extend(aa, width, a_signed))
        amount_bits = _extend(bb, max(b_width, len(bb)), b_signed)
        amount = _word(amount_bits)
        negative = bool(b_signed and amount_bits and amount_bits[-1])
        if op in ("shift", "shiftx"):
            amt = (1 << b_width) - amount if negative else amount
            val = (av << amt) if negative else (av >> amt)
            if op == "shiftx" and not negative and amt >= width:
                val = 0
        elif op in ("shl", "sshl"):
            val = av << amount
        elif op == "shr":
            val = av >> amount
        else:
            val = (_signed(av, width) >> amount) & ((1 << y_width) - 1)
        out = _bits(val & ((1 << y_width) - 1), y_width)
    else:
        raise ValueError(f"no Python rule for family {family!r} ({spec.type})")
    if len(out) != y_width:
        raise ValueError(f"{spec.type}: produced {len(out)} bits for {y_width} Y bits")
    return out
