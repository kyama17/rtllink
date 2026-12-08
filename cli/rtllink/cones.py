"""Pure-Python cone inventory for the pinned ``prim_arbiter_ppc`` images.

``PpcLargeImage`` already stores every net bit as a symbolic expression tree
(:meth:`~rtllink.emit_lean.PpcLargeImage.bit_ast` /
:meth:`~rtllink.emit_lean.PpcLargeImage.cell_ast`) terminated by atoms.  This
module walks those trees from the register ``D`` bits and the output port bits,
collecting the reachable atoms and dependent cells.  It only reads the pinned
JSON: no Lean is emitted, no existing file is written, and the emitter's own
entry points are left byte-for-byte unchanged.

The expensive exhaustive ``_verify`` (millions of bit checks) is irrelevant to
a structural inventory, so :class:`_InventoryImage` keeps the constructor's
SHA/census/port/producer pins but replaces that step with a cheap AST build.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from dataclasses import dataclass, replace
from pathlib import Path

from .emit_lean import PORT_CLASSES, PpcLargeImage, split_atoms

#: Atom kinds produced by ``PpcLargeImage.bit_ast``.
ATOM_KINDS = frozenset({"const", "mask", "req", "ready", "data"})

#: Helper-only atom kind: the quantised ``gen_normal_case.arb_req`` word.
HELPER_KIND = "arb_req"
STAGE_ATOM_KINDS = ATOM_KINDS | {HELPER_KIND}

#: Pinned helper boundary, keyed by image key.  N4 is intentionally absent so
#: its raw inventory stays byte-for-byte backward compatible.
HELPER_WORDS = {"n8_edp0_dw32": "gen_normal_case.arb_req"}

#: Stable lemma ids for the four manual N8 cones.  All four now exist in
#: ``PrimArbiterPpcN8Helpers.lean`` (issue #2 PR3): the two winner lemmas are
#: unchanged and the mask/backpressure ids were given their 256-case bodies.
HELPER_LEMMAS = {
    "mask_next": "n8_arb_req_mask_top",
    "gnt_o": "n8_arb_winner_onehot0",
    "idx_gnt": "n8_arb_winner_idx_gnt",
    "backpressure": "n8_arb_req_idx_lock",
}

#: Manual ``PrimArbiterPpcN8*`` theorem -> inventory cone name.
MANUAL_CONES = {
    "Mask": "mask_next",
    "Gnt": "gnt_o",
    "IdxGnt": "idx_gnt",
    "Backpressure": "backpressure",
}

#: Observables that must stay control-only.  ``data_o`` is the sole data cone
#: (at EDP=1 it legitimately carries data atoms selected by control atoms).
CONTROL_CONES = ("mask_next", "gnt_o", "idx_o", "valid_o", "idx_gnt",
                 "backpressure")


@dataclass(frozen=True)
class Cone:
    """One word-level observable and everything its AST depends on.

    ``roots`` are the canonical (tuple-normalised) ASTs of the observed bits;
    ``atoms`` is the sorted set of terminal ``(kind, index...)`` atoms;
    ``cells`` is the set of Yosys cells on the paths to those atoms.  The
    two-stage cones (``idx_gnt``, ``backpressure``) list the roots of both
    stages and the union of their atoms/cells.
    """

    name: str
    kind: str                 # "reg" | "output"
    roots: tuple              # canonical AST per observed bit, in bit order
    atoms: tuple              # sorted (kind, index...) tuples
    cells: frozenset[str]     # dependent cell names
    width: int                # observed word width in bits

    # Additive helper view.  ``roots``/``atoms``/``cases`` stay raw; these
    # fields only record the 8-bit helper boundary and what link side owns.
    stage_atoms: tuple = ()           # ("arb_req", i) atoms inside the helper
    link_atoms: tuple = ()            # non-const atoms still owned by the link
    stage_cases: int | None = None    # 2 ** len(stage_atoms)
    helper_lemma: str | None = None   # pinned lemma id, None for raw cones

    # Port-level control/data view (issue #2).  Derived from ``atoms``; the
    # raw fields above are never rewritten.
    control_atoms: tuple = ()
    data_atoms: tuple = ()

    def __post_init__(self) -> None:
        # The legacy 7-argument constructor keeps the raw table: no helper is
        # involved, so the stage view equals the raw one.
        if self.stage_cases is None and self.helper_lemma is None:
            object.__setattr__(self, "stage_atoms", self.atoms)
            object.__setattr__(self, "stage_cases", self.cases)
        control, data = split_atoms(self.atoms)
        object.__setattr__(self, "control_atoms", control)
        object.__setattr__(self, "data_atoms", data)

    @property
    def atom_width(self) -> int:
        """Number of non-constant input bits (the raw input-space exponent)."""
        return sum(1 for atom in self.atoms if atom[0] != "const")

    @property
    def cases(self) -> int:
        """Raw input-space size, ``2 ** atom_width``."""
        return 1 << self.atom_width


class _InventoryImage(PpcLargeImage):
    """A pinned image without the emitter's exhaustive verification.

    ``PpcLargeImage.__init__`` still checks the JSON SHA-256, cell census,
    parameters, ports, net names and producers; only the 19,922,944-bit
    concrete cross-check is skipped.  Building the AST of every register D and
    output bit is enough to reject undriven bits, cycles, x/z constants and
    unsupported cells before any cone is reported.
    """

    def _verify(self) -> None:  # noqa: D102 - deliberately structural only
        bits: list = []
        for cell in self.cells.values():
            if cell["type"] in ("$adff", "$dff"):
                bits.extend(cell["connections"]["D"])
        for entry in self.ports.values():
            if entry["direction"] == "output":
                bits.extend(entry["bits"])
        for bit in bits:
            self.bit_ast(bit, frozenset())


def _canon(expr):
    """Normalise nested AST lists to tuples (hashable and JSON-serialisable)."""
    if isinstance(expr, (list, tuple)):
        return tuple(_canon(item) for item in expr)
    return expr


def _atom_key(atom):
    return (atom[0], tuple(atom[1:]))


def _atoms_in(expr, acc: set, kinds=frozenset(ATOM_KINDS)) -> None:
    if not isinstance(expr, (list, tuple)):
        return
    # A bare list is a sequence of sub-expressions (e.g. `$reduce_or`'s A
    # bus); only a tuple whose head is a known kind is an expression node.
    # The helper kind is opt-in via ``kinds`` and never enters raw ``atoms``.
    if isinstance(expr, tuple) and expr and expr[0] in kinds:
        acc.add(expr)
        return
    for sub in expr:
        _atoms_in(sub, acc, kinds)


def _helper_mapping(img, key: str) -> dict | None:
    """Map each bit AST of the pinned helper word to a ``("arb_req", i)`` atom.

    The word is a bit of the pinned netlist, not a new input: its ASTs are
    distinct canonical trees and ``bit_ast`` memoises them at cell level, so
    the projection stays linear.  Keys without a pinned word return ``None``.
    """
    word = HELPER_WORDS.get(key)
    if word is None:
        return None
    bits = img.netnames[word]["bits"]
    if img.n != 8 or len(bits) != 8 or len(bits) != img.n:
        raise ValueError(f"{word}: expected 8 helper bits, got {len(bits)}")
    asts = tuple(_canon(img.bit_ast(bit, frozenset())) for bit in bits)
    if len(set(asts)) != len(asts):
        raise ValueError(f"{word}: helper bit ASTs are not distinct")
    return {ast: (HELPER_KIND, i) for i, ast in enumerate(asts)}


def _project(expr, mapping: dict):
    """Replace exact helper-word subtrees, without descending into them."""
    if isinstance(expr, tuple) and expr in mapping:
        return mapping[expr]
    if isinstance(expr, (list, tuple)):
        return tuple(_project(sub, mapping) for sub in expr)
    return expr


def _cells_for_bits(img, bits) -> frozenset[str]:
    """Walk the producer graph from ``bits`` back to input/reg/const atoms."""
    seen: set[str] = set()
    stack = list(bits)
    while stack:
        bit = stack.pop()
        if isinstance(bit, str):          # constant 0/1
            continue
        prod = img.producers.get(bit)
        if prod is None or prod[0] != "cell":
            continue                      # input port or register Q: stop
        name = prod[1]
        if name in seen:
            continue
        seen.add(name)
        conns = img.cells[name]["connections"]
        for key in ("A", "B", "S"):       # the accepted control cells' inputs
            stack.extend(conns.get(key, []))
    return frozenset(seen)


def _cone(img, name: str, kind: str, bits, *, roots=(),
          role: str = "any") -> Cone:
    asts = tuple(_canon(img.bit_ast(bit, frozenset(), role=role)) for bit in bits)
    atoms: set = set()
    for ast in asts:
        _atoms_in(ast, atoms)
    return Cone(
        name=name,
        kind=kind,
        roots=tuple(roots) + asts if roots else asts,
        atoms=tuple(sorted(atoms, key=_atom_key)),
        cells=_cells_for_bits(img, bits),
        width=len(bits),
    )


def _compose(img, name: str, kind: str, first: Cone, second: Cone,
             *, width_from: Cone) -> Cone:
    """Concatenate two stage cones (e.g. index observed after a register step)."""
    atoms = tuple(sorted(set(first.atoms) | set(second.atoms), key=_atom_key))
    return Cone(
        name=name,
        kind=kind,
        roots=first.roots + second.roots,
        atoms=atoms,
        cells=frozenset(first.cells | second.cells),
        width=width_from.width,
    )


def _with_helper(cone: Cone, mapping: dict) -> Cone:
    """Annotate a manual cone with its 8-bit helper boundary.

    Only the additive fields change: the raw ``roots``/``atoms``/``cases``
    table is preserved.  The projection is applied once to the (possibly
    composed) roots and the resulting atoms are partitioned into helper-stage
    atoms, link atoms and constants.
    """
    lemma = HELPER_LEMMAS.get(cone.name)
    if lemma is None:
        return cone
    projected_acc: set = set()
    for root in cone.roots:
        _atoms_in(_project(root, mapping), projected_acc, STAGE_ATOM_KINDS)
    stage = tuple(sorted((a for a in projected_acc if a[0] == HELPER_KIND),
                         key=_atom_key))
    link = tuple(sorted((a for a in projected_acc
                         if a[0] not in (HELPER_KIND, "const")), key=_atom_key))
    const = {a for a in projected_acc if a[0] == "const"}
    if set(stage) & set(link) or set(stage) & const or set(link) & const:
        raise ValueError(f"{cone.name}: helper/link/const atoms overlap")
    if set(stage) | set(link) | const != projected_acc:
        raise ValueError(f"{cone.name}: helper/link/const atoms are not a partition")
    if set(stage) != set(mapping.values()):
        raise ValueError(f"{cone.name}: helper word is not fully projected")
    return replace(cone, stage_atoms=stage, link_atoms=link,
                   stage_cases=1 << len(stage), helper_lemma=lemma)


def _cone_dict(cone: Cone) -> dict:
    return {
        "name": cone.name,
        "kind": cone.kind,
        "width": cone.width,
        "roots": cone.roots,
        "atoms": cone.atoms,
        "cells": tuple(sorted(cone.cells)),
        "atom_width": cone.atom_width,
        "cases": cone.cases,
        "stage_atoms": cone.stage_atoms,
        "link_atoms": cone.link_atoms,
        "stage_cases": cone.stage_cases,
        "helper_lemma": cone.helper_lemma,
        "control_atoms": cone.control_atoms,
        "data_atoms": cone.data_atoms,
    }


def bv_decide_plan(cones, *, copies: int = 2) -> dict:
    """Pure issue #63 proof plan: split control/data atoms, then copies.

    Each ``(cone, role, copy)`` entry becomes one fixed-width ``bv_decide``
    obligation.  The plan never emits Lean, runs a solver or touches an image:
    it makes the strategy reproducible from any cone table (including the small
    test fixture) and records why the input space shrank.  ``atom_width`` is the
    number of atoms left in that obligation, so ``2 ** atom_width`` is what a
    kernel-checked SAT/LRAT proof replaces for that copy.
    """
    if isinstance(copies, bool) or not isinstance(copies, int) or copies < 1:
        raise ValueError(f"copies must be a positive integer, got {copies!r}")
    obligations: list[dict] = []
    for cone in cones:
        if not isinstance(cone, Cone):
            raise ValueError("bv_decide_plan expects Cone entries")
        for role, atoms in (("control", cone.control_atoms),
                            ("data", cone.data_atoms)):
            for index in range(copies):
                group = atoms[index::copies]
                if not group:
                    continue
                name = re.sub(r"[^A-Za-z0-9_]+", "_", cone.name)
                obligations.append({
                    "name": f"bvdecide_{name}_{role}_copy{index}",
                    "cone": cone.name,
                    "role": role,
                    "copy": index,
                    "atom_width": len(group),
                    "atoms": [list(atom) if isinstance(atom, (list, tuple))
                              else atom for atom in group],
                })
    return {
        "backend": "bv_decide",
        "certificate": "SAT+LRAT",
        "control_data_split": True,
        "copy_split": copies > 1,
        "cone_bv_decide": True,
        "copies": copies,
        "obligations": obligations,
    }


def cone_inventory(json_path, *, key: str = "n8_edp0_dw32") -> dict:
    """Collect the word-level cones of a pinned ``prim_arbiter_ppc`` image.

    Returns a JSON-serialisable ``dict`` with the image pins and a ``cones``
    list.  Base cones are one per register (``D`` bus) and per output port;
    the two-stage ``idx_gnt`` and ``backpressure`` cones correspond to the
    manual N8 link theorems.  The same JSON always yields the same table.
    """
    path = Path(json_path)
    img = _InventoryImage(key, path)
    mapping = _helper_mapping(img, key)
    cones: list[Cone] = []
    for name, cell in sorted(img.cells.items()):
        if cell["type"] in ("$adff", "$dff"):
            cones.append(_cone(img, "mask_next", "reg",
                               cell["connections"]["D"], role="control"))
    for port in sorted(img.ports):
        entry = img.ports[port]
        if entry["direction"] == "output":
            # Only `data_o` may read a data port; the other outputs and every
            # register D bit are built in control-only mode.
            role = "any" if port == "data_o" else "control"
            cones.append(_cone(img, port, "output", entry["bits"], role=role))

    base = {cone.name: cone for cone in cones}
    reg = base["mask_next"]
    gnt = base["gnt_o"]
    idx = base["idx_o"]
    extra = [
        _compose(img, "idx_gnt", "output", idx, gnt, width_from=gnt),
        _compose(img, "backpressure", "output", reg, idx, width_from=idx),
    ]
    cones.extend(extra)
    if mapping is not None:
        cones = [_with_helper(cone, mapping) for cone in cones]
    for cone in cones:
        if cone.name in CONTROL_CONES and cone.data_atoms:
            raise ValueError(f"{cone.name}: control cone reads data atoms "
                             f"{cone.data_atoms}")
    helper_word = HELPER_WORDS.get(key)
    return {
        "key": key,
        "json": str(path),
        "sha256": img.sha256,
        "n": img.n,
        "cells": len(img.cells),
        "manual_cones": dict(MANUAL_CONES),
        "control_cones": list(CONTROL_CONES),
        "port_classes": dict(sorted(PORT_CLASSES.items())),
        "helper_word": helper_word,
        "helper_width": img.n if helper_word is not None else None,
        "cones": [_cone_dict(cone) for cone in cones],
    }


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--json", required=True, type=Path,
                        help="path to the pinned Yosys JSON netlist")
    parser.add_argument("--key", default="n8_edp0_dw32",
                        help="pinned image key (default: n8_edp0_dw32)")
    args = parser.parse_args(argv)
    try:
        result = cone_inventory(args.json, key=args.key)
    except Exception as exc:  # Refusal and JSON/path errors: CLI exit 2
        print(f"rtllink.cones: {exc}", file=sys.stderr)
        return 2
    json.dump(result, sys.stdout, sort_keys=True, separators=(",", ":"))
    sys.stdout.write("\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
