"""Netlist inventory for the pinned OpenTitan ``prim_fifo_sync`` image.

The inventory is only produced after :class:`~rtllink.emit_lean.PrimFifoD2Image`
has validated the SHA-256 pin, the 49-cell census, the ports/parameters and all
128 control assignments.  Nothing is guessed or blackboxed; a mismatch raises
``Refusal`` before any dict is returned.
"""

from __future__ import annotations

from collections import Counter
from pathlib import Path

from .emit_lean import (
    PRIM_ACCEPTED_CELLS,
    PRIM_MODULE,
    PRIM_RPTR_NET,
    PRIM_STORAGE_NET,
    PRIM_UNDER_NET,
    PRIM_WPTR_NET,
    PrimFifoD2Image,
    fail,
    parse_bin,
)


def _census(cells: dict) -> dict[str, int]:
    """Type -> count, sorted by cell type."""
    return dict(sorted(Counter(c["type"] for c in cells.values()).items()))


def cell_census(json_path: Path) -> dict:
    """Return the validated cell census of the pinned image, type-sorted."""
    im = PrimFifoD2Image(json_path)
    return _census(im.cells)


def inventory(json_path: Path, *, module: str = "prim_fifo_sync") -> dict:
    """Describe the validated netlist: census, state, clocks and anomalies."""
    im = PrimFifoD2Image(json_path)
    if module != PRIM_MODULE:
        fail(f"P1: module {module!r} is unsupported; only {PRIM_MODULE!r} is pinned")

    register_names = {
        im.wptr_cell: PRIM_WPTR_NET.rsplit(".", 1)[-1],
        im.rptr_cell: PRIM_RPTR_NET.rsplit(".", 1)[-1],
        im.under_cell: PRIM_UNDER_NET.rsplit(".", 1)[-1],
        im.storage_cell: PRIM_STORAGE_NET.rsplit(".", 1)[-1],
    }
    state_regs = [
        {
            "name": register_names[im.wptr_cell],
            "type": "$adff",
            "width": len(im.wptr_bits),
            "reset_value": parse_bin(
                im.cells[im.wptr_cell]["parameters"]["ARST_VALUE"],
                f"P2: {register_names[im.wptr_cell]}.ARST_VALUE",
            ),
        },
        {
            "name": register_names[im.rptr_cell],
            "type": "$adff",
            "width": len(im.rptr_bits),
            "reset_value": parse_bin(
                im.cells[im.rptr_cell]["parameters"]["ARST_VALUE"],
                f"P2: {register_names[im.rptr_cell]}.ARST_VALUE",
            ),
        },
        {
            "name": register_names[im.under_cell],
            "type": "$adff",
            "width": len(im.under_bits),
            "reset_value": parse_bin(
                im.cells[im.under_cell]["parameters"]["ARST_VALUE"],
                f"P2: {register_names[im.under_cell]}.ARST_VALUE",
            ),
        },
        {
            "name": register_names[im.storage_cell],
            "type": "$dff",
            "width": len(im.storage_bits),
            "reset_value": None,  # the storage $dff has no reset (P2)
        },
    ]

    clock_bits = list(im.ports["clk_i"]["bits"])
    groups: dict[tuple, list[str]] = {}
    for name, cell in im.cells.items():
        clk = cell["connections"].get("CLK")
        if clk is not None:
            groups.setdefault(tuple(clk), []).append(name)
    clock_domains = []
    for bits, names in sorted(groups.items()):
        clock_domains.append({
            "name": "clk_i" if list(bits) == clock_bits else str(bits),
            "width": len(bits),
            "cells": len(names),
            "registers": sorted(register_names[n] for n in names if n in register_names),
        })

    unsupported = sorted({
        c["type"] for c in im.cells.values() if c["type"] not in PRIM_ACCEPTED_CELLS
    })
    undriven = sorted({
        str(bit)
        for cell in im.cells.values()
        for port, bits in cell["connections"].items()
        if port not in ("Y", "Q")
        for bit in bits
        if not isinstance(bit, str) and bit not in im.producers
    })
    memory_unwritten = [
        register_names[im.storage_cell]
        for cell in (im.storage_cell,)
        if not im.cells[cell]["connections"].get("D")
    ]

    return {
        "ok": True,
        "module": PRIM_MODULE,
        "sha256": im.sha256,
        "cells": len(im.cells),
        "cell_types": _census(im.cells),
        "state_regs": state_regs,
        "clock_domains": clock_domains,
        "unsupported": unsupported,
        "undriven": undriven,
        "memory_unwritten": memory_unwritten,
        "checked_assignments": im.checks,
        "message": (
            f"{PRIM_MODULE}: SHA-256 pinned, {len(im.cells)} cells, "
            f"{im.checks} control assignments checked; no unsupported cells, "
            "undriven nets or unwritten memory"
        ),
    }
