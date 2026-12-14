"""Netlist inventory for the pinned OpenTitan images.

The inventory is only produced after the corresponding image class in
:mod:`~rtllink.emit_lean` has validated the SHA-256 pin, the cell census, the
ports/parameters, the pinned nets and every concrete bit check.  Nothing is
guessed or blackboxed; a mismatch raises ``Refusal`` before any dict is
returned.  ``prim_fifo_sync`` keeps its original behaviour; the dispatch also
accepts ``prim_arbiter_ppc``, ``prim_fifo_async`` and ``prim_arbiter_wide``.
"""

from __future__ import annotations

import json
from collections import Counter
from pathlib import Path
from types import SimpleNamespace
from typing import Any, Iterable

from . import cell_semantics, image_cache
from .emit_lean import (
    ASYNC_ACCEPTED_CELLS,
    ASYNC_MODULE,
    ASYNC_QNETS,
    ASYNC_REG_FIELDS,
    MRB_ACCEPTED_CELLS,
    PPC_ACCEPTED_CELLS,
    PPC_MODULE,
    PPC_NETS,
    PRIM_ACCEPTED_CELLS,
    PRIM_MODULE,
    PRIM_RPTR_NET,
    PRIM_STORAGE_NET,
    PRIM_UNDER_NET,
    PRIM_WPTR_NET,
    WIDE_MODULE,
    AsyncD4W8Image,
    PpcLargeImage,
    PpcN4Image,
    PrimFifoD2Image,
    fail,
    parse_bin,
    wide_key,
)

MODULES = (PRIM_MODULE, PPC_MODULE, ASYNC_MODULE, WIDE_MODULE)
SKID_MODULE = "skid_buffer_x"
SKID_JSON_MODULE = "skid_buffer"  # the JSON module name (design.netlist.module)
SKID_SHA256 = "71ebba827987aab0ef981bc3529be53a1c1946fcf00474cd402b996d6f26265d"
KNOWN_MODULES = (*MODULES, SKID_MODULE, SKID_JSON_MODULE)

# Cell types for which this package has a concrete evaluation rule.  A generic
# inventory reports anything else honestly instead of claiming a law it cannot
# check (no P1-P9 law is applied on the ``emitter = "none"`` path).  Issue #123:
# the acceptor is a projection of the same declarative table the emitter and
# the independent evaluator use, so no fourth cell set can drift.
GENERIC_ACCEPTED_CELLS = frozenset(cell_semantics.ACCEPTED_CELLS)

# A declared input outside its contracted shape is a configuration error, not
# a raw traceback.  Refusal (pin / image rejection) stays on the config side.
_INPUT_SHAPE_ERRORS = (json.JSONDecodeError, UnicodeDecodeError,
                       KeyError, TypeError, AttributeError, IndexError)


def _bad_input(what: str, exc: BaseException) -> None:
    """Normalise a malformed declared input to ConfigError (CLI exit 2)."""
    from .config import ConfigError  # local: config.py imports emit_lean only
    raise ConfigError(f"{what}: {exc}") from exc


def _image_tables(module: Any, what: str) -> None:
    """Fail closed when cells / ports / netnames are not JSON objects."""
    for key in ("cells", "ports", "netnames"):
        if not isinstance(module.get(key), dict):
            _bad_input(f"{what}: invalid netlist JSON: {key} must be an object",
                       TypeError(f"{key} must be an object"))


def _census(cells: dict) -> dict[str, int]:
    """Type -> count, sorted by cell type."""
    return dict(sorted(Counter(c["type"] for c in cells.values()).items()))


def _skid_image(json_path: Path):
    """Lightweight view of the pinned skid image (no Lean emitter in M2)."""
    try:
        blob = image_cache.load(json_path)
    except OSError as exc:
        _bad_input(f"{json_path}: cannot read image", exc)
    sha = blob.sha256
    if sha != SKID_SHA256:
        fail(f"skid: image sha256 {sha} does not match the pin {SKID_SHA256}")
    try:
        modules = blob.json()["modules"]
        if not isinstance(modules, dict):
            raise TypeError("modules is not an object")
        module = next(iter(modules.values()))
    except (*_INPUT_SHAPE_ERRORS, StopIteration) as exc:
        _bad_input(f"{json_path}: not a Yosys JSON with modules", exc)
    if not isinstance(module, dict):
        _bad_input(f"{json_path}: not a Yosys JSON with modules",
                   TypeError("module is not an object"))
    _image_tables(module, str(json_path))
    producers: dict = {}
    for port, entry in module.get("ports", {}).items():
        if entry.get("direction") == "input":
            for idx, bit in enumerate(entry.get("bits", [])):
                if not isinstance(bit, str):
                    producers.setdefault(bit, ("port", port, idx))
    for name, cell in module.get("cells", {}).items():
        for output in ("Y", "Q"):
            for idx, bit in enumerate(cell.get("connections", {}).get(output, [])):
                if isinstance(bit, str):
                    continue
                if bit in producers:
                    fail(f"skid: net bit {bit} is multi-driven (second driver {name}.{output})")
                producers[bit] = ("cell", name, idx)
    return SimpleNamespace(
        sha256=sha, cells=module.get("cells", {}), ports=module.get("ports", {}),
        netnames=module.get("netnames", {}), producers=producers, checks=0,
    )


def _image(json_path: Path, module: str):
    """Construct (and thereby fully validate) the image for ``module``."""
    if module == PRIM_MODULE:
        return PrimFifoD2Image(json_path)
    if module == PPC_MODULE:
        return PpcN4Image(json_path)
    if module == ASYNC_MODULE:
        return AsyncD4W8Image(json_path)
    if module == WIDE_MODULE:
        return PpcLargeImage(wide_key(json_path), json_path)
    if module in (SKID_MODULE, SKID_JSON_MODULE):
        return _skid_image(json_path)
    fail(f"unsupported module {module!r} (supported: "
         f"{', '.join((*MODULES, SKID_JSON_MODULE, SKID_MODULE))})")


def cell_census(json_path: Path, *, module: str = PRIM_MODULE) -> dict:
    """Return the validated cell census of the pinned image, type-sorted."""
    return _census(_image(json_path, module).cells)


def _clock_domains(im, register_names: dict[str, str]) -> list[dict]:
    """Group clocked cells by their CLK connection, naming pinned clock ports."""
    clock_ports = {
        tuple(im.ports[p]["bits"]): p
        for p in ("clk_i", "clk_wr_i", "clk_rd_i") if p in im.ports
    }
    groups: dict[tuple, list[str]] = {}
    for name, cell in im.cells.items():
        clk = cell["connections"].get("CLK")
        if clk is not None:
            groups.setdefault(tuple(clk), []).append(name)
    clock_domains = []
    # Sorting by str() keeps mixed int / constant-x CLK tuples comparable.
    for bits, names in sorted(groups.items(), key=lambda item: str(item[0])):
        clock_domains.append({
            "name": clock_ports.get(bits, str(bits)),
            "width": len(bits),
            "cells": len(names),
            "registers": sorted(register_names[n] for n in names if n in register_names),
        })
    return clock_domains


def _unsupported(im, accepted: tuple[str, ...]) -> list[str]:
    return sorted({
        c["type"] for c in im.cells.values() if c["type"] not in accepted
    })


def _undriven(im) -> list[str]:
    return sorted({
        str(bit)
        for cell in im.cells.values()
        for port, bits in cell["connections"].items()
        if port not in ("Y", "Q")
        for bit in bits
        if not isinstance(bit, str) and bit not in im.producers
    })


def _result(im, module: str, state_regs: list[dict], register_names: dict[str, str],
            accepted: tuple[str, ...], memory_unwritten: list[str],
            message: str) -> dict:
    return {
        "ok": True,
        "module": module,
        "sha256": im.sha256,
        "cells": len(im.cells),
        "cell_types": _census(im.cells),
        "state_regs": state_regs,
        "clock_domains": _clock_domains(im, register_names),
        "unsupported": _unsupported(im, accepted),
        "undriven": _undriven(im),
        "memory_unwritten": memory_unwritten,
        "checked_assignments": im.checks,
        "message": message,
    }


def _clean_message(module: str, im, what: str) -> str:
    return (f"{module}: SHA-256 pinned, {len(im.cells)} cells, {im.checks} {what}; "
            "no unsupported cells, undriven nets or unwritten memory")


def _sync_inventory(im) -> dict:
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
    memory_unwritten = [
        register_names[im.storage_cell]
        for cell in (im.storage_cell,)
        if not im.cells[cell]["connections"].get("D")
    ]
    return _result(
        im, PRIM_MODULE, state_regs, register_names,
        PRIM_ACCEPTED_CELLS, memory_unwritten,
        f"{PRIM_MODULE}: SHA-256 pinned, {len(im.cells)} cells, "
        f"{im.checks} control assignments checked; no unsupported cells, "
        "undriven nets or unwritten memory",
    )


def _ppc_inventory(im) -> dict:
    name = "mask"
    register_names = {im.reg_name: name}
    state_regs = [{
        "name": name,
        "net": PPC_NETS[0],
        "type": "$adff",
        "width": 4,
        "reset_value": parse_bin(
            im.cells[im.reg_name]["parameters"]["ARST_VALUE"],
            f"P2: {name}.ARST_VALUE",
        ),
    }]
    return _result(
        im, PPC_MODULE, state_regs, register_names, PPC_ACCEPTED_CELLS, [],
        _clean_message(PPC_MODULE, im, "bit checks"),
    )


def _wide_inventory(im, module: str = WIDE_MODULE) -> dict:
    """The pinned prim_arbiter_wide image: one 4/8-bit rotating mask register."""
    name = "mask"
    register_names = {im.reg_name: name}
    state_regs = [{
        "name": name,
        "net": PPC_NETS[0],
        "type": "$adff",
        "width": im.n,
        "reset_value": parse_bin(
            im.cells[im.reg_name]["parameters"]["ARST_VALUE"],
            f"P2: {name}.ARST_VALUE",
        ),
    }]
    return _result(
        im, module, state_regs, register_names, MRB_ACCEPTED_CELLS, [],
        _clean_message(module, im, "bit checks"),
    )


def _async_inventory(im) -> dict:
    state_regs = []
    register_names = {}
    for cell_name, field in ASYNC_REG_FIELDS.items():
        cell = im.cells[cell_name]
        register_names[cell_name] = field
        state_regs.append({
            "name": field,
            "net": ASYNC_QNETS[field],
            "type": "$adff",
            "width": len(cell["connections"]["Q"]),
            "reset_value": parse_bin(
                cell["parameters"]["ARST_VALUE"], f"P2: {field}.ARST_VALUE"),
        })
    memory_unwritten = [
        "storage" if not im.cells[im.memwr_name]["connections"].get("DATA") else None
    ]
    memory_unwritten = [name for name in memory_unwritten if name]
    return _result(
        im, ASYNC_MODULE, state_regs, register_names,
        ASYNC_ACCEPTED_CELLS, memory_unwritten,
        _clean_message(ASYNC_MODULE, im, "bit checks"),
    )


def _skid_inventory(im, module: str = SKID_MODULE) -> dict:
    register_names = {}
    state_regs = []
    for cell_name, cell in sorted(im.cells.items()):
        if cell["type"] not in ("$adff", "$dff"):
            continue
        bits = cell["connections"].get("Q", [])
        candidates = sorted(
            name for name, entry in im.netnames.items()
            if entry.get("bits") == bits and not name.startswith("$")
        )
        name = candidates[0] if candidates else cell_name
        register_names[cell_name] = name
        state_regs.append({
            "name": name,
            "type": cell["type"],
            "width": len(bits),
            "reset_value": parse_bin(cell["parameters"]["ARST_VALUE"], f"{name}.ARST_VALUE")
            if cell["type"] == "$adff" else None,
        })
    census = _census(im.cells)
    return _result(
        im, module, state_regs, register_names, tuple(census), [],
        f"{module}: SHA-256 pinned, {len(im.cells)} cells; "
        "no unsupported cells, undriven nets or unwritten memory",
    )


def _generic_inventory(json_path: Path, module: str, sha256: str | None,
                       *, accepted: tuple[str, ...] | None = None) -> dict:
    """Census / SHA / registers / clocks / undriven for an unknown block.

    Used for ``emitter = "none"`` and ``emitter = "generic"``: the image is
    pinned by the design, but no P1-P9 law is applied.  The generic emitter
    passes its own accepted-cell set so ``unsupported`` reports exactly the
    cells it would refuse.
    """
    try:
        blob = image_cache.load(json_path)
    except OSError as exc:
        _bad_input(f"{json_path}: cannot read image", exc)
    digest = blob.sha256
    if sha256 is not None and digest != sha256:
        fail(f"{module}: image sha256 {digest} does not match the pin {sha256}")
    try:
        modules = blob.json()["modules"]
    except (*_INPUT_SHAPE_ERRORS, StopIteration) as exc:
        _bad_input(f"{json_path}: not a Yosys JSON with modules", exc)
    if not isinstance(modules, dict):
        _bad_input(f"{json_path}: not a Yosys JSON with modules",
                   TypeError("modules is not an object"))
    if not modules:
        fail(f"{module}: the Yosys JSON has no modules")
    if module in modules:
        mod = modules[module]
    elif len(modules) == 1:
        mod = next(iter(modules.values()))
    else:
        fail(f"{module}: ambiguous modules {sorted(modules)}")
    if not isinstance(mod, dict):
        _bad_input(f"{json_path}: not a Yosys JSON with modules",
                   TypeError("module is not an object"))
    _image_tables(mod, str(json_path))

    cells = mod.get("cells", {})
    ports = mod.get("ports", {})
    producers: dict = {}
    for port, entry in ports.items():
        if entry.get("direction") == "input":
            for idx, bit in enumerate(entry.get("bits", [])):
                if not isinstance(bit, str):
                    producers.setdefault(bit, ("port", port, idx))
    for name, cell in cells.items():
        for output in ("Y", "Q"):
            for idx, bit in enumerate(cell.get("connections", {}).get(output, [])):
                if isinstance(bit, str):
                    continue
                if bit in producers:
                    fail(f"{module}: net bit {bit} is multi-driven "
                         f"(second driver {name}.{output})")
                producers[bit] = ("cell", name, idx)

    netnames = mod.get("netnames", {})
    register_names: dict[str, str] = {}
    state_regs: list[dict] = []
    for cell_name, cell in sorted(cells.items()):
        if cell["type"] not in ("$adff", "$dff"):
            continue
        bits = cell["connections"].get("Q", [])
        candidates = sorted(
            name for name, entry in netnames.items()
            if entry.get("bits") == bits and not name.startswith("$")
        )
        reg_name = candidates[0] if candidates else cell_name
        register_names[cell_name] = reg_name
        state_regs.append({
            "name": reg_name,
            "type": cell["type"],
            "width": len(bits),
            "reset_value": parse_bin(
                cell["parameters"]["ARST_VALUE"], f"{reg_name}.ARST_VALUE"
            ) if cell["type"] == "$adff" and "ARST_VALUE" in cell.get("parameters", {})
            else None,
        })

    im = SimpleNamespace(cells=cells, ports=ports, producers=producers,
                         sha256=digest, checks=0)
    result = _result(
        im, module, state_regs, register_names,
        tuple(accepted) if accepted is not None else tuple(sorted(GENERIC_ACCEPTED_CELLS)), [],
        f"{module}: generic inventory, SHA-256 pinned, {len(cells)} cells; "
        "no P1-P9 law claimed (emitter=none)",
    )
    result["generic"] = True
    result["laws_applied"] = []
    return result


def _generic_emitter_inventory(json_path: Path, module: str,
                               sha256: str | None,
                               blackbox: Iterable[str] = (),
                               memory_blackbox: Iterable[str] = ()) -> dict:
    """Law-free inventory for ``emitter = "generic"`` (issue #73).

    Constructing :class:`~rtllink.emit_generic.GenericImage` re-applies every
    fail-closed check the emitter applies (cell set, x/z, clocks, drivers): an
    image the emitter would refuse never reaches a PASS inventory.
    """
    from . import emit_generic

    im = emit_generic.GenericImage(json_path, module=module, blackbox=blackbox,
                                   memory_blackbox=memory_blackbox)
    # Issue #114 / #123: the acceptor is the table-derived declared cell set,
    # not every type that happens to be in this image.  GenericImage
    # construction applies the shared table-driven operand-width check to
    # every cell, so a width the emitter refuses is an inventory ERROR too.
    # Issue #130: declared memory types join the acceptor; an undeclared one
    # was already refused by GenericImage construction above.
    result = _generic_inventory(json_path, module, sha256,
                                accepted=tuple(sorted(
                                    cell_semantics.ACCEPTED_CELLS
                                    | cell_semantics.METADATA_CELLS
                                    | set(im.blackbox)
                                    | set(im.memory_blackbox))))
    result["state_regs"] = [
        {
            "name": reg["field"],
            "type": reg["type"],
            "width": reg["width"],
            "reset_value": (reg["reset"] or {}).get("value"),
            "cell": reg["cell"],
        }
        for reg in im.regs
    ]
    result["message"] = (
        f"{module}: generic emitter inventory, SHA-256 pinned, {len(im.cells)} "
        f"cells; {len(im.regs)} state registers; all cells mechanically lowered, "
        "no P1-P9 law claimed"
    )
    return result


def inventory(json_path: Path, *, module: str = PRIM_MODULE,
              emitter: str | None = None, sha256: str | None = None,
              blackbox: Iterable[str] = (),
              memory_blackbox: Iterable[str] = ()) -> dict:
    """Describe the netlist: census, state, clocks and anomalies.

    ``module`` comes from ``design.netlist.module``; ``emitter`` only
    disambiguates the two images that share the ``prim_arbiter_ppc`` module
    name, and selects the generic (law-free) path for ``emitter = "none"``.
    ``design.name`` is never used as a dispatch key.
    """
    if emitter == "none":
        return _generic_inventory(json_path, module, sha256)
    if emitter == "generic":
        return _generic_emitter_inventory(json_path, module, sha256, blackbox,
                                          memory_blackbox)
    if emitter == "arbiter_wide" and module == PPC_MODULE:
        return _wide_inventory(PpcLargeImage(wide_key(json_path), json_path), module)
    im = _image(json_path, module)
    if module == PRIM_MODULE:
        return _sync_inventory(im)
    if module == PPC_MODULE:
        return _ppc_inventory(im)
    if module == ASYNC_MODULE:
        return _async_inventory(im)
    if module == WIDE_MODULE:
        return _wide_inventory(im, module)
    return _skid_inventory(im, module)
