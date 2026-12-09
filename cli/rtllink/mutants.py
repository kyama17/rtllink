#!/usr/bin/env python3
"""Automatic mutant generation from a pinned Yosys JSON image (issue #72).

Four fail-closed netlist mutations are injected into the intermediate netlist:

* ``mux_branch_invert`` -- swap a ``$mux`` cell's A/B branches;
* ``compare_change``     -- rewrite ``$eq`` as ``$ne``;
* ``mask_drop``          -- force an ``$and`` mask operand to all ones;
* ``reset_drop``         -- turn an ``$adff`` into an unreset ``$dff``.

A deterministic, independent Python evaluator (``generic_xcheck._Netlist``:
it shares no lowering code with the emitters) searches for a vector where the
mutated cell output / register next state differs from the original.  Only a
mutation with such a witness is emitted as ``auto_*.lean``: the Lean file states
the cell-level operator change at the concrete witness and must FAIL to
typecheck.  A no-op mutation never gets a witness, so it cannot masquerade as a
killed mutant.

Everything is recorded machine-readably in ``audit/auto_mutants.json``.  Auto
mutants use the ``auto_`` prefix (implementer-authored); they never use
``indep_``, so the issue #70 independent-author requirement is untouched.
"""

from __future__ import annotations

import copy
import hashlib
import json
import re
from pathlib import Path
from typing import Any

from . import generic_xcheck as gx
from . import image_cache
from . import signoff as signoff_mod
from .config import ConfigError

SCHEMA_VERSION = 1
GENERATOR = "rtllink.audit --auto-mutants"
OPERATORS = ("mux_branch_invert", "compare_change", "mask_drop", "reset_drop")
DEFAULT_PER_OPERATOR = 2
_IDENT = re.compile(r"[^A-Za-z0-9_]")


def _generator_sha256() -> str:
    """A self-hash so a recorded manifest cannot outlive a changed generator."""
    raw = Path(__file__).read_bytes()
    return hashlib.sha256(raw).hexdigest()


def _cell_id(name: str) -> str:
    text = _IDENT.sub("_", str(name)).strip("_") or "cell"
    short = hashlib.sha256(str(name).encode("utf-8")).hexdigest()[:6]
    return f"{text[:24]}_{short}"


def _int(value: Any, what: str) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise ConfigError(f"{what}: expected an integer netlist parameter")
    return value


def _param(cell: dict, key: str, default: int) -> int:
    raw = cell.get("parameters", {}).get(key)
    if raw is None:
        return default
    if isinstance(raw, str):
        if any(ch not in "01" for ch in raw):
            return default
        return int(raw, 2)
    try:
        return int(raw)
    except (TypeError, ValueError):
        return default


def candidates(data: dict, module: str, *, per_operator: int = DEFAULT_PER_OPERATOR
               ) -> list[dict[str, Any]]:
    """Enumerate applicable (operator, cell) pairs, deterministically."""
    if per_operator <= 0:
        raise ConfigError("auto-mutants per-operator limit must be positive")
    try:
        mod = data["modules"][module]
        cells = mod["cells"]
    except (KeyError, TypeError) as exc:
        raise ConfigError(f"invalid Yosys JSON for module {module!r}: {exc}") from exc
    if not isinstance(cells, dict):
        raise ConfigError("invalid Yosys JSON: cells must be an object")
    by_op: dict[str, list[str]] = {op: [] for op in OPERATORS}
    mapping = {"$mux": "mux_branch_invert", "$eq": "compare_change",
               "$and": "mask_drop", "$adff": "reset_drop"}
    for name, cell in sorted(cells.items()):
        if not isinstance(cell, dict):
            continue
        op = mapping.get(cell.get("type"))
        if op is not None:
            by_op[op].append(name)
    out: list[dict[str, Any]] = []
    for op in OPERATORS:
        for name in by_op[op][:per_operator]:
            out.append({"operator": op, "cell": name})
    return out


def apply_mutation(data: dict, module: str, operator: str, cell_name: str) -> dict:
    """Return a deep copy of the netlist with one mutation injected."""
    result = copy.deepcopy(data)
    try:
        cell = result["modules"][module]["cells"][cell_name]
    except (KeyError, TypeError) as exc:
        raise ConfigError(f"cannot mutate {cell_name!r}: {exc}") from exc
    con = cell.setdefault("connections", {})
    if operator == "mux_branch_invert":
        a, b = con.get("A", []), con.get("B", [])
        con["A"], con["B"] = copy.deepcopy(b), copy.deepcopy(a)
    elif operator == "compare_change":
        cell["type"] = "$ne"
    elif operator == "mask_drop":
        target = "B" if con.get("B") else "A"
        if not con.get(target):
            raise ConfigError(f"mask_drop: {cell_name!r} has no mask operand")
        con[target] = ["1"] * len(con[target])
    elif operator == "reset_drop":
        cell["type"] = "$dff"
        con.pop("ARST", None)
        cell.setdefault("parameters", {}).pop("ARST_POLARITY", None)
    else:
        raise ConfigError(f"unknown mutation operator: {operator!r}")
    return result


def _probe(net: gx._Netlist, state: dict[str, int], inputs: dict[str, int]
           ) -> dict[Any, int]:
    """Evaluate every combinational cell and return net-id -> bit values."""
    env: dict[Any, list[int]] = {
        field: gx._bits(inputs[field], width)
        for field, width, _ in net.inputs + net.abstract
    }
    for reg in net.regs:
        env[reg["field"]] = gx._bits(state[reg["field"]], reg["width"])
    for net_id, (kind, field, idx) in net.producers.items():
        if kind in ("in", "abstract", "reg"):
            env[net_id] = env[field][idx]
    net.memo = {}
    for name, cell in net.cells.items():
        if cell["type"] in gx.SEQ_CELLS or not cell["type"].startswith("$"):
            continue
        bits = net.cell(name, env, frozenset())
        for port in ("Y", "Q"):
            for i, net_id in enumerate(cell["connections"].get(port, [])):
                if not isinstance(net_id, str):
                    env[net_id] = bits[i]
    return {key: value[0] if isinstance(value, list) and len(value) == 1
            else value for key, value in env.items()}


def _bit(env: dict[Any, Any], net: Any) -> int:
    if isinstance(net, str) and net in ("0", "1"):
        return int(net)
    value = env.get(net)
    if isinstance(value, list):
        value = value[0] if value else None
    if value not in (0, 1):
        raise ValueError(f"non-two-valued net {net!r} at witness")
    return int(value)


def _word(env: dict[Any, Any], nets: list) -> int:
    return gx._word([_bit(env, net) for net in nets])


def _vectors(net: gx._Netlist, count: int = 24) -> list[tuple[dict, dict]]:
    """Deterministic inputs/states covering reset polarities and boundaries."""
    rng = gx._lcg(1)
    reset = next((f for f, _, _ in net.inputs if "rst" in f.lower()), None)
    states: list[dict[str, int]] = []
    reg_values = [0, 1]
    states.append({r["field"]: 0 for r in net.regs})
    states.append({r["field"]: (_param(net.cells[r["cell"]], "ARST_VALUE", 0) or 1)
                   for r in net.regs})
    for value in reg_values:
        states.append({r["field"]: value for r in net.regs})
    vectors: list[tuple[dict, dict]] = []
    for index in range(count):
        values = {field: next(rng) & ((1 << width) - 1)
                  for field, width, _ in net.inputs + net.abstract}
        if reset is not None:
            values[reset] = 0 if index % 2 == 0 else 1
        vectors.append((values, states[index % len(states)]))
    # A few boundary vectors with every register bit set make mask/reset
    # differences visible even when the LCG misses them.
    for value in (0, (1 << 8) - 1):
        values = {field: value & ((1 << width) - 1)
                  for field, width, _ in net.inputs + net.abstract}
        if reset is not None:
            values[reset] = 0
        vectors.append((values, {r["field"]: value for r in net.regs}))
    return vectors


def find_witness(original: gx._Netlist, mutated: gx._Netlist,
                 candidate: dict[str, Any]) -> dict[str, Any] | None:
    """Find a deterministic input/state where the injected change is visible."""
    op = candidate["operator"]
    cell_name = candidate["cell"]
    try:
        base_cell = original.cells[cell_name]
        mut_cell = mutated.cells[cell_name]
        base_reg = next((r for r in original.regs if r["cell"] == cell_name), None)
        vectors = _vectors(original)
        for index, (inputs, state) in enumerate(vectors):
            base_env = _probe(original, state, inputs)
            mut_env = _probe(mutated, state, inputs)
            if op == "reset_drop":
                if base_reg is None:
                    continue
                field = base_reg["field"]
                base_next = original.evaluate(state, inputs)["state"][field]
                mut_next = mutated.evaluate(state, inputs)["state"][field]
                if base_next == mut_next:
                    continue
                con = base_cell["connections"]
                return {
                    "vector": index,
                    "inputs": dict(inputs),
                    "state": dict(state),
                    "reset_value": _param(base_cell, "ARST_VALUE", 0)
                                   & ((1 << base_reg["width"]) - 1),
                    "reset_polarity": _param(base_cell, "ARST_POLARITY", 0),
                    "next": _word(base_env, con["D"]),
                    "width": base_reg["width"],
                    "baseline_next": base_next,
                    "mutated_next": mut_next,
                }
            base_y = [_bit(base_env, net)
                      for net in base_cell["connections"].get("Y", [])]
            mut_y = [_bit(mut_env, net)
                     for net in mut_cell["connections"].get("Y", [])]
            if base_y == mut_y:
                continue
            con = base_cell["connections"]
            witness: dict[str, Any] = {
                "vector": index,
                "inputs": dict(inputs),
                "state": dict(state),
                "width": len(base_y),
                "baseline_y": gx._word(base_y),
                "mutated_y": gx._word(mut_y),
            }
            if op == "mux_branch_invert":
                witness["select"] = _bit(base_env, con["S"][0])
                witness["a"] = _word(base_env, con["A"])
                witness["b"] = _word(base_env, con["B"])
            elif op == "compare_change":
                witness["a"] = _word(base_env, con["A"])
                witness["b"] = _word(base_env, con["B"])
            elif op == "mask_drop":
                target = "B" if con.get("B") else "A"
                witness["a"] = _word(base_env, con["A"])
                witness["mask"] = (_word(base_env, con[target])
                                   if target == "B" or not all(
                                       isinstance(x, str) for x in con[target])
                                   else gx._word([int(x) for x in con[target]]))
                witness["operand"] = target
            return witness
    except (ValueError, KeyError, TypeError, IndexError):
        return None
    return None


def _bv(value: int, width: int) -> str:
    """A Lean BitVec literal for the given concrete value/width."""
    return f"0x{value & ((1 << width) - 1):x}"


def emit_mutant(candidate: dict[str, Any], witness: dict[str, Any], module: str
                ) -> str:
    """Generate a Lean file that must FAIL: original == mutated at a witness."""
    op = candidate["operator"]
    cell = candidate["cell"]
    width = int(witness["width"])
    name = f"auto_{op}_{_cell_id(cell)}"
    lines = [
        "/-!",
        f"  Auto mutant `{name}` for module `{module}` (issue #72); DO NOT EDIT.",
        f"  Injection: {op} at Yosys cell `{cell}`.  The witness is derived from",
        "  the pinned image by the independent Python netlist evaluator.",
        "  This obligation must FAIL to typecheck (mutant killed).",
        "-/",
        "set_option autoImplicit false",
        "",
        "namespace RTLLink.Audit.AutoMutant",
        "",
    ]
    if op == "mux_branch_invert":
        s = "true" if witness["select"] else "false"
        a, b = _bv(witness["a"], width), _bv(witness["b"], width)
        lines += [
            f"def base (s : Bool) (a b : BitVec {width}) : BitVec {width} := if s then b else a",
            f"def mutated (s : Bool) (a b : BitVec {width}) : BitVec {width} := if s then a else b",
            f"theorem {name} : base {s} {a} {b} == mutated {s} {a} {b} := by",
            "  unfold base mutated",
            "  decide",
        ]
    elif op == "compare_change":
        a, b = _bv(witness["a"], width), _bv(witness["b"], width)
        lines += [
            f"def base (a b : BitVec {width}) : Bool := a == b",
            f"def mutated (a b : BitVec {width}) : Bool := a != b",
            f"theorem {name} : base {a} {b} == mutated {a} {b} := by",
            "  unfold base mutated",
            "  decide",
        ]
    elif op == "mask_drop":
        a, mask = _bv(witness["a"], width), _bv(witness["mask"], width)
        lines += [
            f"def base (a mask : BitVec {width}) : BitVec {width} := a &&& mask",
            f"def mutated (a mask : BitVec {width}) : BitVec {width} := a",
            f"theorem {name} : base {a} {mask} == mutated {a} {mask} := by",
            "  unfold base mutated",
            "  decide",
        ]
    elif op == "reset_drop":
        rstval, nxt = _bv(witness["reset_value"], width), _bv(witness["next"], width)
        lines += [
            f"def base (rst : Bool) (rstval next : BitVec {width}) : BitVec {width} :=",
            "  if rst then rstval else next",
            f"def mutated (rst : Bool) (rstval next : BitVec {width}) : BitVec {width} := next",
            f"theorem {name} : base true {rstval} {nxt} == mutated true {rstval} {nxt} := by",
            "  unfold base mutated",
            "  decide",
        ]
    else:
        raise ConfigError(f"unknown mutation operator: {op!r}")
    lines += ["", f"end RTLLink.Audit.AutoMutant", ""]
    return name, "\n".join(lines)


def generate(cfg: Any, *, per_operator: int = DEFAULT_PER_OPERATOR) -> dict[str, Any]:
    """Generate auto mutants under ``[audit] mutants_dir`` and return the manifest.

    ``cfg`` is either a :class:`~rtllink.config.DesignConfig` or a flat dict
    with ``netlist``/``module``/``mutants_dir``/``sha256`` keys.  No file is
    written outside the design directory and no existing ``indep_*`` mutant is
    touched.
    """
    from .cli import _atomic_write  # local: avoids a module-level import cycle

    aliases = {"netlist": ("netlist_image", "netlist"),
               "module": ("netlist_module", "module"),
               "sha256": ("netlist_sha256", "sha256"),
               "mutants_dir": ("mutants_dir",),
               "max_mutants": ("max_mutants",)}

    def value(key: str, default: Any = None) -> Any:
        for name in aliases.get(key, (key,)):
            if isinstance(cfg, dict):
                if name in cfg:
                    return cfg[name]
            elif hasattr(cfg, name):
                return getattr(cfg, name)
        return default

    image = Path(value("netlist") or "")
    if not image.is_file():
        raise ConfigError(f"auto-mutants: netlist image not found: {image}")
    module = value("module") or ""
    out_dir = Path(value("mutants_dir") or "")
    if not out_dir:
        raise ConfigError("auto-mutants: [audit] mutants_dir is not configured")
    out_dir.mkdir(parents=True, exist_ok=True)
    blob = image_cache.load(image)
    pin = value("sha256")
    if pin and pin != "unpinned" and blob.sha256 != pin:
        raise ConfigError(
            f"auto-mutants: image sha256 {blob.sha256} does not match pin {pin}")
    data = blob.json()
    modules = data.get("modules") if isinstance(data, dict) else None
    if not isinstance(modules, dict) or not modules:
        raise ConfigError("auto-mutants: invalid Yosys JSON (no modules)")
    if module not in modules:
        if len(modules) != 1:
            raise ConfigError(f"auto-mutants: ambiguous modules {sorted(modules)}")
        module = next(iter(modules))

    original = gx._Netlist(data, module)
    limit = value("max_mutants", 64)
    if isinstance(limit, bool) or not isinstance(limit, int) or limit <= 0:
        raise ConfigError("auto-mutants: max_mutants must be a positive integer")
    entries: list[dict[str, Any]] = []
    written = 0
    per_op_written: dict[str, int] = {op: 0 for op in OPERATORS}
    # Iterate *all* applicable cells: the first cell of an operator may be
    # observably equivalent under every vector, and a no-op must never be
    # recorded as a killed mutant.  Only witnessed mutations are emitted.
    for candidate in candidates(data, module, per_operator=len(
            data["modules"][module]["cells"])):
        op = candidate["operator"]
        if written >= limit or per_op_written[op] >= per_operator:
            continue
        mutated_data = apply_mutation(data, module, op, candidate["cell"])
        mutated = gx._Netlist(mutated_data, module)
        witness = find_witness(original, mutated, candidate)
        if witness is None:
            entries.append({
                "operator": op, "cell": candidate["cell"],
                "expect_kill": False,
                "reason": "no distinguishing vector found; not emitted",
            })
            continue
        name, text = emit_mutant(candidate, witness, module)
        path = out_dir / f"{name}.lean"
        if path.is_symlink():
            raise ConfigError(f"refusing to write through a symlink: {path}")
        _atomic_write(path, text)
        entries.append({
            "operator": op,
            "cell": candidate["cell"],
            "baseline_sha256": blob.sha256,
            "mutant_sha256": signoff_mod.canonical_hash(mutated_data),
            "witness": witness,
            "expect_kill": True,
            "file": f"{name}.lean",
            "file_sha256": signoff_mod.bytes_sha256(text.encode("utf-8")),
        })
        written += 1
        per_op_written[op] += 1

    manifest = {
        "schema_version": SCHEMA_VERSION,
        "kind": "rtllink.auto-mutants",
        "generator": GENERATOR,
        "generator_sha256": _generator_sha256(),
        "module": module,
        "image": str(image),
        "image_sha256": blob.sha256,
        "operators": list(OPERATORS),
        "per_operator": per_operator,
        "entries": entries,
        "emitted": written,
    }
    manifest["sha256"] = signoff_mod.canonical_hash(manifest)
    manifest_path = out_dir.parent / "auto_mutants.json"
    _atomic_write(manifest_path,
                  json.dumps(manifest, indent=2, ensure_ascii=False) + "\n")
    return manifest
