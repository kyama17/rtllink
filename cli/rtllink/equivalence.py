"""Opt-in second-image equivalence detector (epic #14 S3).

This module compares two **inputs**: Yosys JSON netlists produced by two
independent generation paths from the same RTL and parameters.  It does not
verify Yosys, the patch, the shim or the emitter, and it does not run Lean.
The comparison is deliberately narrow: at a fixed input assignment and a fixed
state assignment, every output port bit and every storage cell's next-state
(D) bit must agree.  That is the observation boundary; clock/reset control
pins, timing, internal storage encodings and X/Z are not claimed.

The evaluator is a plain stdlib Python implementation written independently of
the emitter and of ``emit_lean.py``.  It fails closed: an unsupported cell, an
X/Z literal, an undriven bit or a combinational cycle yields ``UNSUPPORTED``
(never a silent skip and never a PASS), while an interface difference yields
``FAIL`` with zero checks.  Sampling is deterministic and is only exhaustive
when the caller supplies an ``exhaustive_limit`` covering the input space.

Public API: :func:`load_image`, :func:`compare`, :func:`skipped_result`,
:func:`make_result`, :func:`verify_result`.  The CLI exposes the same detector
as ``rtllink equivalence <design.toml> [--against PATH] [--json]``.
"""

from __future__ import annotations

import hashlib
import itertools
import json
from pathlib import Path
from typing import Any, Iterable, Sequence

from .config import ConfigError
from .signoff import canonical, canonical_hash

SCHEMA_VERSION = 1
KIND = "rtllink.equivalence"
STATUSES = ("PASS", "FAIL", "UNSUPPORTED", "SKIP")
DEFAULT_VECTORS = 2000
DEFAULT_SEED = 1
MAX_MISMATCHES = 8

# Pinned 32-bit LCG, identical to the one used by crosscheck's hybrid search.
LCG_MULTIPLIER = 1103515245
LCG_INCREMENT = 12345
LCG_MODULUS = 1 << 32

CELL_INPUTS: dict[str, tuple[str, ...]] = {
    "$and": ("A", "B"),
    "$or": ("A", "B"),
    "$xor": ("A", "B"),
    "$not": ("A",),
    "$mux": ("A", "B", "S"),
    "$reduce_or": ("A",),
    "$reduce_and": ("A",),
    "$logic_not": ("A",),
    "$logic_and": ("A", "B"),
    "$eq": ("A", "B"),
}
COMB_CELLS = frozenset(CELL_INPUTS)
STORAGE_CELLS = {"$adff": "Q", "$dff": "Q"}
SUPPORTED_CELLS = frozenset(set(CELL_INPUTS) | set(STORAGE_CELLS))

NON_CLAIMS = (
    "No claim that Yosys, the patch, the shim or the second frontend is "
    "correct: both images are taken as inputs.",
    "No claim about storage cell clock/reset control pins, timing, synthesis "
    "or chparam generality; only D pins and output port cones are observed.",
    "No claim that internal storage encodings are identical: state bits are "
    "aligned by register index (or an explicit state_map), not by name.",
    "No claim for X/Z, undef or assignments outside the selected vectors; "
    "sampling is not exhaustive unless the space fits exhaustive_limit.",
    "Image paths are recorded verbatim; image identity rests on SHA-256, not "
    "on path spelling.",
)
TCB_DELTA = (
    "The trusted base is narrowed from 'Yosys 0.71 emits the right netlist' "
    "to 'two independently generated images agree at the observation "
    "boundary'; this Python evaluator is untrusted and reports its own limits."
)


# ---------------------------------------------------------------------------
# Result envelope: digest binds the deterministic report, not the CLI warnings
# ---------------------------------------------------------------------------

def make_result(report: dict[str, Any]) -> dict[str, Any]:
    """Wrap a deterministic report with the canonical SHA-256 of itself."""
    normal = json.loads(canonical(report))
    return {
        "schema_version": SCHEMA_VERSION,
        "kind": KIND,
        "digest": canonical_hash(normal),
        "report": normal,
    }


def check_origin(report: dict[str, Any], cfg: Any) -> None:
    """Require the first image to be the pinned image of *this* design.

    Sign-off evidence for design A must not be attachable to design B.  The
    first image is the one taken from ``design.toml`` by the CLI; the second
    one is an independent input with no pin requirement.
    """
    images = report.get("images")
    if not isinstance(images, list) or not images or not isinstance(images[0], dict):
        raise ConfigError("equivalence_image_mismatch: no primary image recorded")
    primary = images[0]
    expected_sha = getattr(cfg, "netlist_sha256", None)
    if expected_sha is not None and primary.get("sha256") != expected_sha:
        raise ConfigError(
            f"equivalence_image_mismatch: image sha256 {primary.get('sha256')!r} "
            f"does not match design.toml pin {expected_sha!r}")
    expected_module = getattr(cfg, "netlist_module", None)
    module = primary.get("module")
    if expected_module is not None and module is not None and module != expected_module:
        raise ConfigError(
            f"equivalence_image_mismatch: image module {module!r} does not "
            f"match design.toml pin {expected_module!r}")


def verify_result(document: Any, *, cfg: Any | None = None) -> dict[str, Any]:
    """Validate one result envelope; raise ConfigError on bad input/tampering.

    With *cfg*, also enforce that the primary image is the design's own pin
    (``equivalence_image_mismatch`` on a foreign design's evidence).
    """
    if not isinstance(document, dict):
        raise ConfigError("invalid equivalence result: not a JSON object")
    if document.get("schema_version") != SCHEMA_VERSION \
            or document.get("kind") != KIND:
        raise ConfigError("invalid equivalence result: schema_version/kind")
    report = document.get("report")
    if not isinstance(report, dict):
        raise ConfigError("invalid equivalence result: missing report")
    if canonical_hash(report) != document.get("digest"):
        raise ConfigError("equivalence digest mismatch")
    if report.get("status") not in STATUSES:
        raise ConfigError(f"invalid equivalence status: {report.get('status')!r}")
    checks = report.get("checks")
    if isinstance(checks, bool) or not isinstance(checks, int) or checks < 0:
        raise ConfigError("invalid equivalence result: checks must be a non-negative int")
    if not isinstance(report.get("images"), list) or not isinstance(
            report.get("mismatches"), list):
        raise ConfigError("invalid equivalence result: images/mismatches must be lists")
    if cfg is not None:
        check_origin(report, cfg)
    return report


def normalize_result(document: Any, *, cfg: Any | None = None) -> dict[str, Any]:
    """The digest-bound subset of a CLI result (drops e.g. ``warnings``).

    ``cfg`` is required when the result is attached to a sign-off manifest so
    that evidence from a different design cannot pass as this design's own.
    """
    report = verify_result(document, cfg=cfg)
    return {
        "schema_version": SCHEMA_VERSION,
        "kind": KIND,
        "digest": document["digest"],
        "report": report,
    }


# ---------------------------------------------------------------------------
# Image parsing: a bit-accurate, independent producer/consumer view
# ---------------------------------------------------------------------------

def load_image(path: str | Path, module: str | None = None) -> Image:
    """Parse one pinned Yosys JSON image into an :class:`Image`."""
    return Image(path, module)


def _literal(bit: Any) -> int | None:
    """0/1 for a JSON constant, None for a bit id; raise on X/Z or garbage.

    Yosys encodes constants as the strings ``"0"`` / ``"1"`` and nets as
    integers.  An integer is therefore *never* a literal, even though it is
    also a valid Python int.
    """
    if isinstance(bit, bool):
        raise ValueError(f"boolean bit literal {bit!r}")
    if isinstance(bit, int):
        return None
    if isinstance(bit, str):
        if bit in ("0", "1"):
            return int(bit)
        raise ValueError(f"non-2-state literal {bit!r}")
    raise ValueError(f"malformed bit reference {bit!r}")


def _word(bits: Sequence[int]) -> int:
    return sum(value << index for index, value in enumerate(bits))


class Image:
    """One parsed Yosys JSON image; no code shared with the emitter."""

    def __init__(self, path: str | Path, module: str | None = None) -> None:
        self.path = str(path)
        try:
            raw = Path(path).read_bytes()
        except OSError as exc:
            raise ConfigError(f"cannot read netlist image: {path}: {exc}") from exc
        self.sha256 = hashlib.sha256(raw).hexdigest()
        try:
            document = json.loads(raw.decode("utf-8"))
        except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
            raise ConfigError(f"invalid netlist JSON: {path}: {exc}") from exc
        modules = document.get("modules") if isinstance(document, dict) else None
        if not isinstance(modules, dict) or not modules:
            raise ConfigError(f"netlist image has no modules: {path}")
        if module is not None and module in modules:
            name = module
        elif len(modules) == 1:
            name = next(iter(modules))
        else:
            raise ConfigError(
                f"ambiguous modules {sorted(modules)} in {path}; pass a module "
                "name via the API")
        spec = modules[name]
        if not isinstance(spec, dict):
            raise ConfigError(f"malformed module {name!r} in {path}")
        self.module = name
        self.unsupported: list[str] = []

        self.inputs: dict[str, list[Any]] = {}
        self.outputs: dict[str, list[Any]] = {}
        self.input_order: list[tuple[str, int]] = []
        self.state_order: list[tuple[int, int]] = []
        self.producers: dict[int, tuple] = {}
        self.regs: list[dict[str, Any]] = []
        self.cells: dict[str, dict[str, Any]] = {}
        self.census: dict[str, int] = {}

        self._read_ports(spec.get("ports"))
        self._read_cells(spec.get("cells"))
        self._validate_references()
        self._validate_acyclic()

    # -- construction ------------------------------------------------------

    def _produce(self, bit: Any, producer: tuple) -> None:
        try:
            literal = _literal(bit)
        except ValueError as exc:
            self.unsupported.append(f"bit:{_one_line(exc)}")
            return
        if literal is not None:
            return
        if not isinstance(bit, int):  # pragma: no cover - defensive
            self.unsupported.append(f"bit:{bit!r}:malformed")
            return
        previous = self.producers.get(bit)
        if previous is not None and previous != producer:
            self.unsupported.append(f"bit:{bit}:multiply_driven")
        self.producers[bit] = producer

    def _read_ports(self, ports: Any) -> None:
        if not isinstance(ports, dict):
            raise ConfigError(f"module {self.module!r} has no ports table")
        for name in sorted(ports):
            spec = ports[name]
            bits = spec.get("bits") if isinstance(spec, dict) else None
            direction = spec.get("direction") if isinstance(spec, dict) else None
            if not isinstance(bits, list):
                raise ConfigError(f"malformed port {name!r} in {self.path}")
            if direction == "input":
                self.inputs[name] = list(bits)
                for index, bit in enumerate(bits):
                    self.input_order.append((name, index))
                    self._produce(bit, ("in", name, index))
            elif direction == "output":
                self.outputs[name] = list(bits)
            else:
                self.unsupported.append(f"port:{name}:direction:{direction}")

    def _read_cells(self, cells: Any) -> None:
        if not isinstance(cells, dict):
            raise ConfigError(f"module {self.module!r} has no cells table")
        for name in sorted(cells):
            cell = cells[name]
            kind = cell.get("type") if isinstance(cell, dict) else None
            conn = cell.get("connections") if isinstance(cell, dict) else None
            if not isinstance(conn, dict):
                raise ConfigError(f"malformed cell {name!r} in {self.path}")
            self.census[str(kind)] = self.census.get(str(kind), 0) + 1
            if kind in STORAGE_CELLS:
                q = conn.get(STORAGE_CELLS[kind])
                d = conn.get("D")
                if not isinstance(q, list) or not isinstance(d, list) \
                        or not q or len(q) != len(d):
                    self.unsupported.append(f"cell:{name}:bad_storage_ports")
                    continue
                index = len(self.regs)
                for bit_index, bit in enumerate(q):
                    self._produce(bit, ("reg", index, bit_index))
                    self.state_order.append((index, bit_index))
                self.regs.append({"name": name, "type": kind,
                                  "width": len(q), "d": list(d)})
            elif kind in COMB_CELLS:
                y = conn.get("Y")
                if not isinstance(y, list) or not y \
                        or not self._valid_cell(kind, conn, len(y)):
                    self.unsupported.append(f"cell:{name}:bad_ports:{kind}")
                    continue
                for bit_index, bit in enumerate(y):
                    self._produce(bit, ("cell", name, bit_index))
                self.cells[name] = cell
            else:
                self.unsupported.append(f"cell:{name}:unsupported:{kind}")

    def _valid_cell(self, kind: str, conn: dict, width: int) -> bool:
        def size(port: str) -> int:
            bits = conn.get(port)
            return len(bits) if isinstance(bits, list) else -1

        if kind in ("$and", "$or", "$xor"):
            return width == size("A") == size("B")
        if kind == "$not":
            return width == size("A")
        if kind == "$mux":
            return size("S") == 1 and width == size("A") == size("B")
        if kind in ("$reduce_or", "$reduce_and", "$logic_not"):
            return width == 1 and size("A") >= 1
        if kind == "$logic_and":
            return width == 1 and size("A") >= 1 and size("B") >= 1
        if kind == "$eq":
            return width == 1 and size("A") == size("B") >= 1
        return False

    def _validate_references(self) -> None:
        """An undriven bit or an X/Z literal is a refusal, never a skip."""
        sources: list[list[Any]] = []
        for bits in self.inputs.values():
            sources.append(bits)
        for bits in self.outputs.values():
            sources.append(bits)
        for reg in self.regs:
            sources.append(reg["d"])
        for cell in self.cells.values():
            conn = cell["connections"]
            for port in CELL_INPUTS[cell["type"]]:
                sources.append(conn.get(port, []))
        for bits in sources:
            for bit in bits:
                try:
                    literal = _literal(bit)
                except ValueError as exc:
                    self.unsupported.append(f"bit:{_one_line(exc)}")
                    continue
                if literal is None and bit not in self.producers:
                    self.unsupported.append(f"undriven_bit:{bit}")

    def _validate_acyclic(self) -> None:
        deps: dict[str, list[str]] = {}
        for name, cell in self.cells.items():
            conn = cell["connections"]
            found: list[str] = []
            for port in CELL_INPUTS[cell["type"]]:
                for bit in conn.get(port, []):
                    producer = self.producers.get(bit) if isinstance(bit, int) else None
                    if producer is not None and producer[0] == "cell" \
                            and producer[1] not in found:
                        found.append(producer[1])
            deps[name] = found
        state: dict[str, int] = {}

        def visit(name: str) -> None:
            if state.get(name) == 1:
                self.unsupported.append(f"cycle:{name}")
                return
            if state.get(name) == 2:
                return
            state[name] = 1
            for dep in deps.get(name, []):
                visit(dep)
            state[name] = 2

        for name in sorted(deps):
            visit(name)

    # -- evaluation --------------------------------------------------------

    def observe(self, inputs: dict[str, int], state: list[int]) -> dict[str, int]:
        """Values at the observation boundary for one assignment."""
        memo: dict[str, list[int]] = {}
        observed: dict[str, int] = {}
        for name in sorted(self.outputs):
            for index, bit in enumerate(self.outputs[name]):
                observed[f"out:{name}[{index}]"] = self._bit(
                    bit, inputs, state, memo, frozenset())
        for index, reg in enumerate(self.regs):
            for bit_index, bit in enumerate(reg["d"]):
                observed[f"reg:[{index}][{bit_index}]"] = self._bit(
                    bit, inputs, state, memo, frozenset())
        return observed

    def _bit(self, bit: Any, inputs: dict[str, int], state: list[int],
             memo: dict[str, list[int]], stack: frozenset[str]) -> int:
        literal = _literal(bit)
        if literal is not None:
            return literal
        producer = self.producers[bit]
        if producer[0] == "in":
            return (inputs[producer[1]] >> producer[2]) & 1
        if producer[0] == "reg":
            return (state[producer[1]] >> producer[2]) & 1
        name = producer[1]
        if name in stack:
            raise RuntimeError(f"combinational cycle at cell {name}")
        if name not in memo:
            cell = self.cells[name]
            conn = cell["connections"]
            vals = {port: [self._bit(b, inputs, state, memo, stack | {name})
                           for b in conn.get(port, [])]
                    for port in CELL_INPUTS[cell["type"]]}
            memo[name] = _eval_cell(cell["type"], vals,
                                    len(conn["Y"]))
        return memo[name][producer[2]]

    def descriptor(self) -> dict[str, Any]:
        return {
            "path": self.path,
            "sha256": self.sha256,
            "module": self.module,
            "cells": sum(self.census.values()),
            "census": dict(sorted(self.census.items())),
            "ports": {
                "inputs": {name: len(bits) for name, bits in sorted(self.inputs.items())},
                "outputs": {name: len(bits) for name, bits in sorted(self.outputs.items())},
            },
            "registers": [{"name": reg["name"], "type": reg["type"],
                           "width": reg["width"]} for reg in self.regs],
            "unsupported": list(self.unsupported),
        }


def _one_line(value: Any) -> str:
    return " ".join(str(value).split())


def _eval_cell(kind: str, vals: dict[str, list[int]], width: int) -> list[int]:
    """Bit-accurate semantics for the small supported cell vocabulary."""
    if kind in ("$and", "$or", "$xor"):
        a, b = vals["A"], vals["B"]
        if kind == "$and":
            return [x & y for x, y in zip(a, b)]
        if kind == "$or":
            return [x | y for x, y in zip(a, b)]
        return [x ^ y for x, y in zip(a, b)]
    if kind == "$not":
        return [1 - x for x in vals["A"]]
    if kind == "$mux":
        select = vals["S"][0]
        return [y if select else x for x, y in zip(vals["A"], vals["B"])]
    if kind == "$reduce_or":
        return [int(any(vals["A"]))]
    if kind == "$reduce_and":
        return [int(all(vals["A"]))]
    if kind == "$logic_not":
        return [int(not any(vals["A"]))]
    if kind == "$logic_and":
        # Yosys: logical AND of the *truth values* of both input words.
        return [int(bool(any(vals["A"])) and bool(any(vals["B"])))]
    if kind == "$eq":
        return [int(_word(vals["A"]) == _word(vals["B"]))]
    raise RuntimeError(f"unsupported cell {kind!r}")


# ---------------------------------------------------------------------------
# Deterministic vector selection
# ---------------------------------------------------------------------------

def _lcg(seed: int):
    value = int(seed) & 0xFFFFFFFF
    while True:
        value = (LCG_MULTIPLIER * value + LCG_INCREMENT) % LCG_MODULUS
        yield value


def vectors_for(width: int, *, vectors: int = DEFAULT_VECTORS,
                seed: int = DEFAULT_SEED, exhaustive_limit: int | None = None,
                witnesses: Iterable[Sequence[int]] = ()
                ) -> tuple[Any, dict[str, Any]]:
    """Return deterministic 0/1 assignments and their selection metadata."""
    space = 1 << max(0, int(width))
    if exhaustive_limit is not None and space <= exhaustive_limit:
        return (itertools.product((0, 1), repeat=width), {
            "mode": "exhaustive", "space": space, "limit": exhaustive_limit,
            "vectors": 0, "seed": seed, "selected": space,
            "boundary_count": space, "exhaustive": True,
        })
    selected: list[tuple[int, ...]] = []
    seen: set[tuple[int, ...]] = set()

    def add(vector: tuple[int, ...]) -> None:
        if vector not in seen:
            seen.add(vector)
            selected.append(vector)

    add(tuple([0] * width))
    add(tuple([1] * width))
    if width:
        for position in range(width):
            pattern = [0] * width
            pattern[position] = 1
            add(tuple(pattern))
        add(tuple(1 if index % 2 == 0 else 0 for index in range(width)))
    for witness in witnesses:
        values = tuple(witness)
        if len(values) != width:
            raise ConfigError(
                f"equivalence witness has width {len(values)}, expected {width}")
        add(tuple(int(bool(value)) for value in values))
    boundary_count = len(selected)
    rng = _lcg(seed)
    for _ in range(max(0, int(vectors))):
        add(tuple((next(rng) >> 16) & 1 for _ in range(width)))
    return selected, {
        "mode": "sampled", "space": space, "limit": exhaustive_limit,
        "vectors": max(0, int(vectors)), "seed": seed,
        "selected": len(selected), "boundary_count": boundary_count,
        "exhaustive": False,
    }


# ---------------------------------------------------------------------------
# Comparison
# ---------------------------------------------------------------------------

def _interface_issues(left: Image, right: Image,
                      state_map: Sequence[tuple[int, int]] | None) -> list[str]:
    issues: list[str] = []
    if {name: len(bits) for name, bits in left.inputs.items()} != \
            {name: len(bits) for name, bits in right.inputs.items()}:
        issues.append("input_ports")
    if {name: len(bits) for name, bits in left.outputs.items()} != \
            {name: len(bits) for name, bits in right.outputs.items()}:
        issues.append("output_ports")
    widths = [reg["width"] for reg in left.regs]
    if widths != [reg["width"] for reg in right.regs]:
        issues.append("register_widths")
    if state_map is not None:
        if len(state_map) != len(left.regs):
            issues.append("state_map_length")
        else:
            for pair in state_map:
                if not (isinstance(pair, (tuple, list)) and len(pair) == 2):
                    issues.append("state_map_shape")
                    continue
                source, target = pair
                if not (0 <= source < len(left.regs) and 0 <= target < len(right.regs)):
                    issues.append("state_map_range")
                elif left.regs[source]["width"] != right.regs[target]["width"]:
                    issues.append("state_map_width")
    return sorted(set(issues))


def _report(status: str, images: Sequence[dict[str, Any]], *, checks: int = 0,
            mismatches: list[dict[str, Any]] | None = None,
            omitted: int = 0, reason: str | None = None,
            unsupported: Sequence[str] = (),
            vectors: dict[str, Any] | None = None,
            boundary: dict[str, Any] | None = None,
            notes: Sequence[str] = ()) -> dict[str, Any]:
    return {
        "status": status,
        "reason": reason,
        "images": list(images),
        "observation_boundary": boundary or {},
        "vector_selection": vectors or {},
        "checks": checks,
        "mismatches": mismatches or [],
        "mismatches_omitted": omitted,
        "unsupported": sorted(set(unsupported)),
        "notes": list(notes),
        "non_claims": list(NON_CLAIMS),
        "tcb_delta": TCB_DELTA,
    }


def skipped_result(image: Image, reason: str = "no second image supplied; "
                   "pass --against PATH or use compare() directly"
                   ) -> dict[str, Any]:
    """A visible SKIP (exit 0) used when no second image was declared."""
    return make_result(_report("SKIP", [image.descriptor()], reason=reason))


def _assignments(vector: tuple[int, ...], image: Image,
                 state_map: Sequence[tuple[int, int]]
                 ) -> tuple[dict[str, int], list[int], list[int]]:
    inputs: dict[str, int] = {}
    cursor = 0
    for name, bit_index in image.input_order:
        inputs[name] = inputs.get(name, 0) | (vector[cursor] << bit_index)
        cursor += 1
    left_state = [0] * len(image.regs)
    for reg_index, bit_index in image.state_order:
        left_state[reg_index] |= vector[cursor] << bit_index
        cursor += 1
    right_state = [0] * len(image.regs)
    for source, target in state_map:
        right_state[target] = left_state[source]
    return inputs, left_state, right_state


def compare(left: Image, right: Image, *, vectors: int = DEFAULT_VECTORS,
            seed: int = DEFAULT_SEED, exhaustive_limit: int | None = None,
            witnesses: Iterable[Sequence[int]] = (),
            state_map: Sequence[tuple[int, int]] | None = None,
            max_mismatches: int = MAX_MISMATCHES) -> dict[str, Any]:
    """Compare the observation boundaries of two parsed images.

    ``state_map`` pairs ``(left_reg_index, right_reg_index)`` for images whose
    registers were emitted in a different order.  By default registers are
    aligned by index; an interface mismatch or unsupported construct is never
    reported as a PASS.
    """
    if not isinstance(left, Image) or not isinstance(right, Image):
        raise ConfigError("compare() expects two Image objects")
    images = [left.descriptor(), right.descriptor()]
    unsupported = [item for image in (left, right) for item in image.unsupported]
    if unsupported:
        return make_result(_report(
            "UNSUPPORTED", images, reason="unsupported_construct",
            unsupported=unsupported,
            notes=["No boundary was compared; refusing to claim PASS on a "
                   "partially understood image."]))
    issues = _interface_issues(left, right, state_map)
    if issues:
        return make_result(_report(
            "FAIL", images, reason="interface_mismatch:" + ",".join(issues),
            notes=["No boundary was compared: the images do not expose the "
                   "same observation interface."]))
    mapping = (list(state_map) if state_map is not None
               else [(index, index) for index in range(len(left.regs))])
    width = len(left.input_order) + len(left.state_order)
    input_width = len(left.input_order)
    # Accept both flat input+state vectors and the input-only concrete control
    # assignments used by crosscheck (state bits default to zero).
    adapted: list[Sequence[int]] = []
    for witness in witnesses:
        values = tuple(witness)
        if len(values) == input_width:
            values += (0,) * (width - input_width)
        adapted.append(values)
    selected, metadata = vectors_for(
        width, vectors=vectors, seed=seed,
        exhaustive_limit=exhaustive_limit, witnesses=adapted)
    boundary = {
        "inputs": [f"{name}[{index}]" for name, index in left.input_order],
        "outputs": [f"{name}[{index}]" for name in sorted(left.outputs)
                    for index in range(len(left.outputs[name]))],
        "registers": [f"reg:[{index}][{bit_index}]"
                      for index, bit_index in left.state_order],
        "storage_control": "clock/reset pins are not observed",
    }
    mismatches: list[dict[str, Any]] = []
    omitted = 0
    checks = 0
    for position, vector in enumerate(selected):
        inputs, left_state, right_state = _assignments(vector, left, mapping)
        observed_left = left.observe(inputs, left_state)
        observed_right = right.observe(inputs, right_state)
        for key in sorted(observed_left):
            checks += 1
            a, b = observed_left[key], observed_right[key]
            if a != b:
                if len(mismatches) < max_mismatches:
                    mismatches.append({"index": position, "boundary": key,
                                       "left": a, "right": b})
                else:
                    omitted += 1
    notes = [
        "Both images are inputs; Yosys and the generation paths are not verified.",
    ]
    if not metadata["exhaustive"]:
        notes.append("Sampled vectors, not exhaustive: increase "
                     "exhaustive_limit to cover the declared space.")
    return make_result(_report(
        "FAIL" if mismatches else "PASS", images, checks=checks,
        mismatches=mismatches, omitted=omitted, vectors=metadata,
        boundary=boundary, notes=notes))
