#!/usr/bin/env python3
"""Reusable boundary-environment assumption templates for ``spec --sva``.

Issue #165 item 3.  A template is a small named expansion that renders one
*fixed* ``assume property`` expression inside the existing single-clock,
two-valued SVA subset.  Nothing here lowers a property: the expanded text is
handed back to ``sva.parse_text`` -> ``signoff._sva_property(extended=True)``,
so the Lean/vacuity/mutant artifacts keep using the single signal map
(``emit_lean.PORT_ATOMS``) and the single lowerer.

Only forms the current subset can represent exactly are provided.  In
particular, unbounded eventually / liveness / fairness is *not* approximated:
known liveness-style template names are rejected with a message pointing at
the SBY + ``--sva-evidence`` route.
"""

from __future__ import annotations

from dataclasses import dataclass
import re
from typing import Any, Callable

from .config import ConfigError

_CALL = re.compile(r"^\s*([A-Za-z_][A-Za-z0-9_]*)\s*\((.*)\)\s*$")
_LEADING_NAME = re.compile(r"^\s*([A-Za-z_][A-Za-z0-9_]*)")
_PORT = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*\Z")
_CYCLES = re.compile(r"^[0-9]+\Z")


@dataclass(frozen=True)
class TemplateSpec:
    """One built-in template: parameter kinds and deterministic renderer."""

    name: str
    params: tuple[tuple[str, str], ...]  # (argument name, kind: "port"|"cycles")
    render: Callable[[dict[str, Any]], str]
    summary: str
    semantics: str


def _sva_max_delay() -> int:
    from .signoff import SVA_MAX_DELAY

    return SVA_MAX_DELAY


def _render_stall_stable(args: dict[str, Any]) -> str:
    return f"!{args['ready']} || $stable({args['hold']})"


def _render_bounded_response(args: dict[str, Any]) -> str:
    return f"{args['request']} |-> ##{args['cycles']} {args['response']}"


def _render_fault_recovery_bounded(args: dict[str, Any]) -> str:
    return (f"$rose({args['fault']}) |-> ##{args['cycles']} "
            f"{args['recovered']}")


TEMPLATES: dict[str, TemplateSpec] = {
    "stall_stable": TemplateSpec(
        name="stall_stable",
        params=(("hold", "port"), ("ready", "port")),
        render=_render_stall_stable,
        summary="Hold `hold` stable while `ready` is low (arbitrary-length stall).",
        semantics=(
            "Expands to `!ready || $stable(hold)`: for every cycle t, "
            "ready(t) = false implies hold(t) = hold(t-1) (with the same "
            "saturated history at t = 0 as `$stable`, where the check is "
            "trivially true).  Stalls may last arbitrarily long; no "
            "liveness/fairness or bounded-stall claim, and this is the "
            "supported single-signal form rather than a compound "
            "`valid && !ready` guard."
        ),
    ),
    "bounded_response": TemplateSpec(
        name="bounded_response",
        params=(("request", "port"), ("response", "port"),
                ("cycles", "cycles")),
        render=_render_bounded_response,
        summary="Require `response` exactly `cycles` later (0..8).",
        semantics=(
            "Expands to `request |-> ##cycles response`: for every cycle t, "
            "request(t) = true implies response(t+cycles) = true.  This is an "
            "exact fixed bounded delay, not `<= cycles` and not unbounded "
            "eventually."
        ),
    ),
    "fault_recovery_bounded": TemplateSpec(
        name="fault_recovery_bounded",
        params=(("fault", "port"), ("recovered", "port"),
                ("cycles", "cycles")),
        render=_render_fault_recovery_bounded,
        summary="Bounded recovery indication after a rising fault edge (0..8).",
        semantics=(
            "Expands to `$rose(fault) |-> ##cycles recovered`: for every cycle "
            "t where fault rises (t vs max(0, t-1), matching the existing "
            "`$rose` semantics), recovered(t+cycles) = true.  Allows faults to "
            "occur and bounds only the recovery indication; it is not a proof "
            "that a fault flag may be ignored or that recovery is eventually "
            "unbounded."
        ),
    ),
}

# Named liveness/eventually requests.  They are intentionally rejected instead
# of being approximated by a bounded range: the current subset has no
# unbounded eventually/fairness operator.
UNSUPPORTED_LIVENESS_TEMPLATES: dict[str, str] = {
    "eventually_response":
        "unbounded eventually response",
    "eventually_ready":
        "unbounded eventually ready",
    "eventually_ack":
        "unbounded eventually acknowledgement",
    "fair_ready":
        "unbounded liveness/fairness of ready",
    "liveness_response":
        "unbounded liveness response",
    "stall_fair":
        "unbounded fairness (no forever stall)",
}
_LIVENESS_HINTS = ("eventually", "liveness", "fairness", "fair")


def is_liveness_template(name: str) -> bool:
    lowered = name.lower()
    return (name in UNSUPPORTED_LIVENESS_TEMPLATES
            or any(hint in lowered for hint in _LIVENESS_HINTS))


def available_template_names() -> tuple[str, ...]:
    return tuple(sorted(TEMPLATES))


def _reject_liveness(name: str) -> None:
    detail = UNSUPPORTED_LIVENESS_TEMPLATES.get(name) or "liveness/eventually"
    raise ConfigError(
        f"assume template {name!r} is outside the subset ({detail}): the "
        "current single-clock, bounded SVA subset cannot express unbounded "
        "eventually/liveness/fairness; use SBY + --sva-evidence "
        "(rtllink.sva-evidence) instead of approximating it"
    )


def _split_args(text: str, *, name: str) -> list[str]:
    stripped = text.strip()
    if not stripped:
        return []
    parts = [part.strip() for part in stripped.split(",")]
    if any(not part for part in parts):
        raise ConfigError(
            f"assume template {name!r} has an empty argument: {text!r}")
    return parts


def instantiate(spec: Any) -> dict[str, Any]:
    """Validate one ``NAME(ARGS)`` declaration and expand it deterministically.

    Returns ``name``, normalised ``args`` (port names / decimal cycle strings),
    canonical ``instantiation`` and the expanded ``expanded`` property text.
    Any malformed name, arity, port syntactic shape or out-of-range cycle count
    raises :class:`ConfigError` (CLI exit 2).
    """
    if not isinstance(spec, str) or not spec.strip():
        raise ConfigError("assume template must be a non-empty string "
                          "of the form NAME(ARGS)")
    text = spec.strip()
    match = _CALL.fullmatch(text)
    if match is None:
        leading = _LEADING_NAME.match(text)
        if leading is not None and is_liveness_template(leading.group(1)):
            _reject_liveness(leading.group(1))
        raise ConfigError(
            f"malformed assume template {spec!r}: expected NAME(ARGS), "
            f"e.g. stall_stable(req_i, ready_i) (available: "
            f"{', '.join(available_template_names())})")
    name, raw_args = match.groups()
    if is_liveness_template(name):
        _reject_liveness(name)
    template = TEMPLATES.get(name)
    if template is None:
        raise ConfigError(
            f"unknown assume template {name!r} (available: "
            f"{', '.join(available_template_names())})")
    args = _split_args(raw_args, name=name)
    expected = len(template.params)
    if len(args) != expected:
        signature = ", ".join(param for param, _kind in template.params)
        raise ConfigError(
            f"assume template {name!r} expects {expected} argument(s) "
            f"({signature}), got {len(args)}")
    values: dict[str, Any] = {}
    ports: list[str] = []
    for (param, kind), value in zip(template.params, args):
        if kind == "port":
            if not _PORT.fullmatch(value):
                raise ConfigError(
                    f"assume template {name!r} argument {param} must be a "
                    f"single-bit fixture port identifier, got {value!r}")
            ports.append(value)
            values[param] = value
        else:
            if not _CYCLES.fullmatch(value):
                raise ConfigError(
                    f"assume template {name!r} argument {param} must be a "
                    f"non-negative decimal cycle count, got {value!r}")
            cycles = int(value)
            limit = _sva_max_delay()
            if cycles > limit:
                raise ConfigError(
                    f"assume template {name!r} argument {param} exceeds the "
                    f"bounded delay limit ##{limit}: {value!r}")
            values[param] = cycles
    if len(set(ports)) != len(ports):
        raise ConfigError(
            f"assume template {name!r} arguments must name distinct ports: "
            f"{', '.join(ports)}")
    expanded = template.render(values).strip()
    return {
        "name": name,
        "args": list(args),
        "instantiation": f"{name}({', '.join(args)})",
        "expanded": expanded,
    }
