"""Deterministic sign-off manifest and gate policy ``signoff-v1`` (epic #14 PR-S1).

``signoff.json`` is an independent, reproducible artifact: it projects the
committed inputs (``design.toml``, ``contract.json``, the pinned image and the
``check`` report) into one reviewable document.  It never becomes a second
source of truth -- every field is derived from those inputs and the ``digest``
binds the projected body byte for byte.

The module is stdlib-only, writes no files, and runs no Lean: ``verify()``
recomputes the digest, checks the report reference and re-evaluates the policy
from the manifest alone.
"""

from __future__ import annotations

import hashlib
import json
import platform
import re
import subprocess
from dataclasses import replace
from functools import lru_cache
from pathlib import Path, PurePosixPath
from typing import Any

try:
    import tomllib
except ModuleNotFoundError:  # Python < 3.11
    from . import _toml as tomllib

from . import __version__ as _rtllink_version
from . import checker as checker_mod
from . import report as report_mod
from .config import ConfigError, load_config, require_pinned

SCHEMA_VERSION = 1
KIND = "rtllink.signoff"
POLICY = "signoff-v1"
DEFAULT_REQUIRED_STEPS = ("inventory", "gen", "crosscheck", "audit")
# STEP_ORDER in cli.py: declared skips must name a real check step.
KNOWN_STEPS = ("inventory", "gen", "crosscheck", "audit", "xcheck")
# Legacy contracts have no ``signoff.required_independent_mutants``; the v1
# gate has always required at least one reviewer-authored mutant.
DEFAULT_REQUIRED_INDEPENDENT_MUTANTS = 1
STATUSES = ("PASS", "FAIL", "SKIP", "ERROR", "TIMEOUT", "UNKNOWN")
UNRESOLVED = tuple(report_mod.UNRESOLVED)

# Deterministic fields of a step detail.  Anything time- or path-dependent
# (message, timestamp, elapsed_s, wall_s, reason, failures, ...) stays out of
# the hash so the same inputs yield the same digest on every run.
DETAIL_KEYS = (
    "ran", "skipped", "pass", "excluded_from_pass", "sha256", "cells",
    "census", "checks", "checks_run", "mutants_killed", "mutants_evaluated",
    "mutants_total", "mutants_unknown", "vacuity_status", "vacuity_ok",
    # Issue #53: the X/CDC witness is a gate input, not prose.  Binding it
    # here also binds it in decisions[].detail_hash and report_ref.inline.
    "counterexample",
)
CROSSCHECK_KEYS = ("pass", "checks", "ran")
AXIOM_KEYS = ("ok", "custom_axioms", "native_decide", "bv_decide",
              "bv_decide_allowed")
SVA_OUT_OF_SCOPE = (
    "assertion macros are stripped by Yosys 0.71; no SVA survives into the "
    "pinned netlist"
)
# Generated artifacts are never signoff *inputs*, even when tracked in git.
GENERATED_DIR_NAMES = frozenset({"gen", ".lake", "build", "__pycache__"})
GENERATED_FILE_NAMES = frozenset({"signoff.json", "report.json", "report.md",
                                  "report.junit.xml"})
# Issue #74: dashboard exports are advisory artifacts, never signoff inputs.
# The .sarif suffix covers any --sarif destination, including one written into
# an include_dir; report.junit.xml is the default --junit name.
GENERATED_SUFFIXES = (".vcd", ".pyc", ".sarif")
# Issue #53: X/CDC counterexample triage.  Purely additive to the body.
TRIAGE_KIND = "rtllink.triage"
TRIAGE_STATUSES = ("accepted", "real-defect", "out-of-scope")
SHA256_PATTERN = re.compile(r"^[0-9a-f]{64}$")
# Issue #57: one aggregate document over N individual signoff manifests.  Its
# own policy is separate from ``signoff-v1``; each manifest keeps that policy
# and the 0/1/2/3 exit vocabulary unchanged.
MATRIX_KIND = "rtllink.signoff-matrix"
MATRIX_POLICY = "matrix-v1"
# Issue #59: external SVA evidence (not a Lean proof).  The evidence document
# hashes the tool's log/coverage files; a waiver is a *declared* non-goal with
# a reason and an alternative procedure, never a silent OUT_OF_SCOPE PASS.
SVA_EVIDENCE_KIND = "rtllink.sva-evidence"
SVA_WAIVER_KIND = "rtllink.sva-waiver"
SVA_RESULTS = ("PASS", "FAIL", "UNKNOWN", "TIMEOUT", "ERROR")
SVA_WAIVER_STATUS = "out-of-scope"
# Issue #62: a kernel-typechecked GenA.step ~ GenB.step theorem is evidence,
# not a claim that Yosys / the patch / the shim / the emitter are correct.  A
# fixture proof is allowed but always recorded and surfaced as a note; a real
# second independent image needs an explicit contract declaration and re-pin.
LEAN_EQUIV_KIND = "rtllink.lean-equivalence"
LEAN_EQUIV_STATUSES = ("KERNEL_TYPECHECKED", "UNVERIFIED")
LEAN_EQUIV_PROOF_KINDS = ("fixture", "independent-image")
LEAN_EQUIV_TCB_ID = "TCB-LEAN-EQUIV"
LEAN_EQUIV_DECLARATIONS = (
    "lean_equivalence_required",
    "lean_equivalence_theorem",
    "lean_equivalence_module",
    "lean_equivalence_independent_image_required",
    "lean_equivalence_first_image",
)
# Issue #156 Task 2: sv2v + Yosys read_verilog vs slang emitted-model kernel
# equivalence.  Additive optional evidence (attached by CI, verified whenever
# present); the historical #62/#145 gate above is unchanged.
FRONTEND_EQUIV_KIND = "rtllink.frontend-equivalence"
FRONTEND_EQUIV_STATUSES = ("KERNEL_TYPECHECKED", "UNVERIFIED")
FRONTEND_EQUIV_PROOF_KINDS = ("frontend-independent-image",)
FRONTEND_EQUIV_TCB_ID = "TCB-FRONTEND-EQUIV"
FRONTEND_EQUIV_DECLARATIONS = (
    "lean_equivalence_frontend_required",
    "lean_equivalence_frontend_theorem",
    "lean_equivalence_frontend_theorems",
    "lean_equivalence_frontend_module",
    "lean_equivalence_frontend_lean_sha256",
    "lean_equivalence_frontend_images",
)
# Issue #156 Task 3: explicit clr_i=1 one-step characterization for the three
# unmodified emitted models.  Additive optional evidence (attached by CI,
# verified whenever present); the existing #62/#145 and Task 2 gates are
# unchanged.
CLR_CONDITION_KIND = "rtllink.clr-condition"
CLR_CONDITION_STATUSES = ("KERNEL_TYPECHECKED", "UNVERIFIED")
CLR_CONDITION_PROOF_KINDS = ("unmodified-emitted-model-clr",)
CLR_CONDITION_TCB_ID = "TCB-CLR-CONDITION"
CLR_CONDITION_DECLARATIONS = (
    "lean_equivalence_clr_required",
    "lean_equivalence_clr_theorem",
    "lean_equivalence_clr_theorems",
    "lean_equivalence_clr_module",
    "lean_equivalence_clr_lean_sha256",
    "lean_equivalence_clr_images",
)
# Issue #156 Task 4 (second half): generic refinement/spec-transfer layer and
# concrete connection from the legacy adapted-netlist functional specification
# to the three unmodified emitted models.  Additive optional evidence.
SPEC_CONNECTION_KIND = "rtllink.spec-connection"
SPEC_CONNECTION_STATUSES = ("KERNEL_TYPECHECKED", "UNVERIFIED")
SPEC_CONNECTION_PROOF_KINDS = ("spec-transfer-connection",)
SPEC_CONNECTION_TCB_ID = "TCB-SPEC-CONNECTION"
SPEC_CONNECTION_DECLARATIONS = (
    "lean_equivalence_spec_connection_required",
    "lean_equivalence_spec_connection_theorem",
    "lean_equivalence_spec_connection_theorems",
    "lean_equivalence_spec_connection_module",
    "lean_equivalence_spec_connection_lean_sha256",
    "lean_equivalence_spec_connection_images",
    "lean_equivalence_spec_connection_legacy",
)
# Issue #63: a large-block bv_decide proof is evidence, not a claim that Yosys /
# the patch / the shim / the emitter / the Python sampler are correct.  The
# contract opts in to gating; every check-in fixture stays visible as a note.
BV_DECIDE_KIND = "rtllink.bv-decide-proof"
BV_DECIDE_STATUSES = ("KERNEL_TYPECHECKED", "UNVERIFIED")
BV_DECIDE_PROOF_KINDS = ("fixture", "scale-opt-in")
BV_DECIDE_TCB_ID = "TCB-BV-DECIDE"
BV_DECIDE_DECLARATIONS = (
    "bv_decide_required",
    "bv_decide_theorem",
    "bv_decide_theorems",
    "bv_decide_module",
    "bv_decide_axioms",
)
# Lean emits `_native.bv_decide.ax_1_5` (older toolchains) or a theorem-scoped
# `<theorem>._native.bv_decide.ax_1_6` (v4.36.0).  Only these certificate axioms
# may be declared as bv_decide output; `sorryAx` and hand-written axioms are
# rejected by the gate.
BV_DECIDE_GENERATED_AXIOM = re.compile(
    r"^(?:[A-Za-z_][A-Za-z0-9_'.]*\.)?_native\.bv_decide\.ax_[0-9]+(?:_[0-9]+)*$")
# Issue #58: direct lowering of a single-clock / two-valued SVA subset into
# Lean propositions.  Unlike #59 (external tool result) this is a *proof*
# attestation, but still evidence: the SVA-to-Lean lowering and the Lean kernel
# are registered in the TCB.  An antecedent-reach witness is mandatory for a
# non-vacuous verdict; a fixture is allowed but always visible as a note.
SVA_LEAN_KIND = "rtllink.sva-lean-proof"
SVA_LEAN_WITNESS_KIND = "rtllink.sva-lean-witness"
SVA_LEAN_STATUSES = ("KERNEL_TYPECHECKED", "UNVERIFIED", "WITNESS_MISSING",
                     "VACUOUS")
SVA_LEAN_PROOF_KINDS = ("fixture", "rtl-subset-opt-in")
SVA_LEAN_TCB_ID = "TCB-SVA-LEAN"
SVA_LEAN_DECLARATIONS = (
    "sva_lean_required",
    "sva_lean_theorem",
    "sva_lean_theorems",
    "sva_lean_module",
)
# The lowering itself lives here rather than in emit_lean.py because that
# module is SHA-256 pinned by every bundled contract's frozen_hashes: editing
# it would invalidate existing sign-off manifests.  It still uses the emitter's
# PORT_ATOMS table -- there is no second signal map.
SVA_LEAN_MODULE = "RTLLink.Spec.SvaLeanFixture"
SVA_LEAN_PORTS = ("req_i", "ready_i", "sel_i", "req_chk_i")
SVA_LEAN_OPERATORS = ("!", "||", "|->", "##1")
SVA_LEAN_SUBSET = {
    "single_clock": True,
    "two_valued": True,
    "disable_iff": False,
    "past_operator": False,
    "variable_delay": False,
    "operators": list(SVA_LEAN_OPERATORS),
}
_SVA_IMPLIES = re.compile(
    r"^([A-Za-z_][A-Za-z0-9_]*)\s*\|->\s*(##1\s+)?"
    r"([A-Za-z_][A-Za-z0-9_]*)$")
_SVA_NOT_OR = re.compile(
    r"^!\s*([A-Za-z_][A-Za-z0-9_]*)\s*\|\|\s*([A-Za-z_][A-Za-z0-9_]*)$")

# Issue #100: opt-in extension used only by `spec --sva`.  The #58 fixture
# keeps the original operators/subset, so its evidence contract is untouched.
_SVA_IDENT = r"[A-Za-z_][A-Za-z0-9_]*"
_SVA_PLAIN = re.compile(r"^" + _SVA_IDENT + r"$")
_SVA_PAST = re.compile(
    r"^\$past\(\s*(" + _SVA_IDENT + r")\s*(?:,\s*([0-9]+)\s*)?\)$")
_SVA_EDGE = re.compile(r"^\$(rose|fell|stable)\(\s*(" + _SVA_IDENT + r")\s*\)$")
_SVA_DELAY1 = re.compile(r"^##1\s+(.+)$")
_SVA_DELAY_FIXED = re.compile(r"^##\s*([0-9]+)\s+(.+)$")
_SVA_DELAY_RANGE = re.compile(r"^##\s*\[\s*([0-9]+)\s*:\s*([0-9]+)\s*\]\s+(.+)$")
# Issue #156 Task 5: bounded fixed/bounded-range delays only.  Larger values
# are refused rather than silently expanded into a huge proof obligation.
SVA_MAX_DELAY = 8
_SVA_BODY = re.compile(r"^(.+?)\s*(\|->|\|=>|\|\|)\s*(.+)$")
_SVA_OUT_OF_SUBSET = (
    ("disable iff", re.compile(r"\bdisable\s+iff\b", re.IGNORECASE)),
    ("multi-clock", re.compile(r"@\s*\(?\s*(?:posedge|negedge)\b", re.IGNORECASE)),
    ("four-valued", re.compile(r"(?<![A-Za-z0-9_$])[xz?](?![A-Za-z0-9_$])",
                               re.IGNORECASE)),
)


def sva_signal_map(ports: Any) -> dict[str, str]:
    """Map RTL ports to the emitter's Lean atoms (``emit_lean.PORT_ATOMS``).

    This is intentionally not a fresh naming scheme: the same table feeds
    ``PpcLargeImage.bit_ast`` and the generated models, so a witness naming
    ``req_i`` must refer to the Lean ``req`` field.  Multi-bit ports (``data``)
    and clock/reset are outside the two-valued fixture subset.
    """
    from .emit_lean import PORT_ATOMS
    if not isinstance(ports, (list, tuple)) or not ports:
        raise ConfigError("SVA signal map must list RTL ports")
    mapping: dict[str, str] = {}
    for port in sorted(ports):
        if port not in SVA_LEAN_PORTS:
            raise ConfigError(f"SVA port {port!r} is outside the two-valued "
                              "fixture subset")
        mapping[port] = PORT_ATOMS[port]
    if len(set(mapping.values())) != len(mapping):
        raise ConfigError("SVA signal map collapses two RTL ports onto one Lean atom")
    return mapping


def _sva_operand(raw: Any) -> dict[str, Any]:
    """Parse one issue #100 operand; ports still come from ``sva_signal_map``.

    An operand is a plain two-valued port or one of ``$past(port[,n])`` with
    n = 1/2, ``$rose``, ``$fell`` or ``$stable``.  Nothing here names a new
    signal: the delayed/edge views are expanded in the generated Lean file
    from the emitter's ``step``-aligned frames.
    """
    if not isinstance(raw, str):
        raise ConfigError("SVA operand must be a string")
    text = " ".join(raw.split())
    if _SVA_PLAIN.fullmatch(text):
        operand = {"op": "atom", "port": text, "n": 0, "text": text}
    else:
        match = _SVA_PAST.fullmatch(text)
        if match is not None:
            port, cycles = match.groups()
            count = 1 if cycles is None else int(cycles)
            if count not in (1, 2):
                raise ConfigError(
                    f"SVA property outside the subset ($past supports only "
                    f"1 or 2 cycles): {text!r}")
            operand = {"op": "past", "port": port, "n": count, "text": text}
        else:
            match = _SVA_EDGE.fullmatch(text)
            if match is None:
                raise ConfigError(f"SVA property outside the subset: {text!r}")
            op, port = match.groups()
            operand = {"op": op, "port": port, "n": 1, "text": text}
    sva_signal_map([operand["port"]])
    return operand


def _vet_extended_sva(text: str) -> None:
    """Fail closed on constructs the two-valued single-clock subset cannot model."""
    for label, pattern in _SVA_OUT_OF_SUBSET:
        if pattern.search(text):
            raise ConfigError(f"SVA property outside the subset ({label}): {text!r}")


def _parse_sva_rhs_delay(right: str, full: str) -> tuple[str, int, int, bool, bool]:
    """Parse an optional bounded ``##N`` / ``##[m:n]`` RHS delay connection.

    Returns ``(operand_text, delay_min, delay_max, explicit, range_form)``.
    Only finite, non-negative delays up to ``SVA_MAX_DELAY`` are accepted;
    unbounded, reversed, malformed and over-limit forms fail closed.
    """
    if not right.startswith("##"):
        return right, 0, 0, False, False
    match = _SVA_DELAY_RANGE.fullmatch(right)
    if match is not None:
        low_s, high_s, rest = match.groups()
        low, high = int(low_s), int(high_s)
        if low > high:
            raise ConfigError(
                f"SVA property outside the subset (reversed delay range "
                f"##[{low}:{high}]): {full!r}")
        if high > SVA_MAX_DELAY:
            raise ConfigError(
                f"SVA property outside the subset (bounded delay exceeds "
                f"##{SVA_MAX_DELAY}): {full!r}")
        return rest.strip(), low, high, True, True
    match = _SVA_DELAY_FIXED.fullmatch(right)
    if match is not None:
        count_s, rest = match.groups()
        count = int(count_s)
        if count > SVA_MAX_DELAY:
            raise ConfigError(
                f"SVA property outside the subset (bounded delay exceeds "
                f"##{SVA_MAX_DELAY}): {full!r}")
        return rest.strip(), count, count, True, False
    raise ConfigError(
        f"SVA property outside the subset (unsupported or unbounded delay "
        f"syntax): {full!r}")


def _sva_property(raw: Any, *, extended: bool = False) -> dict[str, Any]:
    """Lower one textual property; refuse anything outside the subset.

    Default (``extended=False``) is the byte-identical #58/#72 lowering.  The
    ``extended`` opt-in adds ``|=>` and the bounded past/edge operators for
    ``spec --sva``; both paths use the very same ``sva_signal_map``.
    """
    if not isinstance(raw, str) or not raw.strip():
        raise ConfigError("SVA property must be a non-empty string")
    text = " ".join(raw.split())
    if not extended:
        match = _SVA_IMPLIES.match(text)
        if match is not None:
            left, delay, right = match.groups()
            kind = "implies_delay1" if delay else "implies"
            antecedent, consequent = left, right
        else:
            match = _SVA_NOT_OR.match(text)
            if match is None:
                raise ConfigError(f"SVA property outside the subset: {text!r}")
            antecedent, consequent = match.groups()
            kind, delay = "not_or", None
        signals = sva_signal_map([antecedent, consequent])
    else:
        _vet_extended_sva(text)
        match = _SVA_BODY.fullmatch(text)
        if match is None:
            raise ConfigError(f"SVA property outside the subset: {text!r}")
        left, op, right = (part.strip() for part in match.groups())
        delay_min = delay_max = 0
        explicit_delay = False
        range_form = False
        if op == "||":
            if not left.startswith("!"):
                raise ConfigError(f"SVA property outside the subset: {text!r}")
            antecedent, consequent = left[1:].strip(), right
            kind = "not_or"
        else:
            antecedent = left
            consequent, low, high, explicit_delay, range_form = _parse_sva_rhs_delay(
                right, text)
            if op == "|=>":
                # Non-overlapping `|=>` is the base delay 1; an explicit RHS
                # delay (e.g. `|=> ##2 q`) adds to that base (total 3).
                delay_min, delay_max = 1 + low, 1 + high
                kind = "consec"
            else:
                delay_min, delay_max = low, high
                if not explicit_delay:
                    kind = "implies"
                elif range_form:
                    kind = "implies_delay_range"
                elif delay_min == delay_max == 1:
                    kind = "implies_delay1"
                else:
                    kind = "implies_delay"
        ant = _sva_operand(antecedent)
        cons = _sva_operand(consequent)
        signals = sva_signal_map([ant["port"], cons["port"]])

        def tag(operand: dict[str, Any]) -> str:
            atom = signals[operand["port"]]
            if operand["op"] == "atom":
                return atom
            if operand["op"] == "past":
                return f"{atom}_past{operand['n']}"
            return f"{atom}_{operand['op']}"

        name = "sva_" + tag(ant)
        name += "_not_or" if kind == "not_or" else (
            "_consec" if kind == "consec" else "_imply")
        name += "_" + tag(cons)
        # Legacy `##1` and `|=>` names stay byte-identical.  Explicit delays
        # always carry a suffix so `|=>` and `|=> ##0` cannot collide.
        if kind == "implies_delay1":
            name += "_delay1"
        elif explicit_delay and kind != "not_or":
            if range_form:
                name += f"_delay{delay_min}_{delay_max}"
            elif delay_min == delay_max:
                name += f"_delay{delay_min}"
            else:
                name += f"_delay{delay_min}_{delay_max}"
        name += "_witness"
        return {
            "text": text,
            "kind": kind,
            "antecedent": ant["port"],
            "consequent": cons["port"],
            "antecedent_expr": ant["text"],
            "consequent_expr": cons["text"],
            "antecedent_operand": ant,
            "consequent_operand": cons,
            "delay": delay_min if delay_min == delay_max else None,
            "delay_min": delay_min,
            "delay_max": delay_max,
            "consecutive": kind == "consec",
            "def": name.removesuffix("_witness"),
            "theorem": name,
        }
    name = "sva_" + signals[antecedent] + ("_not" if kind == "not_or" else "")
    name += "_or" if kind == "not_or" else "_imply"
    name += "_" + signals[consequent]
    name += "_delay1" if kind == "implies_delay1" else ""
    name += "_witness"
    return {
        "text": text,
        "kind": kind,
        "antecedent": antecedent,
        "consequent": consequent,
        "delay": 1 if kind == "implies_delay1" else 0,
        "def": name.removesuffix("_witness"),
        "theorem": name,
    }


def emit_sva_lean(properties: Any, *,
                  module: str = SVA_LEAN_MODULE) -> dict[str, Any]:
    """Lower the tiny SVA subset into one kernel-typecheckable Lean fixture.

    The antecedent-reach witness is an explicit theorem argument: without a
    frame where the antecedent holds (and, for ``##1``, a next frame where the
    consequent holds) no property is claimed.  The returned ``signal_map`` is
    derived from the emitter's ``PORT_ATOMS`` and is what evidence must bind.
    """
    if not isinstance(properties, (list, tuple)) or not properties:
        raise ConfigError("SVA lowering needs at least one property")
    lowered = [_sva_property(item) for item in properties]
    if len({item["theorem"] for item in lowered}) != len(lowered):
        raise ConfigError("SVA properties must have distinct theorem names")
    if not isinstance(module, str) or not module:
        raise ConfigError("SVA Lean module must be a non-empty string")
    parts = module.split(".")
    if any(not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", part) for part in parts):
        raise ConfigError(f"unsafe SVA Lean module name: {module!r}")
    ports = sorted({name for item in lowered
                    for name in (item["antecedent"], item["consequent"])})
    signals = sva_signal_map(ports)
    lines = [
        "/-!",
        "  Fixture for issue #58 (Phase C): single-clock, two-valued SVA subset.",
        "  Generated by signoff.emit_sva_lean; DO NOT EDIT.",
        "  The signal map is emit_lean.PORT_ATOMS, the same RTL port -> Lean atom",
        "  table used by the frozen-image emitters.  Every theorem below needs",
        "  an explicit antecedent-reach witness; vacuity is not a proof.",
        "  Non-goals: multiple clocks, X/4-value, $past/$stable/$rose/$fell,",
        "  variable delays, disable iff and the real RTL assertion assets.",
        "-/",
        "",
        "set_option autoImplicit false",
        "",
        f"namespace {module}",
        "",
        "/-- Emitter signal map: " + ", ".join(
            f"RTL `{port}` -> Lean `{atom}`" for port, atom in signals.items()
        ) + ".  Both are 2-valued `Bool`; the clock is implicit (one frame/cycle). -/",
        "structure Frame where",
    ]
    for port, atom in signals.items():
        lines += [
            f"  /-- emitter atom `{atom}` (RTL `{port}`). -/",
            f"  {atom} : Bool",
        ]
    lines += [
        "",
        "abbrev Trace := Nat → Frame",
        "",
        "/-- `!p || q`: the two-valued body of `p |-> q`. -/",
        "def sva_not_or (p q : Bool) : Prop := p = false ∨ q = true",
        "",
    ]

    def frame(text: str, cycle: str) -> str:
        """Render `sig @ cycle` with the emitter atom names."""
        at = cycle if " " not in cycle else f"({cycle})"
        return f"(tr {at}).{signals[text]}"

    for item in lowered:
        when = "t + 1" if item["delay"] else "t"
        lines += [
            f"/-- `{item['text']}` at cycle t (single clock). -/",
            f"def {item['def']} (tr : Trace) (t : Nat) : Prop :=",
            f"  sva_not_or {frame(item['antecedent'], 't')} "
            f"{frame(item['consequent'], when)}",
            "",
        ]
    for item in lowered:
        when = "w + 1" if item["delay"] else "w"
        lines += [
            "/-- Witness: the antecedent is reached at w and the consequent",
            f"    holds at {when}; without it this theorem",
            "    is inapplicable (a vacuous property is not a proof). -/",
            f"theorem {item['theorem']}",
            "    (tr : Trace) (w : Nat)",
            f"    (hant : {frame(item['antecedent'], 'w')} = true)",
            f"    (hcons : {frame(item['consequent'], when)} = true) :",
            f"    {item['def']} tr w := by",
            f"  unfold {item['def']} sva_not_or",
            "  simp [hant, hcons]",
            "",
        ]
    lines += [f"end {module}", ""]
    return {
        "module": module,
        "signal_map": signals,
        "subset": dict(SVA_LEAN_SUBSET),
        "properties": lowered,
        "operators": sorted({op for op in SVA_LEAN_OPERATORS
                             if any(op in item["text"] for item in lowered)}),
        "lean": "\n".join(lines),
    }


# ---------------------------------------------------------------------------
# Canonical encoding / hashes
# ---------------------------------------------------------------------------

def canonical(value: Any) -> str:
    """One canonical JSON encoding, shared by digest, pins and detail hashes."""
    return json.dumps(value, sort_keys=True, separators=(",", ":"),
                      ensure_ascii=False)


def canonical_hash(value: Any) -> str:
    return hashlib.sha256(canonical(value).encode("utf-8")).hexdigest()


def bytes_sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def file_sha256(path: Path) -> str | None:
    try:
        return bytes_sha256(Path(path).read_bytes())
    except OSError:
        return None


# ---------------------------------------------------------------------------
# TCB specification registry (issue #187)
# ---------------------------------------------------------------------------
#
# The registry is the single source of truth for the *meaning* of every TCB ID
# that ``body.tcb`` may contain.  The manifest projects the specs for the IDs
# it actually references into ``body.tcb_spec`` (inside the manifest digest);
# verify() recomputes the registry hash and each entry instead of trusting the
# body.  Existing ``body.tcb`` entries and their gate meaning are untouched.

TCB_SPEC_SCHEMA_VERSION = 1


def _tcb_spec(identifier: str, *, guarantees: list[str],
              non_guarantees: list[str], assumptions: list[str]) -> dict[str, Any]:
    entry = {
        "id": identifier,
        "version": "1",
        "guarantees": list(guarantees),
        "non_guarantees": list(non_guarantees),
        "assumptions": list(assumptions),
    }
    entry["spec_sha256"] = canonical_hash(entry)
    return entry


_TCB_SPEC_DEFINITIONS = (
    _tcb_spec(
        "TCB-YOSYS-JSON",
        guarantees=[
            "The pinned Yosys JSON serialization is the netlist representation "
            "consumed by inventory and gen; the manifest binds its image SHA-256 "
            "and contract pin.",
        ],
        non_guarantees=[
            "That Yosys translates SystemVerilog into JSON correctly.",
            "That unsupported or unmodeled SystemVerilog constructs are covered.",
            "That the pinned Yosys version is free of implementation defects.",
        ],
        assumptions=[
            "The pinned Yosys image and netlist JSON correspond to the declared "
            "design inputs and contract pins.",
        ],
    ),
    _tcb_spec(
        "TCB-PATCH-SHIM",
        guarantees=[
            "The storage flattening patch and vbits shim are pinned by frozen "
            "hashes and applied to produce the adapted netlist under test.",
        ],
        non_guarantees=[
            "That the patch or shim preserves intended upstream behaviour beyond "
            "the pinned claims.",
            "That the adapted netlist equals an unpatched upstream implementation.",
        ],
        assumptions=[
            "The patch and shim files match contract frozen_hashes and the "
            "pinned netlist image was produced from them.",
        ],
    ),
    _tcb_spec(
        "TCB-EMITTER-P1-P9",
        guarantees=[
            "The generic emitter's recognition and lowering rules P1-P9 translate "
            "the pinned netlist image into the generated Lean model for the "
            "declared configuration; the pipeline runs the emitter golden check "
            "and crosscheck.",
        ],
        non_guarantees=[
            "That emitter laws P1-P9 are formally verified in this manifest.",
            "That semantic gaps between Yosys cells and emitted Lean are excluded.",
        ],
        assumptions=[
            "The generated Lean model is a trusted input to the kernel proof and "
            "is bound by its recorded module SHA-256 / frozen hashes.",
        ],
    ),
    _tcb_spec(
        "TCB-KERNEL",
        guarantees=[
            "The pinned Lean toolchain's kernel type-checks the recorded proof "
            "module and theorem declarations; the audit records #print axioms "
            "results against the allowed axiom whitelist and KERNEL_TYPECHECKED "
            "status.",
        ],
        non_guarantees=[
            "Consistency or soundness of Lean's logic or of the allowed axioms.",
            "Absence of implementation bugs in the Lean kernel, compiler, runtime "
            "or toolchain.",
            "Integration of an external verified kernel or any TCB reduction; no "
            "verified kernel is integrated and none is claimed.",
        ],
        assumptions=[
            "Lean kernel soundness and the accepted axiom set (for bundled "
            "proofs propext, Classical.choice and Quot.sound, plus declared "
            "bv_decide-generated axioms only where the policy allows them) are "
            "trusted assumptions of the methodology.",
        ],
    ),
    _tcb_spec(
        "TCB-LEAN-EQUIV",
        guarantees=[
            "Two pinned emitted models (or a recorded fixture pair) are the "
            "inputs to the recorded step/out equivalence proof; the Lean kernel "
            "checks the named theorem and verify-signoff re-reads model, "
            "evidence and theorem bytes.",
        ],
        non_guarantees=[
            "Yosys, patch, shim, frontend parser, JSON or emitter correctness.",
            "That a fixture proof establishes a real second independent image.",
            "Any property beyond the recorded theorem statement.",
        ],
        assumptions=[
            "Image SHA-256 pins and proven theorem names match the recorded "
            "evidence and manifest.",
        ],
    ),
    _tcb_spec(
        "TCB-FRONTEND-EQUIV",
        guarantees=[
            "The pinned sv2v/read_verilog and slang emitted models are compared "
            "over the recorded theorem statements; the Lean kernel checks those "
            "theorems and observed axioms are recorded against the whitelist.",
        ],
        non_guarantees=[
            "Frontend, sv2v or slang implementation correctness.",
            "Exact raw init equality where the evidence records that it does not "
            "hold.",
            "That flow-level independence equals an independently implemented "
            "frontend.",
        ],
        assumptions=[
            "Three image SHA-256 pins, model and evidence bytes, and recorded "
            "theorem declarations match the checked-in artifacts.",
        ],
    ),
    _tcb_spec(
        "TCB-CLR-CONDITION",
        guarantees=[
            "The recorded clr_i=1 one-step theorem statements over the three "
            "unmodified emitted models are kernel-typechecked; verify re-reads "
            "image, model and Lean bytes and theorem declarations.",
        ],
        non_guarantees=[
            "That clr_i clears or flushes FIFO storage or matches an abstract "
            "flush specification.",
            "Properties outside the clr_i=1 one-step equations, including other "
            "parameters, X/Z or timing.",
        ],
        assumptions=[
            "Three image/model pins and the recorded theorem list match the "
            "checked-in artifacts.",
        ],
    ),
    _tcb_spec(
        "TCB-SPEC-CONNECTION",
        guarantees=[
            "The generic refinement/spec-transfer layer and concrete connections "
            "from the pinned legacy functional specification to the three "
            "emitted models are kernel-typechecked for the recorded theorem "
            "statements and assumptions.",
        ],
        non_guarantees=[
            "clr_i=1, reset-time storage behaviour, import-level legacy bridging "
            "or parameters outside the recorded invariant-restricted transfer.",
            "That the legacy specification is a correct implementation contract "
            "by itself.",
        ],
        assumptions=[
            "Pinned image/model/legacy file hashes, theorem declarations and the "
            "axiom whitelist match the evidence.",
        ],
    ),
    _tcb_spec(
        "TCB-BV-DECIDE",
        guarantees=[
            "The recorded bv_decide obligations are checked by Lean's bv_decide "
            "(SAT/LRAT certificate) and generated certificate axioms are recorded "
            "in the attestation and theorem declarations.",
        ],
        non_guarantees=[
            "That the SAT solver or LRAT checker has no defects beyond Lean's "
            "certificate checking.",
            "That Python crosscheck sampling is exhaustive or an independent "
            "proof.",
            "Obligation decomposition or certificate encoding correctness beyond "
            "the recorded checker acceptance.",
        ],
        assumptions=[
            "Lean's bv_decide certificate checking and the pinned generated "
            "axiom names/attestation are trusted for this evidence.",
        ],
    ),
    _tcb_spec(
        "TCB-SVA-LEAN",
        guarantees=[
            "signoff.emit_sva_lean lowers only the documented single-clock, "
            "two-valued SVA subset into a Lean fixture; the Lean kernel "
            "type-checks the recorded theorem with its antecedent-reach witness.",
        ],
        non_guarantees=[
            "The real RTL assertion set or any SVA construct outside the "
            "documented subset.",
            "That an unreached or vacuous property constitutes a proof; witness "
            "absence or vacuity is UNRESOLVED.",
        ],
        assumptions=[
            "The emitter PORT_ATOMS signal map, lowering code and Lean kernel "
            "are trusted even though their bytes are bound by evidence hashes.",
        ],
    ),
)

TCB_SPEC_REGISTRY: dict[str, dict[str, Any]] = {
    entry["id"]: entry for entry in _TCB_SPEC_DEFINITIONS
}
TCB_SPEC_REGISTRY_SHA256 = canonical_hash(TCB_SPEC_REGISTRY)


def project_tcb_spec(tcb: Any) -> dict[str, Any]:
    """Project the registry specs referenced by ``body.tcb`` (issue #187)."""
    if not isinstance(tcb, list):
        raise ConfigError("invalid tcb: expected a list")
    referenced: set[str] = set()
    for entry in tcb:
        if not isinstance(entry, dict) or not isinstance(entry.get("id"), str):
            raise ConfigError("invalid tcb: every entry needs a string id")
        identifier = entry["id"]
        if identifier not in TCB_SPEC_REGISTRY:
            raise ConfigError(
                f"tcb_spec_unknown_id: TCB id {identifier!r} is not registered")
        referenced.add(identifier)
    return {
        "schema_version": TCB_SPEC_SCHEMA_VERSION,
        "registry_sha256": TCB_SPEC_REGISTRY_SHA256,
        "entries": [TCB_SPEC_REGISTRY[identifier]
                    for identifier in sorted(referenced)],
    }


def verify_tcb_spec(body: dict[str, Any]) -> list[str]:
    """Recompute ``body.tcb_spec`` constraints; return verify() error tokens.

    A manifest without ``tcb_spec`` predates issue #187 and stays verifiable
    (backward compatibility).  When present, shape, registry hash, referenced
    ID set and every entry (including spec_sha256) are re-derived.
    """
    if "tcb_spec" not in body:
        return []
    spec = body.get("tcb_spec")
    if not isinstance(spec, dict):
        return ["tcb_spec_invalid"]
    entries = spec.get("entries")
    if (spec.get("schema_version") != TCB_SPEC_SCHEMA_VERSION
            or not isinstance(entries, list)
            or not isinstance(spec.get("registry_sha256"), str)):
        return ["tcb_spec_invalid"]
    errors: list[str] = []
    if spec["registry_sha256"] != TCB_SPEC_REGISTRY_SHA256:
        errors.append("tcb_spec_registry_mismatch")
    tcb = body.get("tcb")
    referenced: list[str] = []
    if not isinstance(tcb, list) or not tcb:
        errors.append("tcb_spec_invalid")
    else:
        for entry in tcb:
            identifier = entry.get("id") if isinstance(entry, dict) else None
            if not isinstance(identifier, str) or not identifier:
                errors.append("tcb_spec_invalid")
                continue
            if identifier not in TCB_SPEC_REGISTRY:
                errors.append(f"tcb_spec_unknown_id:{identifier}")
            referenced.append(identifier)
    entry_ids: list[str] = []
    seen: set[str] = set()
    for entry in entries:
        if not isinstance(entry, dict) or not isinstance(entry.get("id"), str):
            errors.append("tcb_spec_invalid")
            continue
        identifier = entry["id"]
        if identifier in seen:
            errors.append(f"tcb_spec_duplicate_id:{identifier}")
            continue
        seen.add(identifier)
        entry_ids.append(identifier)
        expected = TCB_SPEC_REGISTRY.get(identifier)
        if expected is None:
            errors.append(f"tcb_spec_unknown_id:{identifier}")
            continue
        if entry.get("spec_sha256") != expected["spec_sha256"]:
            errors.append(f"tcb_spec_sha256_mismatch:{identifier}")
        elif canonical(entry) != canonical(expected):
            errors.append(f"tcb_spec_entry_mismatch:{identifier}")
    referenced_set = set(referenced)
    for identifier in sorted(referenced_set):
        if identifier in TCB_SPEC_REGISTRY and identifier not in seen:
            errors.append(f"tcb_spec_missing_entry:{identifier}")
    for identifier in sorted(seen):
        if identifier not in referenced_set:
            errors.append(f"tcb_spec_unexpected_entry:{identifier}")
    return errors


def _one_line(value: Any) -> str:
    return " ".join(str(value).split())


# ---------------------------------------------------------------------------
# Signoff inputs (issue #47): the local files that produced the netlist
# ---------------------------------------------------------------------------

def _is_generated_rel(rel: str) -> bool:
    """True for generated artifacts (gen/, signoff.json, VCD, .lake, ...)."""
    parts = PurePosixPath(rel).parts
    name = parts[-1] if parts else ""
    return (name in GENERATED_FILE_NAMES or name.endswith(GENERATED_SUFFIXES)
            or any(part in GENERATED_DIR_NAMES for part in parts[:-1]))


def _repo_relative(path: Path, root: Path) -> str | None:
    """A stable repo-root-relative posix path, or None if outside *root*."""
    try:
        return Path(path).resolve().relative_to(Path(root).resolve()).as_posix()
    except (OSError, ValueError):
        return None


def _vcd_root(cfg: Any, inputs_root: Path) -> Path:
    """Root used for the generated VCD path in a manifest.

    Designs inside the tool checkout keep the historical checkout-relative
    path; standalone projects (#85) name it relative to their design dir.
    """
    example_dir = Path(cfg.example_dir).resolve()
    tool_root = Path(getattr(cfg, "root", inputs_root)).resolve()
    return tool_root if example_dir.is_relative_to(tool_root) else example_dir


def _path_like(value: Any) -> bool:
    """Only plain relative path strings are interpretable as input files."""
    return (isinstance(value, str) and bool(value) and "\n" not in value
            and " " not in value and "/" in value)


def _input_paths(cfg: Any, contract: dict[str, Any], root: Path) -> list[str]:
    """Sorted repo-relative paths of every file that feeds the netlist.

    ``design.sources`` / ``design.shims`` / ``include_dirs`` are resolved under
    the example directory; the patch / shim / build script come from the
    contract (or its frozen pins) and every ``scripts/build-*.sh`` is included.
    Only path-shaped source_pin values are used: prose such as
    ``prim_fifo_async``'s enumerated shim notes is not a file.
    """
    # An explicit [signoff] inputs_root also re-bases design.sources / shims /
    # include_dirs; the default keeps the historical design-relative meaning.
    base = Path(getattr(cfg, "source_base", cfg.example_dir)).resolve()
    root = Path(root).resolve()
    found: set[str] = set()

    def add(path: Path, *, explicit: bool = False) -> None:
        rel = _repo_relative(path, root)
        if rel is None or _is_generated_rel(rel):
            if explicit:
                raise ConfigError(
                    f"input_hash_mismatch: signoff input is not a normal file "
                    f"inside {root}: {path}")
            return
        found.add(rel)

    for raw in [*list(cfg.sources), *list(cfg.shims)]:
        if isinstance(raw, str) and raw:
            add(base / raw, explicit=True)
    for raw in list(cfg.include_dirs):
        if not isinstance(raw, str) or not raw:
            continue
        directory = base / raw
        if _repo_relative(directory, root) is None:
            raise ConfigError(
                f"input_hash_mismatch: include_dir outside repository root: {raw}")
        if directory.is_dir():
            for child in sorted(directory.rglob("*")):
                if child.is_file() and not child.is_symlink():
                    add(child)
    source_pin = contract.get("source_pin") or {}
    for key in ("patch", "shim", "build"):
        raw = source_pin.get(key)
        if _path_like(raw) and (root / raw).is_file():
            add(root / raw, explicit=True)
    frozen = contract.get("frozen_hashes") or {}
    if isinstance(frozen, dict):
        for rel in frozen:
            if not isinstance(rel, str) or not (root / rel).is_file():
                continue
            if (rel.startswith("external/opentitan/patches/")
                    or rel.startswith("external/opentitan/shim/")
                    or (rel.startswith("scripts/") and rel.endswith(".sh"))):
                add(root / rel, explicit=True)
    scripts = root / "scripts"
    if scripts.is_dir():
        for script in sorted(scripts.glob("build-*.sh")):
            if script.is_file() and not script.is_symlink():
                add(script)
    return sorted(found)


def project_inputs(cfg: Any, contract: dict[str, Any], root: Path, *,
                   strict: bool = True) -> dict[str, Any]:
    """Hash the actual netlist inputs; fail closed at signoff generation.

    A hash recorded in ``contract.frozen_hashes`` is authoritative too: a
    regenerated manifest cannot silently bless a changed patch / shim / build
    script.  ``strict=False`` is used by ``verify()`` so a missing file becomes
    a reported ``input_hash_mismatch`` instead of an exception.
    """
    root = Path(root).resolve()
    frozen = contract.get("frozen_hashes") or {}
    files = []
    for rel in _input_paths(cfg, contract, root):
        sha = file_sha256(root / rel)
        if sha is None and strict:
            raise ConfigError(f"input_hash_mismatch: missing input {rel}")
        expected = frozen.get(rel) if isinstance(frozen, dict) else None
        if strict and expected is not None and sha != expected:
            raise ConfigError(
                f"input_hash_mismatch: frozen hash mismatch for {rel}: "
                f"{sha!r} != {expected!r}")
        files.append({"path": rel, "sha256": sha})
    return {"files": files, "sha256": canonical_hash(files)}


def _watch_paths(cfg: Any, contract: Any, root: Path,
                 inputs: dict[str, Any]) -> tuple[str, ...]:
    """Paths whose uncommitted changes count as source dirty.

    Generated artifacts are excluded by construction: only signoff inputs and
    the two declaring files are watched.
    """
    paths = {entry["path"] for entry in inputs["files"]
             if isinstance(entry, dict) and isinstance(entry.get("path"), str)}
    for path in (cfg.path, cfg.contract):
        rel = _repo_relative(path, root)
        if rel is not None:
            paths.add(rel)
    return tuple(sorted(paths))


def inputs_agree_with_frozen(contract: dict[str, Any],
                             inputs: dict[str, Any]) -> bool:
    """True when every pinned source input still matches its frozen hash."""
    frozen = contract.get("frozen_hashes") or {}
    if not isinstance(frozen, dict):
        return True
    for entry in inputs.get("files", []):
        expected = frozen.get(entry.get("path"))
        if expected is not None and entry.get("sha256") != expected:
            return False
    return True


# ---------------------------------------------------------------------------
# Re-sign guard (issue #89)
# ---------------------------------------------------------------------------

# Explicit opt-in for overwriting a sibling manifest whose provenance changed.
# CLI-only: build_manifest() stays a pure projection for every other caller.
RESIGN_FLAG = "--allow-input-change"
# ``pin_sha256`` covers netlist + source + artifacts; together with ``inputs``
# and ``netlist`` it detects both a silent RTL edit and a silent re-pin.
RESIGN_FIELDS = ("inputs", "netlist", "pin_sha256")


class ResignGuardError(ConfigError):
    """Refuse to overwrite a sibling manifest with different provenance.

    Carries the machine-readable refusal reason, the changed fields and the
    exact flag a reviewer must pass.  A ConfigError subclass keeps the shared
    CLI boundary at exit 2 with no traceback.
    """

    def __init__(self, reason: str, changed: list[str], signoff: str | Path,
                 *, detail: str | None = None) -> None:
        self.reason = reason
        self.changed = list(changed)
        self.signoff = str(signoff)
        self.flag = RESIGN_FLAG
        if detail is None:
            fields = ", ".join("pins." + field for field in self.changed)
            detail = (f"{self.signoff} records different {fields} than this "
                      "manifest")
        super().__init__(f"{reason}: {detail}; pass {RESIGN_FLAG} only after "
                         "a reviewed re-synth / re-pin")

    def payload(self) -> dict[str, Any]:
        """Display-only JSON: never enters a manifest body or its digest."""
        return {
            "error": str(self),
            "reason": self.reason,
            "changed": self.changed,
            "required_flag": self.flag,
            "signoff": self.signoff,
        }


def resign_guard_projection(manifest: Any) -> dict[str, Any] | None:
    """The provenance fields the #89 guard can compare (None if absent).

    A pre-#47 sibling manifest has no ``pins.inputs``; such a field is simply
    not compared, preserving the historical manifest's verifiability (it still
    records ``netlist`` / ``pin_sha256``).  A ``pins`` object with *none* of the
    comparable fields proves no identity at all and returns ``None`` so the
    caller fails closed.
    """
    if not isinstance(manifest, dict) or not isinstance(manifest.get("body"), dict):
        return None
    pins = manifest["body"].get("pins")
    if not isinstance(pins, dict):
        return None
    projection = {field: pins[field] for field in RESIGN_FIELDS if field in pins}
    return projection or None


def check_resign_guard(signoff_path: str | Path, manifest: dict[str, Any], *,
                       allow_input_change: bool = False) -> dict[str, Any] | None:
    """Guard the write boundary of ``signoff`` / ``signoff-matrix`` (#89).

    With a sibling manifest on disk, compare its recorded input hashes and
    netlist pin against the manifest about to be written.  A difference is a
    provenance change: refuse (exit 2, no write) unless the caller explicitly
    passes ``--allow-input-change``.  Returns ``None`` for a first sign, an
    idempotent re-generation, or fields missing from a legacy manifest; with
    the flag, returns a display-only record of what was overridden.
    """
    path = Path(signoff_path)
    if not path.is_file():
        return None
    try:
        previous = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
        if allow_input_change:
            return {"signoff": str(path), "changed": ["manifest"],
                    "flag": RESIGN_FLAG, "allowed": True}
        raise ResignGuardError(
            "config:resign_manifest_invalid", ["manifest"], path,
            detail=f"cannot read {path} as a signoff manifest: {_one_line(exc)}")
    old = resign_guard_projection(previous)
    new = resign_guard_projection(manifest)
    if old is None:
        # A parseable file with no pins cannot prove provenance either: fail
        # closed like an unreadable manifest, with the same explicit opt-in.
        if allow_input_change:
            return {"signoff": str(path), "changed": ["manifest"],
                    "flag": RESIGN_FLAG, "allowed": True}
        raise ResignGuardError("config:resign_manifest_invalid", ["manifest"],
                               path, detail=f"{path} has no comparable pins")
    if new is None:
        raise ResignGuardError("config:resign_manifest_invalid", ["manifest"],
                               path, detail="new manifest has no comparable pins")
    changed = [field for field in RESIGN_FIELDS
               if field in old and field in new
               and canonical(old[field]) != canonical(new[field])]
    if not changed:
        return None
    if allow_input_change:
        return {"signoff": str(path), "changed": changed,
                "flag": RESIGN_FLAG, "allowed": True}
    reason = ("config:input_hash_mismatch" if "inputs" in changed
              else "config:source_dirty")
    raise ResignGuardError(reason, changed, path)


# ---------------------------------------------------------------------------
# Input readers
# ---------------------------------------------------------------------------

def load_report(path: str | Path) -> tuple[dict[str, Any], bytes]:
    """Read a ``check`` report; return (parsed object, exact bytes read)."""
    raw_path = Path(path)
    try:
        raw = raw_path.read_bytes()
    except OSError as exc:
        raise ConfigError(f"cannot read report: {raw_path}: {exc}") from exc
    try:
        report = json.loads(raw.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ConfigError(f"invalid report JSON: {raw_path}: {exc}") from exc
    validate_report(report, raw_path)
    return report, raw


def validate_report(report: Any, where: Any = "report") -> None:
    """Fail closed on a report that cannot be a sign-off input (exit 2)."""
    if not isinstance(report, dict):
        raise ConfigError(f"invalid report: {where} is not a JSON object")
    if report.get("schema_version") != 2:
        raise ConfigError("stale report: expected report schema_version 2, got "
                          f"{report.get('schema_version')!r}")
    code = report.get("exit_code")
    if isinstance(code, bool) or not isinstance(code, int) or code not in (0, 1, 2, 3):
        raise ConfigError(f"invalid report: exit_code {code!r}")
    summary = report.get("summary")
    if not isinstance(summary, dict) or any(
            isinstance(summary.get(s), bool) or not isinstance(summary.get(s), int)
            for s in STATUSES):
        raise ConfigError("invalid report: summary must count all statuses")
    steps = report.get("steps")
    if not isinstance(steps, list) or not steps:
        raise ConfigError("invalid report: steps must be a non-empty list")
    for step in steps:
        if (not isinstance(step, dict) or not isinstance(step.get("name"), str)
                or step.get("status") not in STATUSES
                or not isinstance(step.get("detail", {}), dict)):
            raise ConfigError("invalid report: malformed step entry")


def check_report_fresh(cfg: Any, report: dict[str, Any]) -> None:
    """Reject a report produced for a different design (exit 2)."""
    if report.get("design") != cfg.name or report.get("top") != cfg.top:
        raise ConfigError(
            f"stale report: report is for {report.get('design')!r}/"
            f"{report.get('top')!r}, design.toml says {cfg.name!r}/{cfg.top!r}")
    for step in report["steps"]:
        detail = step.get("detail") or {}
        sha = detail.get("sha256")
        if step["name"] in ("inventory", "gen") and sha is not None \
                and sha != cfg.netlist_sha256:
            raise ConfigError(
                f"stale report: {step['name']} image sha256 {sha!r} does not "
                f"match design.toml {cfg.netlist_sha256!r}")


def load_contract(cfg: Any) -> dict[str, Any]:
    path = Path(cfg.contract)
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except OSError as exc:
        raise ConfigError(f"cannot read contract: {path}: {exc}") from exc
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ConfigError(f"invalid contract JSON: {path}: {exc}") from exc
    if not isinstance(data, dict):
        raise ConfigError(f"invalid contract: {path} is not a JSON object")
    return data


# ---------------------------------------------------------------------------
# Toolchain pins (issue #51): identify the tool that made the judgement
# ---------------------------------------------------------------------------

# Three independently maintained declarations of the rtllink version.  These
# are the same three guarded by tests.test_version; signoff records a value
# only when they agree, so a stale declaration cannot be signed off.
VERSION_DECLARATIONS = (
    ("pyproject.toml", ("project", "version")),
    ("lakefile.toml", ("version",)),
    ("cli/rtllink/__init__.py", None),  # __version__ = "..."
)


def _toml_version(root: Path, rel: str, keys: tuple[str, ...]) -> str | None:
    try:
        data = tomllib.loads((root / rel).read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, ValueError):
        return None
    for key in keys:
        if not isinstance(data, dict):
            return None
        data = data.get(key)
    return data if isinstance(data, str) and data.strip() else None


def _init_version(root: Path) -> str | None:
    try:
        text = (root / "cli/rtllink/__init__.py").read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError):
        return None
    match = re.search(r'^__version__\s*=\s*[\'"]([^\'"]+)[\'"]', text,
                      re.MULTILINE)
    return match.group(1) if match else None


def _declared_versions(root: Path) -> dict[str, str | None]:
    declared: dict[str, str | None] = {}
    for rel, keys in VERSION_DECLARATIONS:
        declared[rel] = (_init_version(root) if keys is None
                         else _toml_version(root, rel, keys))
    return declared


def _tool_version(root: Path, *, strict: bool = True) -> str | None:
    """The reconciled rtllink version, or None when the declarations drift.

    One stale declaration is a config error at generation time.  ``verify()``
    uses ``strict=False`` so the drift is *reported* as a FAIL instead of
    raising (issue #51).
    """
    declared = _declared_versions(root)
    values = {value for value in declared.values() if value}
    if len(values) != 1 or any(not value for value in declared.values()):
        if strict:
            raise ConfigError(
                "version_mismatch: pyproject.toml / lakefile.toml / "
                f"cli/rtllink/__init__.py must agree, got {declared!r}")
        return None
    return values.pop()


def _toolchain_pin(root: Path, *, strict: bool = True) -> str:
    try:
        toolchain = (root / "lean-toolchain").read_text(encoding="utf-8").strip()
    except (OSError, UnicodeDecodeError):
        toolchain = ""
    if not toolchain:
        if strict:
            raise ConfigError(
                "toolchain_pin_missing: lean-toolchain is unreadable or empty")
        return "unknown"
    return toolchain


def _mathlib_revision(root: Path, *, strict: bool = True) -> str | None:
    path = root / "lake-manifest.json"
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError):
        data = None
    revision = None
    if isinstance(data, dict):
        for package in data.get("packages") or []:
            if isinstance(package, dict) and package.get("name") == "mathlib":
                rev = package.get("rev")
                if isinstance(rev, str) and rev.strip():
                    revision = rev.strip()
                break
    if revision is None and strict:
        raise ConfigError(
            "mathlib_revision_missing: lake-manifest.json has no mathlib rev")
    return revision


def project_tool_pins(root: Path, *, strict: bool = True) -> dict[str, Any]:
    """The three toolchain pins that bind a sign-off to its environment."""
    return {
        "lean": {"toolchain": _toolchain_pin(root, strict=strict)},
        "mathlib": {"revision": _mathlib_revision(root, strict=strict)},
        "rtllink": {"version": _tool_version(root, strict=strict)},
    }


def _command_line(command: list[str], root: Path) -> str:
    try:
        proc = subprocess.run(command, cwd=str(root), capture_output=True,
                              text=True, timeout=5)
    except (OSError, subprocess.SubprocessError):
        return "unknown"
    return _one_line((proc.stdout or proc.stderr).splitlines()[0] if
                     (proc.stdout or proc.stderr).strip() else "") or "unknown"


@lru_cache(maxsize=8)
def _git_info(root: Path, watch: tuple[str, ...] = ()) -> dict[str, Any]:
    """Record tool/git identity and *source* dirtiness of signoff inputs.

    A raw ``git status --porcelain`` also reports generated artifacts, which
    made ``dirty`` true on a clean checkout.  Only declared inputs and the
    declaring files are watched (issue #47); ``gen/``, ``signoff.json``,
    ``report.*``, VCDs and ``.lake`` never set the flag.
    """
    def git(*args: str) -> str:
        try:
            proc = subprocess.run(["git", *args], cwd=str(root),
                                  capture_output=True, text=True, timeout=5)
        except (OSError, subprocess.SubprocessError):
            return ""
        return proc.stdout.strip() if proc.returncode == 0 else ""

    dirty = False
    if watch:
        try:
            proc = subprocess.run(
                ["git", "status", "--porcelain=v1", "--untracked-files=all",
                 "-z", "--", *watch],
                cwd=str(root), capture_output=True, text=True, timeout=5)
        except (OSError, subprocess.SubprocessError):
            dirty = False  # no git repository: nothing can be reported dirty
        else:
            dirty = bool(proc.returncode == 0 and proc.stdout.strip("\0"))
    return {"version": _tool_version(root, strict=False),
            "git_sha": git("rev-parse", "HEAD"), "dirty": dirty}


@lru_cache(maxsize=8)
def _lean_info(root: Path, *, strict: bool = True) -> dict[str, Any]:
    # Issue #187: additive checker identity.  ``version``/``lake`` keep their
    # historical probe; binary path/SHA-256 and the honest kernel-variant
    # label are recorded measurements (None / "unknown" when Lean is absent).
    version = _command_line(["lean", "--version"], root)
    identity = checker_mod.lean_identity(root, version=version)
    return {
        "toolchain": _toolchain_pin(root, strict=strict),
        "version": version,
        "lake": _command_line(["lake", "--version"], root),
        "binary_path": identity["binary_path"],
        "binary_sha256": identity["binary_sha256"],
        "kernel_variant": identity["kernel_variant"],
        "identity_command": identity["identity_command"],
        "replay": checker_mod.replay_manifest_fields(),
    }


@lru_cache(maxsize=8)
def _mathlib_info(root: Path, *, strict: bool = True) -> dict[str, Any]:
    return {"revision": _mathlib_revision(root, strict=strict),
            "source": "lake-manifest.json"}


# ---------------------------------------------------------------------------
# Body projection -- every value comes from cfg / contract / report
# ---------------------------------------------------------------------------

def _config_id(cfg: Any) -> str:
    params = cfg.params
    if "Depth" in params and "Width" in params:
        return f"d{params['Depth']}_w{params['Width']}"
    return "params-" + canonical_hash(params)[:12]


def project_design(cfg: Any, contract: dict[str, Any]) -> dict[str, Any]:
    """Project design identity + claimed configuration from design.toml."""
    formal = contract.get("formal") or {}
    body = {
        "name": cfg.name,
        "top": cfg.top,
        "emitter": cfg.emitter,
        "module": cfg.netlist_module,
        "frontend": cfg.frontend,
        "backend": cfg.backend,
        "params": dict(cfg.params),
        "claim_target": "adapted-netlist",
        "configurations": [{
            "id": _config_id(cfg),
            "params": dict(cfg.params),
            "image_sha256": cfg.netlist_sha256,
        }],
    }
    # theorem_module is contract data, not a new identity; kept as a separate
    # key so the fingerprint tracks a theorem-module change too.
    body["theorem_module"] = formal.get("theorem_module")
    body["fingerprint"] = canonical_hash(body)
    return body


def _vendored_file(root: Path, name: str) -> Path:
    clean = re.sub(r"\s*\(.*\)\s*$", "", name).strip()
    return root / "external/opentitan/upstream" / clean


def project_pins(cfg: Any, contract: dict[str, Any], root: Path,
                 *, strict: bool = True) -> dict[str, Any]:
    """Project pinned inputs; optionally verify them against the files."""
    yosys_pin = contract.get("yosys_pin") or {}
    source_pin = contract.get("source_pin") or {}
    frozen = contract.get("frozen_hashes") or {}
    image = cfg.netlist_image
    image_sha = file_sha256(image)
    if strict and image_sha != cfg.netlist_sha256:
        raise ConfigError(
            f"image sha256 mismatch: {cfg.netlist_image_raw} is {image_sha!r}, "
            f"design.toml pins {cfg.netlist_sha256!r}")
    declared_sha = yosys_pin.get("json_sha256")
    if strict and declared_sha is not None and declared_sha != cfg.netlist_sha256:
        raise ConfigError(
            "pin mismatch: contract.yosys_pin.json_sha256 does not match "
            "design.toml/netlist.sha256")
    if strict and (cfg.netlist_sha256 == "unpinned"
                   or cfg.yosys_version == "unpinned"
                   or cfg.pipeline == "unpinned"):
        raise ConfigError("unpinned design: run `rtllink synth` before signoff")

    netlist = {
        "path": cfg.netlist_image_raw,
        "sha256": cfg.netlist_sha256,
        "module": cfg.netlist_module,
        "census": dict(yosys_pin.get("cell_census") or {}),
        "yosys": cfg.yosys_version,
        "pipeline": cfg.pipeline,
        "frontend": cfg.frontend,
        "modified": True,
        "modifications": [
            f"storage flattening patch: {source_pin.get('patch')}",
            f"vbits shim: {source_pin.get('shim')}",
        ],
    }
    files = []
    for raw in source_pin.get("files", []):
        name = raw if isinstance(raw, str) else str(raw)
        path = _vendored_file(root, name)
        files.append({"path": name, "sha256": file_sha256(path)})
    patch_path = source_pin.get("patch")
    shim_path = source_pin.get("shim")

    def pinned(path: Any) -> dict[str, Any]:
        return {"path": path, "sha256": frozen.get(path)
                if isinstance(path, str) else None}

    source = {
        "repo": source_pin.get("repo"),
        "commit": source_pin.get("commit"),
        "license": source_pin.get("license"),
        "files": files,
        "patch": pinned(patch_path),
        "shim": pinned(shim_path),
        "tarball_sha256": yosys_pin.get("tarball_sha256"),
    }
    artifacts = [{"path": path, "sha256": sha}
                 for path, sha in sorted(frozen.items())]
    return {
        "netlist": netlist,
        "source": source,
        "artifacts": artifacts,
        "pin_sha256": canonical_hash(
            {"netlist": netlist, "source": source, "artifacts": artifacts}),
    }


def project_gates(cfg: Any, contract: dict[str, Any]) -> dict[str, Any]:
    """Project the policy inputs declared by contract.json / design.toml.

    ``signoff.required_steps`` and ``signoff.skipped_steps`` make non-target
    steps (e.g. skid_buffer_x's ``gen``) machine-readable: a SKIP is only
    tolerated when the contract names that exact step, marks it SKIP and
    gives a reason.  ``signoff.required_independent_mutants`` replaces the
    hard-coded "at least one" rule; absence keeps the historical default and
    never promotes ``acceptance.independent_mutants`` (a design-stage record).
    Every projected value is digest-bound and re-projected by ``verify()``.
    """
    declared = contract.get("signoff")
    declared = declared if isinstance(declared, dict) else {}
    formal = contract.get("formal") or {}
    steps = declared.get("required_steps", DEFAULT_REQUIRED_STEPS)
    if (not isinstance(steps, (list, tuple)) or not steps
            or any(step not in KNOWN_STEPS for step in steps)
            or len(set(steps)) != len(steps)):
        raise ConfigError(
            "signoff.required_steps must list distinct known steps "
            f"{list(KNOWN_STEPS)}, got {steps!r}")
    steps = list(steps)
    if cfg.xcheck_enabled and "xcheck" not in steps:
        steps.append("xcheck")

    skipped_raw = declared.get("skipped_steps", [])
    if not isinstance(skipped_raw, list):
        raise ConfigError("signoff.skipped_steps must be a list")
    skipped: list[dict[str, str]] = []
    for item in skipped_raw:
        if not isinstance(item, dict):
            raise ConfigError("signoff.skipped_steps entries must be objects")
        name, status, reason = item.get("step"), item.get("status"), item.get("reason")
        if name not in KNOWN_STEPS or status != report_mod.SKIP \
                or not isinstance(reason, str) or not reason.strip():
            raise ConfigError(
                f"signoff.skipped_steps[{name!r}] must declare a known step, "
                f"status SKIP and a non-empty reason")
        if name in steps:
            raise ConfigError(
                f"signoff.skipped_steps conflicts with required_steps: {name}")
        skipped.append({"step": name, "status": status,
                        "reason": " ".join(reason.split())})
    if len({entry["step"] for entry in skipped}) != len(skipped):
        raise ConfigError("signoff.skipped_steps must name each step at most once")
    skipped.sort(key=lambda entry: entry["step"])

    # Only an explicit ``signoff.required_independent_mutants`` may change the
    # historical gate.  ``acceptance.independent_mutants`` is a Stage-4 design
    # record (some contracts declare 2/3); promoting it here would silently
    # tighten gates for contracts predating this declaration.
    independent = declared.get("required_independent_mutants",
                               DEFAULT_REQUIRED_INDEPENDENT_MUTANTS)
    if isinstance(independent, bool) or not isinstance(independent, int) \
            or independent < 0:
        raise ConfigError(
            "signoff.required_independent_mutants must be a non-negative "
            f"integer, got {independent!r}")

    # Issue #59: a strict bool, not a truthy string.  The historical default
    # (absent key = False) keeps every pre-existing contract non-gating.
    sva_required = declared.get("sva_evidence_required", False)
    if not isinstance(sva_required, bool):
        raise ConfigError("signoff.sva_evidence_required must be true or false")

    theorems = [formal.get("theorem")] if formal.get("theorem") else []
    extra = declared.get("required_theorems", [])
    if isinstance(extra, list):
        theorems += [name for name in extra if isinstance(name, str)]
    projected = {
        "policy": POLICY,
        "required_steps": steps,
        "skipped_steps": skipped,
        "required_independent_mutants": independent,
        "required_theorems": sorted(set(theorems)),
        "sva_evidence_required": sva_required,
        "timeout_s": cfg.lean_timeout_s,
        "timeout_source": cfg.lean_timeout_source,
    }
    # Issue #62: these keys exist only when the contract declares them.  A
    # contract without a declaration therefore projects byte-identical gates
    # (and digests) to the pre-#62 policy, so old manifests stay verifiable.
    if any(key in declared for key in LEAN_EQUIV_DECLARATIONS):
        required = declared.get("lean_equivalence_required", False)
        if not isinstance(required, bool):
            raise ConfigError("signoff.lean_equivalence_required must be true or false")
        projected["lean_equivalence_required"] = required
        for key in ("lean_equivalence_theorem", "lean_equivalence_module"):
            if key in declared:
                value = declared[key]
                if not isinstance(value, str) or not value.strip():
                    raise ConfigError(f"signoff.{key} must be a non-empty string")
                projected[key] = value
        independent_image = declared.get(
            "lean_equivalence_independent_image_required", False)
        if not isinstance(independent_image, bool):
            raise ConfigError(
                "signoff.lean_equivalence_independent_image_required must be true "
                "or false")
        projected["lean_equivalence_independent_image_required"] = independent_image
        first_image = declared.get("lean_equivalence_first_image")
        if first_image is not None:
            if not isinstance(first_image, dict):
                raise ConfigError(
                    "signoff.lean_equivalence_first_image must be an object")
            fpath = first_image.get("path")
            fsha = first_image.get("sha256")
            fmodule = first_image.get("module")
            if not isinstance(fpath, str) or not fpath.strip():
                raise ConfigError(
                    "signoff.lean_equivalence_first_image.path must be a non-empty string")
            if not isinstance(fsha, str) or not SHA256_PATTERN.match(fsha):
                raise ConfigError(
                    "signoff.lean_equivalence_first_image.sha256 must be 64 lowercase hex")
            if not isinstance(fmodule, str) or not fmodule.strip():
                raise ConfigError(
                    "signoff.lean_equivalence_first_image.module must be a non-empty string")
            projected["lean_equivalence_first_image"] = {
                "path": fpath,
                "sha256": fsha,
                "module": fmodule,
            }
    # Issue #156 Task 2: declaration-only additive projection for the
    # sv2v-vs-slang frontend equivalence evidence.  Existing contracts without
    # these keys keep byte-identical gates (and digests).
    if any(key in declared for key in FRONTEND_EQUIV_DECLARATIONS):
        required = declared.get("lean_equivalence_frontend_required", False)
        if not isinstance(required, bool):
            raise ConfigError(
                "signoff.lean_equivalence_frontend_required must be true or false")
        projected["lean_equivalence_frontend_required"] = required
        theorem = declared.get("lean_equivalence_frontend_theorem")
        if theorem is not None:
            if not isinstance(theorem, str) or not _LEAN_IDENTIFIER.match(theorem):
                raise ConfigError(
                    "signoff.lean_equivalence_frontend_theorem must be an identifier")
            projected["lean_equivalence_frontend_theorem"] = theorem
        theorems = declared.get("lean_equivalence_frontend_theorems", [])
        if not isinstance(theorems, list) or any(
                not isinstance(name, str) or not _LEAN_IDENTIFIER.match(name)
                for name in theorems):
            raise ConfigError(
                "signoff.lean_equivalence_frontend_theorems must list identifiers")
        if theorems:
            projected["lean_equivalence_frontend_theorems"] = sorted(set(theorems))
        module = declared.get("lean_equivalence_frontend_module")
        if module is not None:
            if not isinstance(module, str) or not module.strip():
                raise ConfigError(
                    "signoff.lean_equivalence_frontend_module must be a non-empty string")
            projected["lean_equivalence_frontend_module"] = module
        lean_sha = declared.get("lean_equivalence_frontend_lean_sha256")
        if lean_sha is not None:
            if not isinstance(lean_sha, str) or not SHA256_PATTERN.match(lean_sha):
                raise ConfigError(
                    "signoff.lean_equivalence_frontend_lean_sha256 must be 64 lowercase hex")
            projected["lean_equivalence_frontend_lean_sha256"] = lean_sha
        images = declared.get("lean_equivalence_frontend_images")
        if images is not None:
            if not isinstance(images, list) or not images:
                raise ConfigError(
                    "signoff.lean_equivalence_frontend_images must be a non-empty list")
            normalized_images = []
            for index, image in enumerate(images):
                if not isinstance(image, dict):
                    raise ConfigError(
                        f"signoff.lean_equivalence_frontend_images[{index}] must be an object")
                ipath = image.get("path")
                isha = image.get("sha256")
                imodule = image.get("module")
                if not isinstance(ipath, str) or not ipath.strip():
                    raise ConfigError(
                        f"signoff.lean_equivalence_frontend_images[{index}].path "
                        "must be a non-empty string")
                if not isinstance(isha, str) or not SHA256_PATTERN.match(isha):
                    raise ConfigError(
                        f"signoff.lean_equivalence_frontend_images[{index}].sha256 "
                        "must be 64 lowercase hex")
                if not isinstance(imodule, str) or not imodule.strip():
                    raise ConfigError(
                        f"signoff.lean_equivalence_frontend_images[{index}].module "
                        "must be a non-empty string")
                normalized_images.append(
                    {"path": ipath, "sha256": isha, "module": imodule})
            projected["lean_equivalence_frontend_images"] = normalized_images
    # Issue #156 Task 3: declaration-only additive projection for the clr_i=1
    # emitted-model theorem evidence.  Existing contracts without these keys
    # keep byte-identical gates (and digests).
    if any(key in declared for key in CLR_CONDITION_DECLARATIONS):
        required = declared.get("lean_equivalence_clr_required", False)
        if not isinstance(required, bool):
            raise ConfigError(
                "signoff.lean_equivalence_clr_required must be true or false")
        projected["lean_equivalence_clr_required"] = required
        theorem = declared.get("lean_equivalence_clr_theorem")
        if theorem is not None:
            if not isinstance(theorem, str) or not _LEAN_IDENTIFIER.match(theorem):
                raise ConfigError(
                    "signoff.lean_equivalence_clr_theorem must be an identifier")
            projected["lean_equivalence_clr_theorem"] = theorem
        theorems = declared.get("lean_equivalence_clr_theorems", [])
        if not isinstance(theorems, list) or any(
                not isinstance(name, str) or not _LEAN_IDENTIFIER.match(name)
                for name in theorems):
            raise ConfigError(
                "signoff.lean_equivalence_clr_theorems must list identifiers")
        if theorems:
            projected["lean_equivalence_clr_theorems"] = sorted(set(theorems))
        module = declared.get("lean_equivalence_clr_module")
        if module is not None:
            if not isinstance(module, str) or not module.strip():
                raise ConfigError(
                    "signoff.lean_equivalence_clr_module must be a non-empty string")
            projected["lean_equivalence_clr_module"] = module
        lean_sha = declared.get("lean_equivalence_clr_lean_sha256")
        if lean_sha is not None:
            if not isinstance(lean_sha, str) or not SHA256_PATTERN.match(lean_sha):
                raise ConfigError(
                    "signoff.lean_equivalence_clr_lean_sha256 must be 64 lowercase hex")
            projected["lean_equivalence_clr_lean_sha256"] = lean_sha
        images = declared.get("lean_equivalence_clr_images")
        if images is not None:
            if not isinstance(images, list) or not images:
                raise ConfigError(
                    "signoff.lean_equivalence_clr_images must be a non-empty list")
            normalized_images = []
            for index, image in enumerate(images):
                if not isinstance(image, dict):
                    raise ConfigError(
                        f"signoff.lean_equivalence_clr_images[{index}] must be an object")
                ipath = image.get("path")
                isha = image.get("sha256")
                imodule = image.get("module")
                mpath = image.get("model_path")
                msha = image.get("model_sha256")
                for key, value in (("path", ipath), ("module", imodule),
                                   ("model_path", mpath)):
                    if not isinstance(value, str) or not value.strip():
                        raise ConfigError(
                            f"signoff.lean_equivalence_clr_images[{index}].{key} "
                            "must be a non-empty string")
                for key, value in (("sha256", isha), ("model_sha256", msha)):
                    if not isinstance(value, str) or not SHA256_PATTERN.match(value):
                        raise ConfigError(
                            f"signoff.lean_equivalence_clr_images[{index}].{key} "
                            "must be 64 lowercase hex")
                normalized_images.append(
                    {"path": ipath, "sha256": isha, "module": imodule,
                     "model_path": mpath, "model_sha256": msha})
            projected["lean_equivalence_clr_images"] = normalized_images
    # Issue #156 Task 4 (second half): declaration-only additive projection for
    # the spec-transfer connection evidence.
    if any(key in declared for key in SPEC_CONNECTION_DECLARATIONS):
        required = declared.get("lean_equivalence_spec_connection_required", False)
        if not isinstance(required, bool):
            raise ConfigError(
                "signoff.lean_equivalence_spec_connection_required must be true or false")
        projected["lean_equivalence_spec_connection_required"] = required
        theorem = declared.get("lean_equivalence_spec_connection_theorem")
        if theorem is not None:
            if not isinstance(theorem, str) or not _LEAN_IDENTIFIER.match(theorem):
                raise ConfigError(
                    "signoff.lean_equivalence_spec_connection_theorem must be an identifier")
            projected["lean_equivalence_spec_connection_theorem"] = theorem
        theorems = declared.get("lean_equivalence_spec_connection_theorems", [])
        if not isinstance(theorems, list) or any(
                not isinstance(name, str) or not _LEAN_IDENTIFIER.match(name)
                for name in theorems):
            raise ConfigError(
                "signoff.lean_equivalence_spec_connection_theorems must list identifiers")
        if theorems:
            projected["lean_equivalence_spec_connection_theorems"] = sorted(set(theorems))
        module = declared.get("lean_equivalence_spec_connection_module")
        if module is not None:
            if not isinstance(module, str) or not module.strip():
                raise ConfigError(
                    "signoff.lean_equivalence_spec_connection_module must be a non-empty string")
            projected["lean_equivalence_spec_connection_module"] = module
        lean_sha = declared.get("lean_equivalence_spec_connection_lean_sha256")
        if lean_sha is not None:
            if not isinstance(lean_sha, str) or not SHA256_PATTERN.match(lean_sha):
                raise ConfigError(
                    "signoff.lean_equivalence_spec_connection_lean_sha256 must be 64 lowercase hex")
            projected["lean_equivalence_spec_connection_lean_sha256"] = lean_sha
        images = declared.get("lean_equivalence_spec_connection_images")
        if images is not None:
            if not isinstance(images, list) or not images:
                raise ConfigError(
                    "signoff.lean_equivalence_spec_connection_images must be a non-empty list")
            normalized_images = []
            for index, image in enumerate(images):
                if not isinstance(image, dict):
                    raise ConfigError(
                        f"signoff.lean_equivalence_spec_connection_images[{index}] must be an object")
                ipath = image.get("path")
                isha = image.get("sha256")
                imodule = image.get("module")
                mpath = image.get("model_path")
                msha = image.get("model_sha256")
                for key, value in (("path", ipath), ("module", imodule),
                                   ("model_path", mpath)):
                    if not isinstance(value, str) or not value.strip():
                        raise ConfigError(
                            f"signoff.lean_equivalence_spec_connection_images[{index}].{key} "
                            "must be a non-empty string")
                for key, value in (("sha256", isha), ("model_sha256", msha)):
                    if not isinstance(value, str) or not SHA256_PATTERN.match(value):
                        raise ConfigError(
                            f"signoff.lean_equivalence_spec_connection_images[{index}].{key} "
                            "must be 64 lowercase hex")
                normalized_images.append(
                    {"path": ipath, "sha256": isha, "module": imodule,
                     "model_path": mpath, "model_sha256": msha})
            projected["lean_equivalence_spec_connection_images"] = normalized_images
        legacy_pin = declared.get("lean_equivalence_spec_connection_legacy")
        if legacy_pin is not None:
            if not isinstance(legacy_pin, dict):
                raise ConfigError(
                    "signoff.lean_equivalence_spec_connection_legacy must be an object")
            lkeys = ("adapted_model_path", "adapted_model_sha256", "link_path",
                     "link_sha256", "theorem", "output_theorem")
            normalized_legacy = {}
            for key in lkeys:
                value = legacy_pin.get(key)
                if not isinstance(value, str) or not value.strip():
                    raise ConfigError(
                        f"signoff.lean_equivalence_spec_connection_legacy.{key} "
                        "must be a non-empty string")
                if key in ("adapted_model_sha256", "link_sha256"):
                    if not SHA256_PATTERN.match(value):
                        raise ConfigError(
                            f"signoff.lean_equivalence_spec_connection_legacy.{key} "
                            "must be 64 lowercase hex")
                if key in ("theorem", "output_theorem") and not _LEAN_IDENTIFIER.match(value):
                    raise ConfigError(
                        f"signoff.lean_equivalence_spec_connection_legacy.{key} "
                        "must be an identifier")
                normalized_legacy[key] = value
            projected["lean_equivalence_spec_connection_legacy"] = normalized_legacy
    # Issue #63: same declaration-only projection as #62.  A contract without
    # these keys produces byte-identical gates (and digests), so all pre-#63
    # manifests remain verifiable.
    if any(key in declared for key in BV_DECIDE_DECLARATIONS):
        required = declared.get("bv_decide_required", False)
        if not isinstance(required, bool):
            raise ConfigError("signoff.bv_decide_required must be true or false")
        projected["bv_decide_required"] = required
        theorem = declared.get("bv_decide_theorem")
        if theorem is not None:
            if not isinstance(theorem, str) or not _LEAN_IDENTIFIER.match(theorem):
                raise ConfigError("signoff.bv_decide_theorem must be an identifier")
            projected["bv_decide_theorem"] = theorem
        theorems = declared.get("bv_decide_theorems", [])
        if not isinstance(theorems, list) or any(
                not isinstance(name, str) or not _LEAN_IDENTIFIER.match(name)
                for name in theorems):
            raise ConfigError("signoff.bv_decide_theorems must list identifiers")
        if theorems:
            projected["bv_decide_theorems"] = sorted(set(theorems))
        module = declared.get("bv_decide_module")
        if module is not None:
            if not isinstance(module, str) or not module.strip():
                raise ConfigError("signoff.bv_decide_module must be a non-empty string")
            projected["bv_decide_module"] = module
        axioms = declared.get("bv_decide_axioms", [])
        if not isinstance(axioms, list) or any(
                not isinstance(name, str) or not name.strip() for name in axioms):
            raise ConfigError("signoff.bv_decide_axioms must list axiom names")
        if axioms:
            projected["bv_decide_axioms"] = sorted(set(axioms))
    # Issue #58: same declaration-only projection as #62 / #63.  A contract
    # without these keys projects byte-identical gates (and digests), so all
    # pre-#58 manifests remain verifiable.
    if any(key in declared for key in SVA_LEAN_DECLARATIONS):
        required = declared.get("sva_lean_required", False)
        if not isinstance(required, bool):
            raise ConfigError("signoff.sva_lean_required must be true or false")
        projected["sva_lean_required"] = required
        theorem = declared.get("sva_lean_theorem")
        if theorem is not None:
            if not isinstance(theorem, str) or not _LEAN_IDENTIFIER.match(theorem):
                raise ConfigError("signoff.sva_lean_theorem must be an identifier")
            projected["sva_lean_theorem"] = theorem
        theorems = declared.get("sva_lean_theorems", [])
        if not isinstance(theorems, list) or any(
                not isinstance(name, str) or not _LEAN_IDENTIFIER.match(name)
                for name in theorems):
            raise ConfigError("signoff.sva_lean_theorems must list identifiers")
        if theorems:
            projected["sva_lean_theorems"] = sorted(set(theorems))
        module = declared.get("sva_lean_module")
        if module is not None:
            if not isinstance(module, str) or not module.strip():
                raise ConfigError("signoff.sva_lean_module must be a non-empty string")
            projected["sva_lean_module"] = module
    return projected


def project_tcb(cfg: Any, contract: dict[str, Any]) -> list[dict[str, Any]]:
    """Four TCB entries, worded from contract.json, not authored anew."""
    claims = contract.get("non_claims") or []
    formal = contract.get("formal") or {}
    source_pin = contract.get("source_pin") or {}

    def claim(index: int, fallback: str) -> str:
        return claims[index] if 0 <= index < len(claims) else fallback

    return [
        {
            "id": "TCB-YOSYS-JSON",
            "description": f"Yosys JSON serialisation ({cfg.yosys_version})",
            "why_trusted": claim(2, "Yosys JSON serialisation is part of the trusted base"),
            "mitigation": "pinned image sha256 + independent crosscheck; PR-S2 adds a second image",
        },
        {
            "id": "TCB-PATCH-SHIM",
            "description": (f"storage flattening patch {source_pin.get('patch')} + "
                            f"vbits shim {source_pin.get('shim')}"),
            "why_trusted": claim(0, "the claim is about the adapted netlist"),
            "mitigation": "frozen_hashes for patch/shim + emitter laws P5/P6",
        },
        {
            "id": "TCB-EMITTER-P1-P9",
            "description": str(formal.get("generated_module_role", "emitter recognition rules")),
            "why_trusted": claim(3, "the emitter's recognition rules are trusted"),
            "mitigation": "emitter --check golden image + crosscheck",
        },
        {
            "id": "TCB-KERNEL",
            "description": "Lean kernel + Mathlib + allowed axioms",
            "why_trusted": str(formal.get("proof_shape",
                                          "kernel-typechecked link theorem")),
            "mitigation": "audit axiom scan + KERNEL_TYPECHECKED proof status",
        },
    ]


def _theorem_path(root: Path, module: str | None) -> Path | None:
    if not isinstance(module, str) or not module:
        return None
    return root / "lean" / (module.replace(".", "/") + ".lean")


def _statement_hash(formal: dict[str, Any], name: str) -> str:
    statement = formal.get(f"{name}_statement")
    if statement is None and name == formal.get("theorem"):
        statement = formal.get("statement")
    return canonical_hash(statement if statement is not None else f"theorem {name}")


def project_proofs(cfg: Any, contract: dict[str, Any], root: Path,
                   *, kernel_checked: bool) -> dict[str, Any]:
    formal = contract.get("formal") or {}
    frozen = contract.get("frozen_hashes") or {}
    gates = project_gates(cfg, contract)
    module = formal.get("theorem_module")
    path = _theorem_path(root, module)
    relative = str(path.relative_to(root)) if path is not None and \
        path.is_relative_to(root) else None
    module_sha = file_sha256(path) if path is not None else None
    expected = frozen.get(relative) if relative else None
    axioms = list(contract.get("acceptance", {}).get("axiom_whitelist", [])) or \
        list(cfg.allowed_axioms)
    proved = []
    for name in gates["required_theorems"]:
        proved.append({
            "module": module,
            "name": name,
            "statement_sha256": _statement_hash(formal, name),
            "module_sha256": module_sha,
            "frozen_sha256": expected,
            "frozen_match": bool(expected and module_sha == expected),
            "axioms": axioms,
            "axioms_sha256": canonical_hash(axioms),
            "status": "KERNEL_TYPECHECKED" if kernel_checked else "UNVERIFIED",
        })
    return {
        "required": list(gates["required_theorems"]),
        "proved": proved,
        "transferred": json.loads(canonical(formal.get("transferred") or [])),
        "not_claimed": list(formal.get("not_claimed") or []),
    }


# ---------------------------------------------------------------------------
# SVA external evidence and declared non-goals (issue #59)
# ---------------------------------------------------------------------------

def _sva_relative_path(raw: Any, what: str) -> Path:
    """A plain relative path, resolved by the caller under a known directory."""
    if (not isinstance(raw, str) or not raw.strip() or "\n" in raw
            or "\0" in raw):
        raise ConfigError(f"invalid sva evidence: {what} must be a relative path")
    text = raw.strip()
    path = Path(text)
    if path.is_absolute():
        raise ConfigError(f"invalid sva evidence: {what} must be relative: {text}")
    return path


def _sva_file(path: Path, root: Path, role: str) -> dict[str, str]:
    """Hash one referenced tool artifact and record its repo-relative path."""
    sha = file_sha256(path)
    if sha is None:
        raise ConfigError(f"invalid sva evidence: missing {role} file: {path}")
    rel = _repo_relative(path, root)
    if rel is None or _is_generated_rel(rel):
        raise ConfigError(
            f"invalid sva evidence: {role} file is not a normal file inside "
            f"the repository: {path}")
    return {"role": role, "path": rel, "sha256": sha}


def load_sva_evidence(path: str | Path, cfg: Any, root: Path) -> dict[str, Any]:
    """Read and validate one external SVA result document (exit 2 on failure).

    The document is *evidence*, not a Lean proof: it records what an external
    tool (e.g. SBY) decided.  Its own bytes and every referenced log/coverage
    file are hashed; ``verify()`` re-reads all of them from the recorded paths.
    """
    root = Path(root).resolve()
    where = Path(path)
    try:
        raw = where.read_bytes()
    except OSError as exc:
        raise ConfigError(f"invalid sva evidence: cannot read {where}: {exc}") from exc
    try:
        document = json.loads(raw.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ConfigError(f"invalid sva evidence JSON: {where}: {exc}") from exc
    if not isinstance(document, dict):
        raise ConfigError(f"invalid sva evidence: {where} is not a JSON object")
    if document.get("schema_version") != 1:
        raise ConfigError("invalid sva evidence: schema_version 1 is required, got "
                          f"{document.get('schema_version')!r}")
    if document.get("kind") != SVA_EVIDENCE_KIND:
        raise ConfigError(f"invalid sva evidence: kind {SVA_EVIDENCE_KIND!r} is "
                          f"required, got {document.get('kind')!r}")

    result = document.get("result")
    if result not in SVA_RESULTS:
        raise ConfigError(f"invalid sva evidence: result {result!r} must be one "
                          f"of {list(SVA_RESULTS)}")
    tool = document.get("tool")
    if not isinstance(tool, str) or not tool.strip():
        raise ConfigError("invalid sva evidence: tool must be a non-empty string")
    design, top = document.get("design"), document.get("top")
    if design != cfg.name or top != cfg.top:
        raise ConfigError(
            "sva_evidence_origin_mismatch: evidence is for "
            f"{design!r}/{top!r}, design.toml says {cfg.name!r}/{cfg.top!r}")
    generated_at = document.get("generated_at")
    if not isinstance(generated_at, str) or not generated_at.strip():
        raise ConfigError("invalid sva evidence: generated_at is required")
    try:
        from datetime import datetime  # local import: only validates a string
        datetime.fromisoformat(generated_at.strip().replace("Z", "+00:00"))
    except ValueError as exc:
        raise ConfigError(f"invalid sva evidence: generated_at is not ISO-8601: "
                          f"{generated_at!r}") from exc
    optional: dict[str, str | None] = {}
    for key in ("version", "command"):
        value = document.get(key)
        if value is not None and (not isinstance(value, str) or not value.strip()):
            raise ConfigError(f"invalid sva evidence: {key} must be a non-empty string")
        optional[key] = _one_line(value) if value is not None else None

    bundle_rel = _repo_relative(where, root)
    if bundle_rel is None or _is_generated_rel(bundle_rel):
        raise ConfigError(
            f"invalid sva evidence: document is not a normal file inside {root}: {where}")
    log = _sva_relative_path(document.get("log"), "log")
    files = [_sva_file(where.parent / log, root, "log")]
    if document.get("coverage") is not None:
        coverage = _sva_relative_path(document["coverage"], "coverage")
        files.append(_sva_file(where.parent / coverage, root, "coverage"))
    return {
        "result": result,
        "status": "PASS" if result == "PASS" else "FAIL" if result == "FAIL"
                  else "UNKNOWN",
        "tool": _one_line(tool),
        "version": optional["version"],
        "command": optional["command"],
        "generated_at": _one_line(generated_at),
        "design": design,
        "top": top,
        "bundle": {"path": bundle_rel, "sha256": bytes_sha256(raw)},
        "files": files,
    }


def load_sva_waiver(path: str | Path, cfg: Any, root: Path) -> dict[str, Any]:
    """Read a machine-readable non-goal declaration (exit 2 on failure).

    A waiver never *claims* a proof.  It declares that SVA is out of scope for
    this design, why, who reviewed it, and which alternative procedure covers
    the risk.  The gate verifies all of those fields, so a bare `OUT_OF_SCOPE`
    string cannot turn a required evidence gate into a silent PASS.
    """
    root = Path(root).resolve()
    where = Path(path)
    try:
        raw = where.read_bytes()
    except OSError as exc:
        raise ConfigError(f"invalid sva waiver: cannot read {where}: {exc}") from exc
    try:
        document = json.loads(raw.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ConfigError(f"invalid sva waiver JSON: {where}: {exc}") from exc
    if not isinstance(document, dict):
        raise ConfigError(f"invalid sva waiver: {where} is not a JSON object")
    if document.get("schema_version") != 1:
        raise ConfigError("invalid sva waiver: schema_version 1 is required, got "
                          f"{document.get('schema_version')!r}")
    if document.get("kind") != SVA_WAIVER_KIND:
        raise ConfigError(f"invalid sva waiver: kind {SVA_WAIVER_KIND!r} is required, "
                          f"got {document.get('kind')!r}")
    if document.get("status") != SVA_WAIVER_STATUS:
        raise ConfigError(f"invalid sva waiver: status {SVA_WAIVER_STATUS!r} is "
                          f"required, got {document.get('status')!r}")
    for key in ("reviewer", "reason"):
        value = document.get(key)
        if not isinstance(value, str) or not value.strip():
            raise ConfigError(f"invalid sva waiver: {key} is required")
    alternative = document.get("alternative")
    if not isinstance(alternative, dict) or any(
            not isinstance(alternative.get(key), str)
            or not alternative[key].strip() for key in ("procedure", "evidence")):
        raise ConfigError("invalid sva waiver: alternative needs non-empty "
                          "procedure and evidence")
    design, top = document.get("design"), document.get("top")
    if design != cfg.name or top != cfg.top:
        raise ConfigError(
            "sva_waiver_origin_mismatch: waiver is for "
            f"{design!r}/{top!r}, design.toml says {cfg.name!r}/{cfg.top!r}")
    sha = document.get("design_sha256")
    if not isinstance(sha, str) or not SHA256_PATTERN.fullmatch(sha.strip().lower()):
        raise ConfigError("invalid sva waiver: design_sha256 must be 64 lowercase hex")
    if sha.strip().lower() != cfg.netlist_sha256:
        raise ConfigError("sva_waiver_stale: design_sha256 does not match the "
                          "pinned netlist")
    rel = _repo_relative(where, root)
    if rel is None or _is_generated_rel(rel):
        raise ConfigError(
            f"invalid sva waiver: file is not a normal file inside {root}: {where}")
    return {
        "status": SVA_WAIVER_STATUS,
        "reviewer": _one_line(document["reviewer"]),
        "reason": _one_line(document["reason"]),
        "alternative": {
            "procedure": _one_line(alternative["procedure"]),
            "evidence": _one_line(alternative["evidence"]),
        },
        "design": design,
        "top": top,
        "design_sha256": sha.strip().lower(),
        "path": rel,
        "sha256": bytes_sha256(raw),
    }


def sva_waiver_is_valid(waiver: Any) -> bool:
    """Pure shape check used by the gate; no files, no Lean."""
    if not isinstance(waiver, dict) or waiver.get("status") != SVA_WAIVER_STATUS:
        return False
    for key in ("reviewer", "reason", "design", "top", "path", "sha256",
                "design_sha256"):
        value = waiver.get(key)
        if not isinstance(value, str) or not value.strip():
            return False
    if not SHA256_PATTERN.fullmatch(str(waiver["sha256"]).lower()) \
            or not SHA256_PATTERN.fullmatch(str(waiver["design_sha256"]).lower()):
        return False
    alternative = waiver.get("alternative")
    return (isinstance(alternative, dict)
            and all(isinstance(alternative.get(key), str)
                    and alternative[key].strip() for key in ("procedure", "evidence")))


def project_sva(cfg: Any, contract: dict[str, Any], root: Path, *,
                 evidence_path: str | Path | None = None,
                 waiver_path: str | Path | None = None) -> dict[str, Any]:
    """Project the digest-bound ``coverage.sva.evidence`` section."""
    required = project_gates(cfg, contract)["sva_evidence_required"]
    record = load_sva_evidence(evidence_path, cfg, root) if evidence_path else None
    waiver = load_sva_waiver(waiver_path, cfg, root) if waiver_path else None
    if record is not None:
        status = record["status"]
    elif waiver is not None:
        status = "OUT_OF_SCOPE"
    else:
        status = "MISSING"
    payload = {
        "required": required,
        "status": status,
        "result": record["result"] if record else None,
        "tool": record["tool"] if record else None,
        "version": record["version"] if record else None,
        "command": record["command"] if record else None,
        "generated_at": record["generated_at"] if record else None,
        "design": record["design"] if record else None,
        "top": record["top"] if record else None,
        "bundle": record["bundle"] if record else None,
        "files": record["files"] if record else [],
        "waiver": waiver,
    }
    payload["sha256"] = canonical_hash(payload)
    return payload


# ---------------------------------------------------------------------------
# Lean equivalence proof evidence (issue #62)
# ---------------------------------------------------------------------------

_LEAN_IDENTIFIER = re.compile(r"^[A-Za-z_][A-Za-z0-9_]*$")
_LEAN_DECLARATION = re.compile(
    r"\b(?:theorem|lemma)\s+([A-Za-z_][A-Za-z0-9_]*)")


def lean_declares_theorem(source: str, name: str) -> bool:
    """True when *name* is really declared in the Lean source, not in a comment."""
    stripped = re.sub(r"/-.*?-/", "", source, flags=re.S)
    stripped = re.sub(r"--[^\n]*", "", stripped)
    return name in set(_LEAN_DECLARATION.findall(stripped))


def _lean_module_path(root: Path, module: Any) -> tuple[Path, str]:
    if not isinstance(module, str) or not module:
        raise ConfigError("invalid lean equivalence: module must be a non-empty string")
    parts = module.split(".")
    if any(not _LEAN_IDENTIFIER.match(part) for part in parts):
        raise ConfigError(f"invalid lean equivalence: unsafe module {module!r}")
    path = root.joinpath("lean", *parts).with_suffix(".lean")
    relative = _repo_relative(path, root)
    if relative is None:
        raise ConfigError(f"invalid lean equivalence: module outside repository: {module}")
    return path, relative


def _lean_image_record(raw: Any, cfg: Any, root: Path, index: int) -> dict[str, str]:
    if not isinstance(raw, dict):
        raise ConfigError(f"invalid lean equivalence: images[{index}] must be an object")
    text = raw.get("path")
    sha = raw.get("sha256")
    if not isinstance(text, str) or not text.strip() or "\0" in text:
        raise ConfigError(f"invalid lean equivalence: images[{index}].path is missing")
    if not isinstance(sha, str) or not SHA256_PATTERN.match(sha):
        raise ConfigError(
            f"invalid lean equivalence: images[{index}].sha256 must be 64 lowercase hex")
    candidate = Path(text)
    candidate = candidate if candidate.is_absolute() else root / candidate
    actual = file_sha256(candidate)
    if actual is None:
        raise ConfigError(f"lean_equivalence_image_missing: images[{index}]: {text}")
    if actual != sha:
        raise ConfigError(
            f"lean_equivalence_image_sha256_mismatch: images[{index}] {text} "
            f"has {actual}, recorded {sha}")
    return {"path": text, "sha256": sha}


def load_lean_equivalence(source: str | Path, cfg: Any, root: Path,
                          contract: dict[str, Any] | None = None) -> dict[str, Any]:
    """Read and validate one ``rtllink.lean-equivalence`` evidence document.

    The document is *evidence* about a kernel-typechecked Lean theorem; it is
    not a second source of truth.  Its bundle bytes, the Lean file bytes, the
    theorem declaration and both image bytes are re-read here, exactly as the
    SVA (#59) and input (#47) bundles are.  No Lean is executed.
    """
    where = Path(source)
    try:
        raw = where.read_bytes()
    except OSError as exc:
        raise ConfigError(f"invalid lean equivalence: cannot read {where}: {exc}") from exc
    try:
        document = json.loads(raw.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ConfigError(f"invalid lean equivalence JSON: {where}: {exc}") from exc
    if not isinstance(document, dict):
        raise ConfigError("invalid lean equivalence: not a JSON object")
    if document.get("schema_version") != SCHEMA_VERSION \
            or document.get("kind") != LEAN_EQUIV_KIND:
        raise ConfigError("invalid lean equivalence: schema_version/kind")
    for key in ("design", "top"):
        expected = cfg.name if key == "design" else getattr(cfg, key, None)
        if document.get(key) != expected:
            raise ConfigError(
                f"lean_equivalence_origin_mismatch: {key} "
                f"{document.get(key)!r} is not {expected!r}")
    theorem = document.get("theorem")
    if not isinstance(theorem, str) or not _LEAN_IDENTIFIER.match(theorem):
        raise ConfigError("invalid lean equivalence: theorem must be an identifier")
    path, relative = _lean_module_path(root, document.get("module"))
    proof_kind = document.get("proof_kind")
    if proof_kind not in LEAN_EQUIV_PROOF_KINDS:
        raise ConfigError(
            f"invalid lean equivalence: proof_kind must be one of "
            f"{list(LEAN_EQUIV_PROOF_KINDS)}, got {proof_kind!r}")
    kernel_checked = document.get("kernel_checked")
    if not isinstance(kernel_checked, bool):
        raise ConfigError("invalid lean equivalence: kernel_checked must be true or false")
    non_claims = document.get("non_claims", [])
    if not isinstance(non_claims, list) or not all(
            isinstance(item, str) and item.strip() for item in non_claims):
        raise ConfigError("invalid lean equivalence: non_claims must be non-empty strings")
    images = document.get("images")
    if not isinstance(images, list) or len(images) != 2:
        raise ConfigError("invalid lean equivalence: images must list exactly two images")
    images = [_lean_image_record(item, cfg, root, index)
              for index, item in enumerate(images)]
    expected = getattr(cfg, "netlist_sha256", None)
    expected_source = "design.toml pin"
    if contract is None:
        contract = load_contract(cfg)
    gates = project_gates(cfg, contract)
    first_image = gates.get("lean_equivalence_first_image")
    # Issue #145: a contract may explicitly bind an independent-image proof
    # whose first image is a sibling config's netlist (e.g. the legacy adapted
    # design keeps its own pin while the unmodified two-image claim is pinned
    # to design.slang.toml).  Fixtures keep the historical design.toml check.
    if proof_kind == "independent-image" and isinstance(first_image, dict):
        declared_sha = first_image.get("sha256")
        declared_path = (Path(root) / first_image["path"]).resolve()
        if not declared_path.is_relative_to(Path(root).resolve()) \
                or not declared_path.is_file() \
                or file_sha256(declared_path) != declared_sha:
            raise ConfigError(
                "lean_equivalence_image_mismatch: contract "
                "lean_equivalence_first_image pin is missing or changed")
        expected = declared_sha
        expected_source = "contract lean_equivalence_first_image pin"
    if expected is not None and images[0]["sha256"] != expected:
        raise ConfigError(
            f"lean_equivalence_image_mismatch: first image {images[0]['sha256']} "
            f"does not match {expected_source} {expected}")
    if proof_kind == "independent-image" \
            and images[0]["sha256"] == images[1]["sha256"]:
        raise ConfigError(
            "lean_equivalence_image_mismatch: independent-image requires two "
            "different image sha256 values")
    lean_sha = document.get("lean_sha256")
    if not isinstance(lean_sha, str) or not SHA256_PATTERN.match(lean_sha):
        raise ConfigError("invalid lean equivalence: lean_sha256 must be 64 lowercase hex")
    if not path.is_file():
        raise ConfigError(f"lean_equivalence_lean_file_missing: {relative}")
    actual_lean = file_sha256(path)
    if actual_lean != lean_sha:
        raise ConfigError(
            f"lean_equivalence_sha256_mismatch: {relative} has {actual_lean}, "
            f"recorded {lean_sha}")
    try:
        source_text = path.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        raise ConfigError(f"invalid lean equivalence: cannot read {relative}: {exc}") from exc
    if not lean_declares_theorem(source_text, theorem):
        raise ConfigError(
            f"lean_equivalence_theorem_missing: {theorem} is not declared in {relative}")
    bundle = _repo_relative(where, root)
    if bundle is None:
        raise ConfigError("invalid lean equivalence: evidence file is outside the repository")
    return {
        "schema_version": SCHEMA_VERSION,
        "kind": LEAN_EQUIV_KIND,
        "design": document["design"],
        "top": document["top"],
        "theorem": theorem,
        "module": document["module"],
        "lean_path": relative,
        "lean_sha256": lean_sha,
        "images": images,
        "proof_kind": proof_kind,
        "kernel_checked": kernel_checked,
        "non_claims": list(non_claims),
        "bundle": {"path": bundle, "sha256": bytes_sha256(raw)},
    }


def project_lean_equivalence(cfg: Any, contract: dict[str, Any], root: Path,
                             evidence: dict[str, Any]) -> dict[str, Any]:
    """Project one digest-bound ``evidence.lean_equivalence`` record."""
    if not isinstance(evidence, dict):
        raise ConfigError("invalid lean equivalence: evidence must be an object")
    gates = project_gates(cfg, contract)
    theorem = evidence.get("theorem")
    module = evidence.get("module")
    expected_theorem = gates.get("lean_equivalence_theorem")
    expected_module = gates.get("lean_equivalence_module")
    if expected_theorem is not None and theorem != expected_theorem:
        raise ConfigError("lean_equivalence_theorem_mismatch: contract declares "
                          f"{expected_theorem!r}, evidence has {theorem!r}")
    if expected_module is not None and module != expected_module:
        raise ConfigError("lean_equivalence_module_mismatch: contract declares "
                          f"{expected_module!r}, evidence has {module!r}")
    payload = {
        "required": gates.get("lean_equivalence_required", False),
        "status": ("KERNEL_TYPECHECKED" if evidence.get("kernel_checked")
                   else "UNVERIFIED"),
        "theorem": theorem,
        "module": module,
        "path": evidence.get("lean_path"),
        "lean_sha256": evidence.get("lean_sha256"),
        "images": evidence.get("images"),
        "proof_kind": evidence.get("proof_kind"),
        "non_claims": evidence.get("non_claims"),
        "tcb_ids": [entry["id"] for entry in project_tcb(cfg, contract)],
        "bundle": evidence.get("bundle"),
    }
    payload["sha256"] = canonical_hash(payload)
    return payload


def lean_equivalence_tcb(cfg: Any, record: dict[str, Any]) -> dict[str, Any]:
    """The issue #62 TCB entry naming the transformers behind the proof."""
    return {
        "id": LEAN_EQUIV_TCB_ID,
        "description": (
            f"Yosys {cfg.yosys_version} JSON, patch, shim and emitter P1-P9 "
            f"produced the two images; Lean kernel checks "
            f"{record.get('theorem')} in {record.get('path')}"),
        "why_trusted": (
            "both images are inputs; only the kernel-typechecked step/out "
            "equality is claimed"),
        "mitigation": (
            "image sha256 pair + Lean file sha256 + theorem declaration "
            "re-read at verify; no new axiom"),
        "registered": list(record.get("tcb_ids") or []),
        "proof_kind": record.get("proof_kind"),
    }


# ---------------------------------------------------------------------------
# Frontend-independent equivalence evidence (issue #156 Task 2)
# ---------------------------------------------------------------------------

def load_frontend_equivalence(source: str | Path, cfg: Any, root: Path,
                              contract: dict[str, Any] | None = None) -> dict[str, Any]:
    """Read and validate one ``rtllink.frontend-equivalence`` evidence file.

    This is additive Task 2 evidence comparing the sv2v + Yosys read_verilog
    emitted model with the slang emitted models.  Its bundle bytes, Lean file
    bytes, theorem declarations, three image bytes and observed-axiom
    whitelist are re-read here.  No Lean is executed.
    """
    where = Path(source)
    try:
        raw = where.read_bytes()
    except OSError as exc:
        raise ConfigError(
            f"invalid frontend equivalence: cannot read {where}: {exc}") from exc
    try:
        document = json.loads(raw.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ConfigError(
            f"invalid frontend equivalence JSON: {where}: {exc}") from exc
    if not isinstance(document, dict):
        raise ConfigError("invalid frontend equivalence: not a JSON object")
    if document.get("schema_version") != SCHEMA_VERSION \
            or document.get("kind") != FRONTEND_EQUIV_KIND:
        raise ConfigError("invalid frontend equivalence: schema_version/kind")
    for key in ("design", "top"):
        expected = cfg.name if key == "design" else getattr(cfg, key, None)
        if document.get(key) != expected:
            raise ConfigError(
                f"frontend_equivalence_origin_mismatch: {key} "
                f"{document.get(key)!r} is not {expected!r}")
    theorem = document.get("theorem")
    if not isinstance(theorem, str) or not _LEAN_IDENTIFIER.match(theorem):
        raise ConfigError("invalid frontend equivalence: theorem must be an identifier")
    path, relative = _lean_module_path(root, document.get("module"))
    proof_kind = document.get("proof_kind")
    if proof_kind not in FRONTEND_EQUIV_PROOF_KINDS:
        raise ConfigError(
            f"invalid frontend equivalence: proof_kind must be one of "
            f"{list(FRONTEND_EQUIV_PROOF_KINDS)}, got {proof_kind!r}")
    kernel_checked = document.get("kernel_checked")
    if not isinstance(kernel_checked, bool):
        raise ConfigError(
            "invalid frontend equivalence: kernel_checked must be true or false")
    non_claims = document.get("non_claims", [])
    if not isinstance(non_claims, list) or not non_claims or not all(
            isinstance(item, str) and item.strip() for item in non_claims):
        raise ConfigError(
            "invalid frontend equivalence: non_claims must be non-empty strings")

    raw_images = document.get("images")
    if not isinstance(raw_images, list) or len(raw_images) != 3:
        raise ConfigError(
            "invalid frontend equivalence: images must list exactly three images")
    images = []
    seen_sha = set()
    for index, item in enumerate(raw_images):
        if not isinstance(item, dict):
            raise ConfigError(
                f"invalid frontend equivalence: images[{index}] must be an object")
        role = item.get("role")
        text = item.get("path")
        sha = item.get("sha256")
        module = item.get("module")
        frontend = item.get("frontend")
        cells = item.get("cells")
        if not isinstance(role, str) or not role.strip():
            raise ConfigError(
                f"invalid frontend equivalence: images[{index}].role is missing")
        if not isinstance(text, str) or not text.strip() or "\0" in text:
            raise ConfigError(
                f"invalid frontend equivalence: images[{index}].path is missing")
        if not isinstance(sha, str) or not SHA256_PATTERN.match(sha):
            raise ConfigError(
                f"invalid frontend equivalence: images[{index}].sha256 must be "
                "64 lowercase hex")
        if not isinstance(module, str) or not module.strip():
            raise ConfigError(
                f"invalid frontend equivalence: images[{index}].module is missing")
        if not isinstance(frontend, str) or not frontend.strip():
            raise ConfigError(
                f"invalid frontend equivalence: images[{index}].frontend is missing")
        if isinstance(cells, bool) or not isinstance(cells, int) or cells < 1:
            raise ConfigError(
                f"invalid frontend equivalence: images[{index}].cells must be a positive int")
        candidate = Path(text)
        candidate = candidate if candidate.is_absolute() else root / candidate
        actual = file_sha256(candidate)
        if actual is None:
            raise ConfigError(
                f"frontend_equivalence_image_missing: images[{index}]: {text}")
        if actual != sha:
            raise ConfigError(
                f"frontend_equivalence_image_sha256_mismatch: images[{index}] "
                f"{text} has {actual}, recorded {sha}")
        seen_sha.add(sha)
        images.append({"role": role, "path": text, "sha256": sha,
                       "module": module, "cells": cells, "frontend": frontend})
    if len(seen_sha) != 3:
        raise ConfigError(
            "frontend_equivalence_image_mismatch: three distinct image sha256 values required")

    theorems = document.get("theorems")
    if not isinstance(theorems, list) or not theorems or any(
            not isinstance(name, str) or not _LEAN_IDENTIFIER.match(name)
            for name in theorems):
        raise ConfigError(
            "invalid frontend equivalence: theorems must list identifiers")
    theorems = list(theorems)
    if theorem not in theorems:
        raise ConfigError(
            "invalid frontend equivalence: main theorem is not in theorems")
    if len(set(theorems)) != len(theorems):
        raise ConfigError("invalid frontend equivalence: duplicate theorem name")
    lean_sha = document.get("lean_sha256")
    if not isinstance(lean_sha, str) or not SHA256_PATTERN.match(lean_sha):
        raise ConfigError(
            "invalid frontend equivalence: lean_sha256 must be 64 lowercase hex")
    if not path.is_file():
        raise ConfigError(f"frontend_equivalence_lean_file_missing: {relative}")
    actual_lean = file_sha256(path)
    if actual_lean != lean_sha:
        raise ConfigError(
            f"frontend_equivalence_sha256_mismatch: {relative} has {actual_lean}, "
            f"recorded {lean_sha}")
    try:
        source_text = path.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        raise ConfigError(
            f"invalid frontend equivalence: cannot read {relative}: {exc}") from exc
    for name in theorems:
        if not lean_declares_theorem(source_text, name):
            raise ConfigError(
                f"frontend_equivalence_theorem_missing: {name} is not declared in {relative}")

    no_new_axiom = document.get("no_new_axiom")
    native_decide = document.get("native_decide")
    bv_decide = document.get("bv_decide")
    for key, value in (("no_new_axiom", no_new_axiom),
                       ("native_decide", native_decide),
                       ("bv_decide", bv_decide)):
        if not isinstance(value, bool):
            raise ConfigError(
                f"invalid frontend equivalence: {key} must be true or false")
    whitelist = document.get("axiom_whitelist")
    if not isinstance(whitelist, list) or not whitelist or any(
            not isinstance(name, str) or not name.strip() for name in whitelist):
        raise ConfigError(
            "invalid frontend equivalence: axiom_whitelist must be non-empty strings")
    observed = document.get("axioms_observed")
    if not isinstance(observed, dict) or not observed:
        raise ConfigError(
            "invalid frontend equivalence: axioms_observed must be an object")
    for name in theorems:
        if name not in observed:
            raise ConfigError(
                f"invalid frontend equivalence: axioms_observed missing {name}")
    for name, axioms in observed.items():
        if not isinstance(name, str) or not isinstance(axioms, list) or any(
                not isinstance(axiom, str) or not axiom.strip() for axiom in axioms):
            raise ConfigError(
                "invalid frontend equivalence: axioms_observed must map names to strings")
        for axiom in axioms:
            if axiom == "sorryAx" or "native_decide" in axiom \
                    or "bv_decide" in axiom:
                raise ConfigError(
                    f"frontend_equivalence_axiom_not_allowed: {name} uses {axiom}")
            if axiom not in whitelist:
                raise ConfigError(
                    f"frontend_equivalence_axiom_not_allowed: {name} uses {axiom}")

    if contract is None:
        contract = load_contract(cfg)
    gates = project_gates(cfg, contract)
    expected_theorem = gates.get("lean_equivalence_frontend_theorem")
    if expected_theorem is not None and theorem != expected_theorem:
        raise ConfigError(
            f"frontend_equivalence_theorem_mismatch: contract declares "
            f"{expected_theorem!r}, evidence has {theorem!r}")
    expected_module = gates.get("lean_equivalence_frontend_module")
    if expected_module is not None and document.get("module") != expected_module:
        raise ConfigError(
            f"frontend_equivalence_module_mismatch: contract declares "
            f"{expected_module!r}, evidence has {document.get('module')!r}")
    expected_theorems = gates.get("lean_equivalence_frontend_theorems")
    if expected_theorems is not None and sorted(set(theorems)) != expected_theorems:
        raise ConfigError(
            "frontend_equivalence_theorems_mismatch: contract theorem set "
            "does not match evidence")
    expected_lean_sha = gates.get("lean_equivalence_frontend_lean_sha256")
    if expected_lean_sha is not None and lean_sha != expected_lean_sha:
        raise ConfigError(
            "frontend_equivalence_sha256_mismatch: contract lean_sha256 pin "
            "does not match evidence")
    expected_images = gates.get("lean_equivalence_frontend_images")
    if expected_images is not None:
        actual_pins = [{"path": item["path"], "sha256": item["sha256"],
                        "module": item["module"]} for item in images]
        if actual_pins != expected_images:
            raise ConfigError(
                "frontend_equivalence_image_mismatch: contract image pins "
                "do not match evidence")
    bundle = _repo_relative(where, root)
    if bundle is None:
        raise ConfigError(
            "invalid frontend equivalence: evidence file is outside the repository")
    return {
        "schema_version": SCHEMA_VERSION,
        "kind": FRONTEND_EQUIV_KIND,
        "design": document["design"],
        "top": document["top"],
        "theorem": theorem,
        "module": document["module"],
        "lean_path": relative,
        "lean_sha256": lean_sha,
        "images": images,
        "proof_kind": proof_kind,
        "kernel_checked": kernel_checked,
        "theorems": theorems,
        "axioms_observed": observed,
        "axiom_whitelist": list(whitelist),
        "no_new_axiom": no_new_axiom,
        "native_decide": native_decide,
        "bv_decide": bv_decide,
        "proof_tactic": document.get("proof_tactic"),
        "init_finding": document.get("init_finding"),
        "measurement": document.get("measurement"),
        "non_claims": list(non_claims),
        "bundle": {"path": bundle, "sha256": bytes_sha256(raw)},
    }


def project_frontend_equivalence(cfg: Any, contract: dict[str, Any], root: Path,
                                 evidence: dict[str, Any]) -> dict[str, Any]:
    """Project one digest-bound ``evidence.frontend_equivalence`` record."""
    if not isinstance(evidence, dict):
        raise ConfigError("invalid frontend equivalence: evidence must be an object")
    gates = project_gates(cfg, contract)
    required = gates.get("lean_equivalence_frontend_required", False)
    safe = (evidence.get("kernel_checked") is True
            and evidence.get("no_new_axiom") is True
            and evidence.get("native_decide") is False
            and evidence.get("bv_decide") is False)
    payload = {
        "required": required,
        "status": "KERNEL_TYPECHECKED" if safe else "UNVERIFIED",
        "theorem": evidence.get("theorem"),
        "module": evidence.get("module"),
        "path": evidence.get("lean_path"),
        "lean_sha256": evidence.get("lean_sha256"),
        "images": evidence.get("images"),
        "proof_kind": evidence.get("proof_kind"),
        "theorems": evidence.get("theorems"),
        "axioms_observed": evidence.get("axioms_observed"),
        "axiom_whitelist": evidence.get("axiom_whitelist"),
        "no_new_axiom": evidence.get("no_new_axiom"),
        "native_decide": evidence.get("native_decide"),
        "bv_decide": evidence.get("bv_decide"),
        "proof_tactic": evidence.get("proof_tactic"),
        "init_finding": evidence.get("init_finding"),
        "measurement": evidence.get("measurement"),
        "non_claims": evidence.get("non_claims"),
        "tcb_ids": [entry["id"] for entry in project_tcb(cfg, contract)],
        "bundle": evidence.get("bundle"),
    }
    payload["sha256"] = canonical_hash(payload)
    return payload


def frontend_equivalence_tcb(cfg: Any, record: dict[str, Any]) -> dict[str, Any]:
    """The issue #156 Task 2 TCB entry naming the compared frontends."""
    return {
        "id": FRONTEND_EQUIV_TCB_ID,
        "description": (
            "sv2v v0.0.13 + Yosys 0.71 read_verilog and Yosys read_slang "
            f"emitted models compared; Lean kernel checks {record.get('theorem')} "
            f"in {record.get('path')}"),
        "why_trusted": (
            "sv2v, Yosys, slang, JSON, the generic emitter and the Lean kernel "
            "remain trusted inputs; only the emitted-model step/out equality is claimed"),
        "mitigation": (
            "three image sha256 pins + Lean file sha256 + theorem declarations "
            "+ axiom whitelist re-read at verify; no new axiom"),
        "registered": list(record.get("tcb_ids") or []),
        "proof_kind": record.get("proof_kind"),
    }


# ---------------------------------------------------------------------------
# Explicit clr_i=1 emitted-model evidence (issue #156 Task 3)
# ---------------------------------------------------------------------------

def load_clr_condition(source: str | Path, cfg: Any, root: Path,
                       contract: dict[str, Any] | None = None) -> dict[str, Any]:
    """Read and validate one ``rtllink.clr-condition`` evidence file.

    This is additive Task 3 evidence: explicit one-step clr_i=1 theorems for
    the three unmodified emitted models.  Its bundle bytes, Lean file bytes,
    theorem declarations, three image bytes, three model bytes and
    observed-axiom whitelist are re-read here.  No Lean is executed.
    """
    where = Path(source)
    try:
        raw = where.read_bytes()
    except OSError as exc:
        raise ConfigError(
            f"invalid clr condition: cannot read {where}: {exc}") from exc
    try:
        document = json.loads(raw.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ConfigError(
            f"invalid clr condition JSON: {where}: {exc}") from exc
    if not isinstance(document, dict):
        raise ConfigError("invalid clr condition: not a JSON object")
    if document.get("schema_version") != SCHEMA_VERSION \
            or document.get("kind") != CLR_CONDITION_KIND:
        raise ConfigError("invalid clr condition: schema_version/kind")
    for key in ("design", "top"):
        expected = cfg.name if key == "design" else getattr(cfg, key, None)
        if document.get(key) != expected:
            raise ConfigError(
                f"clr_condition_origin_mismatch: {key} "
                f"{document.get(key)!r} is not {expected!r}")
    theorem = document.get("theorem")
    if not isinstance(theorem, str) or not _LEAN_IDENTIFIER.match(theorem):
        raise ConfigError("invalid clr condition: theorem must be an identifier")
    path, relative = _lean_module_path(root, document.get("module"))
    proof_kind = document.get("proof_kind")
    if proof_kind not in CLR_CONDITION_PROOF_KINDS:
        raise ConfigError(
            f"invalid clr condition: proof_kind must be one of "
            f"{list(CLR_CONDITION_PROOF_KINDS)}, got {proof_kind!r}")
    kernel_checked = document.get("kernel_checked")
    if not isinstance(kernel_checked, bool):
        raise ConfigError(
            "invalid clr condition: kernel_checked must be true or false")
    non_claims = document.get("non_claims", [])
    if not isinstance(non_claims, list) or not non_claims or not all(
            isinstance(item, str) and item.strip() for item in non_claims):
        raise ConfigError(
            "invalid clr condition: non_claims must be non-empty strings")
    semantics = document.get("semantics")
    if not isinstance(semantics, dict) or not isinstance(
            semantics.get("summary"), str) or not semantics["summary"].strip():
        raise ConfigError(
            "invalid clr condition: semantics must be an object with a summary")

    raw_images = document.get("images")
    if not isinstance(raw_images, list) or len(raw_images) != 3:
        raise ConfigError(
            "invalid clr condition: images must list exactly three images")
    images = []
    seen_sha = set()
    seen_model_sha = set()
    for index, item in enumerate(raw_images):
        if not isinstance(item, dict):
            raise ConfigError(
                f"invalid clr condition: images[{index}] must be an object")
        role = item.get("role")
        text = item.get("path")
        sha = item.get("sha256")
        module = item.get("module")
        cells = item.get("cells")
        model_path = item.get("model_path")
        model_sha = item.get("model_sha256")
        model_module = item.get("model_module")
        for key, value in (("role", role), ("path", text),
                           ("module", module), ("model_path", model_path),
                           ("model_module", model_module)):
            if not isinstance(value, str) or not value.strip():
                raise ConfigError(
                    f"invalid clr condition: images[{index}].{key} is missing")
        for key, value in (("sha256", sha), ("model_sha256", model_sha)):
            if not isinstance(value, str) or not SHA256_PATTERN.match(value):
                raise ConfigError(
                    f"invalid clr condition: images[{index}].{key} must be "
                    "64 lowercase hex")
        if isinstance(cells, bool) or not isinstance(cells, int) or cells < 1:
            raise ConfigError(
                f"invalid clr condition: images[{index}].cells must be a positive int")
        candidate = Path(text)
        candidate = candidate if candidate.is_absolute() else root / candidate
        actual = file_sha256(candidate)
        if actual is None:
            raise ConfigError(
                f"clr_condition_image_missing: images[{index}]: {text}")
        if actual != sha:
            raise ConfigError(
                f"clr_condition_image_sha256_mismatch: images[{index}] "
                f"{text} has {actual}, recorded {sha}")
        model_candidate = Path(model_path)
        model_candidate = model_candidate if model_candidate.is_absolute() \
            else root / model_candidate
        actual_model = file_sha256(model_candidate)
        if actual_model is None:
            raise ConfigError(
                f"clr_condition_model_missing: images[{index}]: {model_path}")
        if actual_model != model_sha:
            raise ConfigError(
                f"clr_condition_model_sha256_mismatch: images[{index}] "
                f"{model_path} has {actual_model}, recorded {model_sha}")
        seen_sha.add(sha)
        seen_model_sha.add(model_sha)
        images.append({"role": role, "path": text, "sha256": sha,
                       "module": module, "cells": cells,
                       "model_path": model_path, "model_sha256": model_sha,
                       "model_module": model_module})
    if len(seen_sha) != 3:
        raise ConfigError(
            "clr_condition_image_mismatch: three distinct image sha256 values required")
    if len(seen_model_sha) != 3:
        raise ConfigError(
            "clr_condition_model_mismatch: three distinct model sha256 values required")

    theorems = document.get("theorems")
    if not isinstance(theorems, list) or not theorems or any(
            not isinstance(name, str) or not _LEAN_IDENTIFIER.match(name)
            for name in theorems):
        raise ConfigError(
            "invalid clr condition: theorems must list identifiers")
    theorems = list(theorems)
    if theorem not in theorems:
        raise ConfigError(
            "invalid clr condition: main theorem is not in theorems")
    if len(set(theorems)) != len(theorems):
        raise ConfigError("invalid clr condition: duplicate theorem name")
    lean_sha = document.get("lean_sha256")
    if not isinstance(lean_sha, str) or not SHA256_PATTERN.match(lean_sha):
        raise ConfigError(
            "invalid clr condition: lean_sha256 must be 64 lowercase hex")
    if not path.is_file():
        raise ConfigError(f"clr_condition_lean_file_missing: {relative}")
    actual_lean = file_sha256(path)
    if actual_lean != lean_sha:
        raise ConfigError(
            f"clr_condition_sha256_mismatch: {relative} has {actual_lean}, "
            f"recorded {lean_sha}")
    try:
        source_text = path.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        raise ConfigError(
            f"invalid clr condition: cannot read {relative}: {exc}") from exc
    for name in theorems:
        if not lean_declares_theorem(source_text, name):
            raise ConfigError(
                f"clr_condition_theorem_missing: {name} is not declared in {relative}")

    no_new_axiom = document.get("no_new_axiom")
    native_decide = document.get("native_decide")
    bv_decide = document.get("bv_decide")
    for key, value in (("no_new_axiom", no_new_axiom),
                       ("native_decide", native_decide),
                       ("bv_decide", bv_decide)):
        if not isinstance(value, bool):
            raise ConfigError(
                f"invalid clr condition: {key} must be true or false")
    whitelist = document.get("axiom_whitelist")
    if not isinstance(whitelist, list) or not whitelist or any(
            not isinstance(name, str) or not name.strip() for name in whitelist):
        raise ConfigError(
            "invalid clr condition: axiom_whitelist must be non-empty strings")
    observed = document.get("axioms_observed")
    if not isinstance(observed, dict) or not observed:
        raise ConfigError(
            "invalid clr condition: axioms_observed must be an object")
    for name in theorems:
        if name not in observed:
            raise ConfigError(
                f"invalid clr condition: axioms_observed missing {name}")
    for name, axioms in observed.items():
        if not isinstance(name, str) or not isinstance(axioms, list) or any(
                not isinstance(axiom, str) or not axiom.strip() for axiom in axioms):
            raise ConfigError(
                "invalid clr condition: axioms_observed must map names to strings")
        for axiom in axioms:
            if axiom == "sorryAx" or "native_decide" in axiom \
                    or "bv_decide" in axiom:
                raise ConfigError(
                    f"clr_condition_axiom_not_allowed: {name} uses {axiom}")
            if axiom not in whitelist:
                raise ConfigError(
                    f"clr_condition_axiom_not_allowed: {name} uses {axiom}")

    if contract is None:
        contract = load_contract(cfg)
    gates = project_gates(cfg, contract)
    expected_theorem = gates.get("lean_equivalence_clr_theorem")
    if expected_theorem is not None and theorem != expected_theorem:
        raise ConfigError(
            f"clr_condition_theorem_mismatch: contract declares "
            f"{expected_theorem!r}, evidence has {theorem!r}")
    expected_module = gates.get("lean_equivalence_clr_module")
    if expected_module is not None and document.get("module") != expected_module:
        raise ConfigError(
            f"clr_condition_module_mismatch: contract declares "
            f"{expected_module!r}, evidence has {document.get('module')!r}")
    expected_theorems = gates.get("lean_equivalence_clr_theorems")
    if expected_theorems is not None and sorted(set(theorems)) != expected_theorems:
        raise ConfigError(
            "clr_condition_theorems_mismatch: contract theorem set "
            "does not match evidence")
    expected_lean_sha = gates.get("lean_equivalence_clr_lean_sha256")
    if expected_lean_sha is not None and lean_sha != expected_lean_sha:
        raise ConfigError(
            "clr_condition_sha256_mismatch: contract lean_sha256 pin "
            "does not match evidence")
    expected_images = gates.get("lean_equivalence_clr_images")
    if expected_images is not None:
        actual_pins = [{"path": item["path"], "sha256": item["sha256"],
                        "module": item["module"],
                        "model_path": item["model_path"],
                        "model_sha256": item["model_sha256"]}
                       for item in images]
        if actual_pins != expected_images:
            raise ConfigError(
                "clr_condition_image_mismatch: contract image/model pins "
                "do not match evidence")
    bundle = _repo_relative(where, root)
    if bundle is None:
        raise ConfigError(
            "invalid clr condition: evidence file is outside the repository")
    return {
        "schema_version": SCHEMA_VERSION,
        "kind": CLR_CONDITION_KIND,
        "design": document["design"],
        "top": document["top"],
        "theorem": theorem,
        "module": document["module"],
        "lean_path": relative,
        "lean_sha256": lean_sha,
        "images": images,
        "proof_kind": proof_kind,
        "kernel_checked": kernel_checked,
        "theorems": theorems,
        "axioms_observed": observed,
        "axiom_whitelist": list(whitelist),
        "no_new_axiom": no_new_axiom,
        "native_decide": native_decide,
        "bv_decide": bv_decide,
        "proof_tactic": document.get("proof_tactic"),
        "semantics": json.loads(canonical(semantics)),
        "measurement": document.get("measurement"),
        "non_claims": list(non_claims),
        "bundle": {"path": bundle, "sha256": bytes_sha256(raw)},
    }


def project_clr_condition(cfg: Any, contract: dict[str, Any], root: Path,
                          evidence: dict[str, Any]) -> dict[str, Any]:
    """Project one digest-bound ``evidence.clr_condition`` record."""
    if not isinstance(evidence, dict):
        raise ConfigError("invalid clr condition: evidence must be an object")
    gates = project_gates(cfg, contract)
    required = gates.get("lean_equivalence_clr_required", False)
    safe = (evidence.get("kernel_checked") is True
            and evidence.get("no_new_axiom") is True
            and evidence.get("native_decide") is False
            and evidence.get("bv_decide") is False)
    payload = {
        "required": required,
        "status": "KERNEL_TYPECHECKED" if safe else "UNVERIFIED",
        "theorem": evidence.get("theorem"),
        "module": evidence.get("module"),
        "path": evidence.get("lean_path"),
        "lean_sha256": evidence.get("lean_sha256"),
        "images": evidence.get("images"),
        "proof_kind": evidence.get("proof_kind"),
        "theorems": evidence.get("theorems"),
        "axioms_observed": evidence.get("axioms_observed"),
        "axiom_whitelist": evidence.get("axiom_whitelist"),
        "no_new_axiom": evidence.get("no_new_axiom"),
        "native_decide": evidence.get("native_decide"),
        "bv_decide": evidence.get("bv_decide"),
        "proof_tactic": evidence.get("proof_tactic"),
        "semantics": evidence.get("semantics"),
        "measurement": evidence.get("measurement"),
        "non_claims": evidence.get("non_claims"),
        "tcb_ids": [entry["id"] for entry in project_tcb(cfg, contract)],
        "bundle": evidence.get("bundle"),
    }
    payload["sha256"] = canonical_hash(payload)
    return payload


def clr_condition_tcb(cfg: Any, record: dict[str, Any]) -> dict[str, Any]:
    """The issue #156 Task 3 TCB entry naming the clr_i=1 emitted-model proof."""
    return {
        "id": CLR_CONDITION_TCB_ID,
        "description": (
            "explicit clr_i=1 one-step characterization for the three "
            "unmodified emitted models; Lean kernel checks "
            f"{record.get('theorem')} in {record.get('path')}"),
        "why_trusted": (
            "sv2v, Yosys, slang, JSON, the generic emitter and the Lean kernel "
            "remain trusted inputs; only the emitted-model one-step equations "
            "for clr_i=1 and output independence are claimed"),
        "mitigation": (
            "three image + three model sha256 pins + Lean file sha256 + "
            "theorem declarations + axiom whitelist re-read at verify; no new axiom"),
        "registered": list(record.get("tcb_ids") or []),
        "proof_kind": record.get("proof_kind"),
    }


# ---------------------------------------------------------------------------
# Generic refinement / spec-transfer connection evidence (issue #156 Task 4)
# ---------------------------------------------------------------------------

def load_spec_connection(source: str | Path, cfg: Any, root: Path,
                         contract: dict[str, Any] | None = None) -> dict[str, Any]:
    """Read and validate one ``rtllink.spec-connection`` evidence file.

    This is additive Task 4 (second half) evidence: the generic
    refinement/spec-transfer layer and the concrete connection from the legacy
    adapted-netlist functional specification to the three unmodified emitted
    models.  Bundle bytes, Lean file bytes, theorem declarations, three image
    bytes, three model bytes, the pinned legacy files and the observed-axiom
    whitelist are re-read here.  No Lean is executed.
    """
    where = Path(source)
    try:
        raw = where.read_bytes()
    except OSError as exc:
        raise ConfigError(
            f"invalid spec connection: cannot read {where}: {exc}") from exc
    try:
        document = json.loads(raw.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ConfigError(
            f"invalid spec connection JSON: {where}: {exc}") from exc
    if not isinstance(document, dict):
        raise ConfigError("invalid spec connection: not a JSON object")
    if document.get("schema_version") != SCHEMA_VERSION \
            or document.get("kind") != SPEC_CONNECTION_KIND:
        raise ConfigError("invalid spec connection: schema_version/kind")
    for key in ("design", "top"):
        expected = cfg.name if key == "design" else getattr(cfg, key, None)
        if document.get(key) != expected:
            raise ConfigError(
                f"spec_connection_origin_mismatch: {key} "
                f"{document.get(key)!r} is not {expected!r}")
    theorem = document.get("theorem")
    if not isinstance(theorem, str) or not _LEAN_IDENTIFIER.match(theorem):
        raise ConfigError("invalid spec connection: theorem must be an identifier")
    path, relative = _lean_module_path(root, document.get("module"))
    proof_kind = document.get("proof_kind")
    if proof_kind not in SPEC_CONNECTION_PROOF_KINDS:
        raise ConfigError(
            f"invalid spec connection: proof_kind must be one of "
            f"{list(SPEC_CONNECTION_PROOF_KINDS)}, got {proof_kind!r}")
    kernel_checked = document.get("kernel_checked")
    if not isinstance(kernel_checked, bool):
        raise ConfigError(
            "invalid spec connection: kernel_checked must be true or false")
    non_claims = document.get("non_claims", [])
    if not isinstance(non_claims, list) or not non_claims or not all(
            isinstance(item, str) and item.strip() for item in non_claims):
        raise ConfigError(
            "invalid spec connection: non_claims must be non-empty strings")
    assumptions = document.get("assumptions")
    if not isinstance(assumptions, dict) or not isinstance(
            assumptions.get("summary"), str) or not assumptions["summary"].strip():
        raise ConfigError(
            "invalid spec connection: assumptions must be an object with a summary")
    mapping = document.get("mapping")
    if not isinstance(mapping, dict) or not mapping:
        raise ConfigError(
            "invalid spec connection: mapping must be a non-empty object")

    raw_images = document.get("images")
    if not isinstance(raw_images, list) or len(raw_images) != 3:
        raise ConfigError(
            "invalid spec connection: images must list exactly three images")
    images = []
    seen_sha = set()
    seen_model_sha = set()
    for index, item in enumerate(raw_images):
        if not isinstance(item, dict):
            raise ConfigError(
                f"invalid spec connection: images[{index}] must be an object")
        role = item.get("role")
        text = item.get("path")
        sha = item.get("sha256")
        module = item.get("module")
        cells = item.get("cells")
        model_path = item.get("model_path")
        model_sha = item.get("model_sha256")
        model_module = item.get("model_module")
        for key, value in (("role", role), ("path", text),
                           ("module", module), ("model_path", model_path),
                           ("model_module", model_module)):
            if not isinstance(value, str) or not value.strip():
                raise ConfigError(
                    f"invalid spec connection: images[{index}].{key} is missing")
        for key, value in (("sha256", sha), ("model_sha256", model_sha)):
            if not isinstance(value, str) or not SHA256_PATTERN.match(value):
                raise ConfigError(
                    f"invalid spec connection: images[{index}].{key} must be "
                    "64 lowercase hex")
        if isinstance(cells, bool) or not isinstance(cells, int) or cells < 1:
            raise ConfigError(
                f"invalid spec connection: images[{index}].cells must be a positive int")
        candidate = Path(text)
        candidate = candidate if candidate.is_absolute() else root / candidate
        actual = file_sha256(candidate)
        if actual is None:
            raise ConfigError(
                f"spec_connection_image_missing: images[{index}]: {text}")
        if actual != sha:
            raise ConfigError(
                f"spec_connection_image_sha256_mismatch: images[{index}] "
                f"{text} has {actual}, recorded {sha}")
        model_candidate = Path(model_path)
        model_candidate = model_candidate if model_candidate.is_absolute() \
            else root / model_candidate
        actual_model = file_sha256(model_candidate)
        if actual_model is None:
            raise ConfigError(
                f"spec_connection_model_missing: images[{index}]: {model_path}")
        if actual_model != model_sha:
            raise ConfigError(
                f"spec_connection_model_sha256_mismatch: images[{index}] "
                f"{model_path} has {actual_model}, recorded {model_sha}")
        seen_sha.add(sha)
        seen_model_sha.add(model_sha)
        images.append({"role": role, "path": text, "sha256": sha,
                       "module": module, "cells": cells,
                       "model_path": model_path, "model_sha256": model_sha,
                       "model_module": model_module})
    if len(seen_sha) != 3:
        raise ConfigError(
            "spec_connection_image_mismatch: three distinct image sha256 values required")
    if len(seen_model_sha) != 3:
        raise ConfigError(
            "spec_connection_model_mismatch: three distinct model sha256 values required")

    legacy = document.get("legacy")
    if not isinstance(legacy, dict):
        raise ConfigError("invalid spec connection: legacy must be an object")
    for key in ("adapted_model_path", "adapted_model_sha256", "link_path",
                "link_sha256", "theorem", "output_theorem"):
        if not isinstance(legacy.get(key), str) or not legacy[key].strip():
            raise ConfigError(f"invalid spec connection: legacy.{key} is missing")
    for key in ("adapted_model_sha256", "link_sha256"):
        if not SHA256_PATTERN.match(legacy[key]):
            raise ConfigError(
                f"invalid spec connection: legacy.{key} must be 64 lowercase hex")
    for key in ("theorem", "output_theorem"):
        if not _LEAN_IDENTIFIER.match(legacy[key]):
            raise ConfigError(
                f"invalid spec connection: legacy.{key} must be an identifier")
    for path_key, sha_key, label in (
            ("adapted_model_path", "adapted_model_sha256", "adapted_model"),
            ("link_path", "link_sha256", "link")):
        rel = legacy[path_key]
        legacy_path = Path(rel)
        legacy_path = legacy_path if legacy_path.is_absolute() else root / legacy_path
        actual_legacy = file_sha256(legacy_path)
        if actual_legacy is None:
            raise ConfigError(
                f"spec_connection_legacy_missing: legacy.{path_key}: {rel}")
        if actual_legacy != legacy[sha_key]:
            raise ConfigError(
                f"spec_connection_legacy_sha256_mismatch: legacy.{label} "
                f"{rel} has {actual_legacy}, recorded {legacy[sha_key]}")
    try:
        link_source = (Path(legacy["link_path"])
                       if Path(legacy["link_path"]).is_absolute()
                       else root / legacy["link_path"]).read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        raise ConfigError(
            f"invalid spec connection: cannot read legacy link: {exc}") from exc
    for key in ("theorem", "output_theorem"):
        if not lean_declares_theorem(link_source, legacy[key]):
            raise ConfigError(
                f"spec_connection_legacy_theorem_missing: {legacy[key]} is not "
                "declared in the legacy link file")

    theorems = document.get("theorems")
    if not isinstance(theorems, list) or not theorems or any(
            not isinstance(name, str) or not _LEAN_IDENTIFIER.match(name)
            for name in theorems):
        raise ConfigError(
            "invalid spec connection: theorems must list identifiers")
    theorems = list(theorems)
    if theorem not in theorems:
        raise ConfigError(
            "invalid spec connection: main theorem is not in theorems")
    if len(set(theorems)) != len(theorems):
        raise ConfigError("invalid spec connection: duplicate theorem name")
    generic_theorems = document.get("generic_theorems", [])
    if not isinstance(generic_theorems, list) or any(
            not isinstance(name, str) or not name.strip()
            for name in generic_theorems):
        raise ConfigError(
            "invalid spec connection: generic_theorems must be strings")
    generic_module = document.get("generic_module")
    if generic_module is not None and not isinstance(generic_module, str):
        raise ConfigError(
            "invalid spec connection: generic_module must be a string")
    lean_sha = document.get("lean_sha256")
    if not isinstance(lean_sha, str) or not SHA256_PATTERN.match(lean_sha):
        raise ConfigError(
            "invalid spec connection: lean_sha256 must be 64 lowercase hex")
    if not path.is_file():
        raise ConfigError(f"spec_connection_lean_file_missing: {relative}")
    actual_lean = file_sha256(path)
    if actual_lean != lean_sha:
        raise ConfigError(
            f"spec_connection_sha256_mismatch: {relative} has {actual_lean}, "
            f"recorded {lean_sha}")
    try:
        source_text = path.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        raise ConfigError(
            f"invalid spec connection: cannot read {relative}: {exc}") from exc
    for name in theorems:
        if not lean_declares_theorem(source_text, name):
            raise ConfigError(
                f"spec_connection_theorem_missing: {name} is not declared in {relative}")

    no_new_axiom = document.get("no_new_axiom")
    native_decide = document.get("native_decide")
    bv_decide = document.get("bv_decide")
    for key, value in (("no_new_axiom", no_new_axiom),
                       ("native_decide", native_decide),
                       ("bv_decide", bv_decide)):
        if not isinstance(value, bool):
            raise ConfigError(
                f"invalid spec connection: {key} must be true or false")
    whitelist = document.get("axiom_whitelist")
    if not isinstance(whitelist, list) or not whitelist or any(
            not isinstance(name, str) or not name.strip() for name in whitelist):
        raise ConfigError(
            "invalid spec connection: axiom_whitelist must be non-empty strings")
    observed = document.get("axioms_observed")
    if not isinstance(observed, dict) or not observed:
        raise ConfigError(
            "invalid spec connection: axioms_observed must be an object")
    for name in theorems:
        if name not in observed:
            raise ConfigError(
                f"invalid spec connection: axioms_observed missing {name}")
    for name, axioms in observed.items():
        if not isinstance(name, str) or not isinstance(axioms, list) or any(
                not isinstance(axiom, str) or not axiom.strip() for axiom in axioms):
            raise ConfigError(
                "invalid spec connection: axioms_observed must map names to strings")
        for axiom in axioms:
            if axiom == "sorryAx" or "native_decide" in axiom \
                    or "bv_decide" in axiom:
                raise ConfigError(
                    f"spec_connection_axiom_not_allowed: {name} uses {axiom}")
            if axiom not in whitelist:
                raise ConfigError(
                    f"spec_connection_axiom_not_allowed: {name} uses {axiom}")

    if contract is None:
        contract = load_contract(cfg)
    gates = project_gates(cfg, contract)
    expected_theorem = gates.get("lean_equivalence_spec_connection_theorem")
    if expected_theorem is not None and theorem != expected_theorem:
        raise ConfigError(
            f"spec_connection_theorem_mismatch: contract declares "
            f"{expected_theorem!r}, evidence has {theorem!r}")
    expected_module = gates.get("lean_equivalence_spec_connection_module")
    if expected_module is not None and document.get("module") != expected_module:
        raise ConfigError(
            f"spec_connection_module_mismatch: contract declares "
            f"{expected_module!r}, evidence has {document.get('module')!r}")
    expected_theorems = gates.get("lean_equivalence_spec_connection_theorems")
    if expected_theorems is not None and sorted(set(theorems)) != expected_theorems:
        raise ConfigError(
            "spec_connection_theorems_mismatch: contract theorem set "
            "does not match evidence")
    expected_lean_sha = gates.get("lean_equivalence_spec_connection_lean_sha256")
    if expected_lean_sha is not None and lean_sha != expected_lean_sha:
        raise ConfigError(
            "spec_connection_sha256_mismatch: contract lean_sha256 pin "
            "does not match evidence")
    expected_images = gates.get("lean_equivalence_spec_connection_images")
    if expected_images is not None:
        actual_pins = [{"path": item["path"], "sha256": item["sha256"],
                        "module": item["module"],
                        "model_path": item["model_path"],
                        "model_sha256": item["model_sha256"]}
                       for item in images]
        if actual_pins != expected_images:
            raise ConfigError(
                "spec_connection_image_mismatch: contract image/model pins "
                "do not match evidence")
    expected_legacy = gates.get("lean_equivalence_spec_connection_legacy")
    if expected_legacy is not None:
        actual_legacy = {key: legacy.get(key) for key in expected_legacy}
        if actual_legacy != expected_legacy:
            raise ConfigError(
                "spec_connection_legacy_mismatch: contract legacy pins "
                "do not match evidence")
    bundle = _repo_relative(where, root)
    if bundle is None:
        raise ConfigError(
            "invalid spec connection: evidence file is outside the repository")
    return {
        "schema_version": SCHEMA_VERSION,
        "kind": SPEC_CONNECTION_KIND,
        "design": document["design"],
        "top": document["top"],
        "theorem": theorem,
        "module": document["module"],
        "lean_path": relative,
        "lean_sha256": lean_sha,
        "images": images,
        "legacy": legacy,
        "generic_module": generic_module,
        "generic_theorems": list(generic_theorems),
        "proof_kind": proof_kind,
        "kernel_checked": kernel_checked,
        "theorems": theorems,
        "axioms_observed": observed,
        "axiom_whitelist": list(whitelist),
        "no_new_axiom": no_new_axiom,
        "native_decide": native_decide,
        "bv_decide": bv_decide,
        "proof_tactic": document.get("proof_tactic"),
        "assumptions": json.loads(canonical(assumptions)),
        "mapping": json.loads(canonical(mapping)),
        "semantics": json.loads(canonical(document.get("semantics"))) if isinstance(
            document.get("semantics"), dict) else None,
        "measurement": document.get("measurement"),
        "non_claims": list(non_claims),
        "bundle": {"path": bundle, "sha256": bytes_sha256(raw)},
    }


def project_spec_connection(cfg: Any, contract: dict[str, Any], root: Path,
                            evidence: dict[str, Any]) -> dict[str, Any]:
    """Project one digest-bound ``evidence.spec_connection`` record."""
    if not isinstance(evidence, dict):
        raise ConfigError("invalid spec connection: evidence must be an object")
    gates = project_gates(cfg, contract)
    required = gates.get("lean_equivalence_spec_connection_required", False)
    safe = (evidence.get("kernel_checked") is True
            and evidence.get("no_new_axiom") is True
            and evidence.get("native_decide") is False
            and evidence.get("bv_decide") is False)
    payload = {
        "required": required,
        "status": "KERNEL_TYPECHECKED" if safe else "UNVERIFIED",
        "theorem": evidence.get("theorem"),
        "module": evidence.get("module"),
        "path": evidence.get("lean_path"),
        "lean_sha256": evidence.get("lean_sha256"),
        "images": evidence.get("images"),
        "legacy": evidence.get("legacy"),
        "generic_module": evidence.get("generic_module"),
        "generic_theorems": evidence.get("generic_theorems"),
        "proof_kind": evidence.get("proof_kind"),
        "theorems": evidence.get("theorems"),
        "axioms_observed": evidence.get("axioms_observed"),
        "axiom_whitelist": evidence.get("axiom_whitelist"),
        "no_new_axiom": evidence.get("no_new_axiom"),
        "native_decide": evidence.get("native_decide"),
        "bv_decide": evidence.get("bv_decide"),
        "proof_tactic": evidence.get("proof_tactic"),
        "assumptions": evidence.get("assumptions"),
        "mapping": evidence.get("mapping"),
        "semantics": evidence.get("semantics"),
        "measurement": evidence.get("measurement"),
        "non_claims": evidence.get("non_claims"),
        "tcb_ids": [entry["id"] for entry in project_tcb(cfg, contract)],
        "bundle": evidence.get("bundle"),
    }
    payload["sha256"] = canonical_hash(payload)
    return payload


def spec_connection_tcb(cfg: Any, record: dict[str, Any]) -> dict[str, Any]:
    """The issue #156 Task 4 spec-transfer connection TCB entry."""
    return {
        "id": SPEC_CONNECTION_TCB_ID,
        "description": (
            "generic refinement/spec-transfer layer and concrete connection from "
            "the legacy adapted-netlist functional spec to the three unmodified "
            f"emitted models; Lean kernel checks {record.get('theorem')} in "
            f"{record.get('path')}"),
        "why_trusted": (
            "Yosys, slang, sv2v, JSON, the generic emitter, the adapted patch/shim, "
            "the inlined model bytes and the Lean kernel remain trusted inputs; "
            "only the invariant-restricted step/output transfer is claimed"),
        "mitigation": (
            "three image + three model sha256 pins + pinned legacy D2/link files + "
            "Lean file sha256 + theorem declarations + axiom whitelist re-read at "
            "verify; no new axiom"),
        "registered": list(record.get("tcb_ids") or []),
        "proof_kind": record.get("proof_kind"),
    }


# ---------------------------------------------------------------------------
# Large-block bv_decide proof evidence (issue #63)
# ---------------------------------------------------------------------------

def _bv_decide_file(raw: Any, root: Path, what: str) -> tuple[Path, str, str]:
    """Resolve one repo-relative, non-generated fixture file."""
    if not isinstance(raw, str) or not raw.strip() or "\0" in raw or "\n" in raw:
        raise ConfigError(f"invalid bv_decide proof: {what} must be a relative path")
    text = raw.strip()
    candidate = Path(text)
    if candidate.is_absolute():
        raise ConfigError(f"invalid bv_decide proof: {what} must be relative: {text}")
    resolved = (root / candidate).resolve()
    rel = _repo_relative(resolved, root)
    if rel is None or _is_generated_rel(rel) or not resolved.is_file():
        raise ConfigError(
            f"bv_decide_evidence_missing: {what} is not a normal file inside "
            f"the repository: {text}")
    return resolved, rel, text


def load_bv_decide_proof(source: str | Path, cfg: Any, root: Path) -> dict[str, Any]:
    """Read and validate one ``rtllink.bv-decide-proof`` evidence document.

    The proof itself is never re-run.  Its bytes, the Lean file bytes, the
    theorem declarations, the generated axiom attestation and every contract
    binding are re-read here, exactly as with the #59 / #62 evidence bundles.
    Python sampling is recorded as advisory only: it is never an exhaustiveness
    claim.
    """
    root = Path(root).resolve()
    where = Path(source)
    try:
        raw = where.read_bytes()
    except OSError as exc:
        raise ConfigError(f"invalid bv_decide proof: cannot read {where}: {exc}") from exc
    try:
        document = json.loads(raw.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ConfigError(f"invalid bv_decide proof JSON: {where}: {exc}") from exc
    if not isinstance(document, dict):
        raise ConfigError("invalid bv_decide proof: not a JSON object")
    if document.get("schema_version") != SCHEMA_VERSION \
            or document.get("kind") != BV_DECIDE_KIND:
        raise ConfigError("invalid bv_decide proof: schema_version/kind")
    for key, expected in (("design", cfg.name), ("top", getattr(cfg, "top", None))):
        if document.get(key) != expected:
            raise ConfigError(
                f"bv_decide_origin_mismatch: {key} {document.get(key)!r} is not "
                f"{expected!r}")
    theorem = document.get("theorem")
    if not isinstance(theorem, str) or not _LEAN_IDENTIFIER.match(theorem):
        raise ConfigError("invalid bv_decide proof: theorem must be an identifier")
    module = document.get("module")
    if not isinstance(module, str) or not module.strip() or any(
            not _LEAN_IDENTIFIER.match(part) for part in module.split(".")):
        raise ConfigError("invalid bv_decide proof: module must be an identifier")
    entries = document.get("theorems")
    if not isinstance(entries, list) or not entries:
        raise ConfigError("invalid bv_decide proof: theorems must be a non-empty list")
    theorems: list[dict[str, Any]] = []
    names: set[str] = set()
    for index, item in enumerate(entries):
        if not isinstance(item, dict):
            raise ConfigError(f"invalid bv_decide proof: theorems[{index}] is not an object")
        name = item.get("name")
        cone, role = item.get("cone"), item.get("role")
        copy, width = item.get("copy"), item.get("atom_width")
        if not isinstance(name, str) or not _LEAN_IDENTIFIER.match(name):
            raise ConfigError(f"invalid bv_decide proof: theorems[{index}].name")
        if name in names:
            raise ConfigError(f"invalid bv_decide proof: duplicate theorem {name}")
        if not isinstance(cone, str) or not cone.strip() or role not in ("control", "data"):
            raise ConfigError(f"invalid bv_decide proof: theorems[{index}].cone/role")
        if isinstance(copy, bool) or not isinstance(copy, int) or copy < 0 \
                or isinstance(width, bool) or not isinstance(width, int) or width < 0:
            raise ConfigError(f"invalid bv_decide proof: theorems[{index}].copy/atom_width")
        names.add(name)
        theorems.append({"name": name, "cone": cone, "role": role,
                         "copy": copy, "atom_width": width})
    if theorem not in names:
        raise ConfigError("invalid bv_decide proof: theorem is not in theorems[]")

    lean_path, relative, _ = _bv_decide_file(document.get("path"), root, "path")
    lean_sha = document.get("lean_sha256")
    if not isinstance(lean_sha, str) or not SHA256_PATTERN.match(lean_sha):
        raise ConfigError("invalid bv_decide proof: lean_sha256 must be 64 lowercase hex")
    if file_sha256(lean_path) != lean_sha:
        raise ConfigError(
            f"bv_decide_sha256_mismatch: {relative} has "
            f"{file_sha256(lean_path)}, recorded {lean_sha}")
    try:
        source_text = lean_path.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        raise ConfigError(f"invalid bv_decide proof: cannot read {relative}: {exc}") from exc
    for name in sorted(names):
        if not lean_declares_theorem(source_text, name):
            raise ConfigError(f"bv_decide_theorem_missing: {name} is not declared in {relative}")

    axioms = document.get("axioms")
    if not isinstance(axioms, list) or not axioms or any(
            not isinstance(name, str)
            or not BV_DECIDE_GENERATED_AXIOM.match(name) for name in axioms):
        raise ConfigError(
            "invalid bv_decide proof: axioms must list generated "
            "_native.bv_decide.ax_* names")
    axioms = sorted(set(axioms))
    attestation = document.get("axiom_attestation")
    if not isinstance(attestation, dict):
        raise ConfigError("invalid bv_decide proof: axiom_attestation is required")
    att_path, att_rel, _ = _bv_decide_file(attestation.get("path"), root,
                                          "axiom_attestation.path")
    att_sha = attestation.get("sha256")
    if not isinstance(att_sha, str) or not SHA256_PATTERN.match(att_sha):
        raise ConfigError(
            "invalid bv_decide proof: axiom_attestation.sha256 must be 64 lowercase hex")
    if file_sha256(att_path) != att_sha:
        raise ConfigError(f"bv_decide_attestation_sha256_mismatch: {att_rel}")
    try:
        att_text = att_path.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        raise ConfigError(f"invalid bv_decide proof: cannot read {att_rel}: {exc}") from exc
    if "sorryAx" in att_text:
        raise ConfigError("bv_decide_unfinished_proof: axiom attestation contains sorryAx")
    for name in axioms:
        if name not in att_text:
            raise ConfigError(f"bv_decide_axiom_not_attested: {name}")

    strategy = document.get("strategy")
    if not isinstance(strategy, dict) or any(
            key not in strategy or not isinstance(strategy[key], bool)
            for key in ("control_data_split", "copy_split", "cone_bv_decide")):
        raise ConfigError("invalid bv_decide proof: strategy flags must be booleans")
    if strategy.get("backend") != "bv_decide" or strategy.get("certificate") != "SAT+LRAT":
        raise ConfigError("invalid bv_decide proof: strategy backend/certificate")
    scale = document.get("scale")
    if not isinstance(scale, dict) or any(
            isinstance(scale.get(key), bool) or not isinstance(scale.get(key), int)
            or scale[key] <= 0 for key in ("n", "dw")):
        raise ConfigError("invalid bv_decide proof: scale needs positive n/dw")
    crosscheck = document.get("crosscheck")
    if not isinstance(crosscheck, dict) or crosscheck.get("role") != "advisory" \
            or "advisory" not in str(crosscheck.get("label", "")):
        raise ConfigError(
            "invalid bv_decide proof: Python crosscheck must be labelled advisory")
    proof_kind = document.get("proof_kind")
    if proof_kind not in BV_DECIDE_PROOF_KINDS:
        raise ConfigError(
            f"invalid bv_decide proof: proof_kind must be one of "
            f"{list(BV_DECIDE_PROOF_KINDS)}, got {proof_kind!r}")
    kernel_checked = document.get("kernel_checked")
    if not isinstance(kernel_checked, bool):
        raise ConfigError("invalid bv_decide proof: kernel_checked must be true or false")
    non_claims = document.get("non_claims", [])
    if not isinstance(non_claims, list) or not all(
            isinstance(item, str) and item.strip() for item in non_claims):
        raise ConfigError("invalid bv_decide proof: non_claims must be non-empty strings")
    bundle = _repo_relative(where, root)
    if bundle is None or _is_generated_rel(bundle):
        raise ConfigError("invalid bv_decide proof: evidence is outside the repository")
    return {
        "schema_version": SCHEMA_VERSION,
        "kind": BV_DECIDE_KIND,
        "design": document["design"],
        "top": document["top"],
        "theorem": theorem,
        "theorems": theorems,
        "module": module,
        "path": relative,
        "lean_sha256": lean_sha,
        "axioms": axioms,
        "axiom_attestation": {"path": att_rel, "sha256": att_sha},
        "strategy": json.loads(canonical(strategy)),
        "scale": json.loads(canonical(scale)),
        "crosscheck": json.loads(canonical(crosscheck)),
        "proof_kind": proof_kind,
        "kernel_checked": kernel_checked,
        "non_claims": list(non_claims),
        "bundle": {"path": bundle, "sha256": bytes_sha256(raw)},
    }


def project_bv_decide(cfg: Any, contract: dict[str, Any], root: Path,
                      evidence: dict[str, Any]) -> dict[str, Any]:
    """Project one digest-bound ``body.evidence.bv_decide`` record."""
    if not isinstance(evidence, dict):
        raise ConfigError("invalid bv_decide proof: evidence must be an object")
    gates = project_gates(cfg, contract)
    theorem = evidence.get("theorem")
    names = sorted({entry.get("name") for entry in evidence.get("theorems", [])
                    if isinstance(entry, dict) and isinstance(entry.get("name"), str)})
    expected_theorem = gates.get("bv_decide_theorem")
    if expected_theorem is not None and theorem != expected_theorem:
        raise ConfigError(f"bv_decide_theorem_mismatch: contract declares "
                          f"{expected_theorem!r}, evidence has {theorem!r}")
    expected_theorems = gates.get("bv_decide_theorems")
    if expected_theorems is not None and names != expected_theorems:
        raise ConfigError("bv_decide_theorems_mismatch: contract theorem set "
                          f"{expected_theorems} != evidence {names}")
    expected_module = gates.get("bv_decide_module")
    if expected_module is not None and evidence.get("module") != expected_module:
        raise ConfigError("bv_decide_module_mismatch: contract declares "
                          f"{expected_module!r}, evidence has {evidence.get('module')!r}")
    expected_axioms = gates.get("bv_decide_axioms")
    if expected_axioms is not None and \
            sorted(evidence.get("axioms") or []) != expected_axioms:
        raise ConfigError("bv_decide_axioms_mismatch: contract axiom set does not "
                          "match the proof evidence")
    payload = {
        "required": gates.get("bv_decide_required", False),
        "status": ("KERNEL_TYPECHECKED" if evidence.get("kernel_checked")
                   else "UNVERIFIED"),
        "theorem": theorem,
        "theorems": evidence.get("theorems"),
        "module": evidence.get("module"),
        "path": evidence.get("path"),
        "lean_sha256": evidence.get("lean_sha256"),
        "axioms": evidence.get("axioms"),
        "axiom_attestation": evidence.get("axiom_attestation"),
        "strategy": evidence.get("strategy"),
        "scale": evidence.get("scale"),
        "crosscheck": evidence.get("crosscheck"),
        "proof_kind": evidence.get("proof_kind"),
        "non_claims": evidence.get("non_claims"),
        "tcb_ids": [entry["id"] for entry in project_tcb(cfg, contract)],
        "bundle": evidence.get("bundle"),
    }
    payload["sha256"] = canonical_hash(payload)
    return payload


def bv_decide_tcb(cfg: Any, record: dict[str, Any]) -> dict[str, Any]:
    """The issue #63 TCB entry: SAT + LRAT certificate behind each cone proof."""
    return {
        "id": BV_DECIDE_TCB_ID,
        "description": (
            f"Leaf obligations from control/data split, copy split and cone "
            f"decomposition are bit-blasted by bv_decide (SAT + LRAT) in "
            f"{record.get('path')}; {record.get('theorem')} is kernel-typechecked"),
        "why_trusted": (
            "only the fixed-width cone obligations are decided; the Python "
            "sampler is advisory and the surrounding netlist is an input"),
        "mitigation": (
            "Lean file + generated axiom attestation sha256, theorem declarations "
            "and bundle bytes re-read at verify; no native_decide or hand-written axiom"),
        "registered": list(record.get("tcb_ids") or []),
        "proof_kind": record.get("proof_kind"),
    }


# ---------------------------------------------------------------------------
# Direct SVA -> Lean subset proof evidence (issue #58)
# ---------------------------------------------------------------------------

def _sva_lean_file(raw: Any, root: Path, what: str) -> tuple[Path, str, str]:
    """Resolve a repo-relative, committed file referenced by SVA->Lean evidence."""
    if not isinstance(raw, str) or not raw.strip() or "\0" in raw or "\n" in raw:
        raise ConfigError(f"invalid sva lean proof: {what} must be a relative path")
    text = raw.strip()
    candidate = Path(text)
    if candidate.is_absolute():
        raise ConfigError(f"invalid sva lean proof: {what} must be relative: {text}")
    resolved = (root / candidate).resolve()
    relative = _repo_relative(resolved, root)
    if relative is None or _is_generated_rel(relative) or not resolved.is_file():
        raise ConfigError(f"sva_lean_evidence_missing: {what} is not a normal "
                          f"committed file inside the repository: {text}")
    return resolved, relative, text


def _sva_lean_witness(raw: Any, cfg: Any, root: Path,
                      properties: list[dict[str, Any]]) -> dict[str, Any] | None:
    """Read one antecedent-reach witness; ``None`` means no witness at all.

    A witness is a concrete frame pair, not a claim: it names the property and
    shows the antecedent reached at ``cycle`` (and, for ``##1``, the consequent
    at ``cycle + 1``).  Its bytes are hashed and its fields are checked against
    the emitter's lowering.  ``reached: false`` is accepted here and turned
    into a VACUOUS gate status, never a proof.
    """
    if raw is None:
        return None
    if not isinstance(raw, dict):
        raise ConfigError("invalid sva lean proof: witness must be an object")
    path, relative, _ = _sva_lean_file(raw.get("path"), root, "witness path")
    sha = raw.get("sha256")
    if not isinstance(sha, str) or not SHA256_PATTERN.match(sha):
        raise ConfigError("invalid sva lean proof: witness.sha256 must be 64 "
                          "lowercase hex")
    actual = file_sha256(path)
    if actual != sha:
        raise ConfigError(f"sva_lean_witness_sha256_mismatch: {relative} has "
                          f"{actual}, recorded {sha}")
    try:
        document = json.loads(path.read_bytes().decode("utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ConfigError(f"invalid sva lean witness JSON: {relative}: {exc}") from exc
    if not isinstance(document, dict) or document.get("schema_version") != SCHEMA_VERSION \
            or document.get("kind") != SVA_LEAN_WITNESS_KIND:
        raise ConfigError("invalid sva lean witness: schema_version/kind")
    prop = document.get("property")
    entry = next((item for item in properties if item["text"] == prop), None)
    if entry is None:
        raise ConfigError(f"sva_lean_witness_property_mismatch: {prop!r} is not "
                          "in the lowered subset")
    if document.get("antecedent") != entry["antecedent"]:
        raise ConfigError("sva_lean_witness_property_mismatch: antecedent")
    cycle = document.get("cycle")
    if isinstance(cycle, bool) or not isinstance(cycle, int) or cycle < 0:
        raise ConfigError("invalid sva lean witness: cycle must be a non-negative "
                          "integer")
    reached = document.get("reached")
    if not isinstance(reached, bool):
        raise ConfigError("invalid sva lean witness: reached must be true or false")
    frames = document.get("frames")
    if not isinstance(frames, list) or not frames:
        raise ConfigError("invalid sva lean witness: frames must be a non-empty list")
    checked: dict[int, dict[str, bool]] = {}
    for index, frame in enumerate(frames):
        if not isinstance(frame, dict):
            raise ConfigError(f"invalid sva lean witness: frames[{index}] must be "
                              "an object")
        when, values = frame.get("cycle"), frame.get("signals")
        if isinstance(when, bool) or not isinstance(when, int) or when < 0 \
                or not isinstance(values, dict) or not values \
                or not all(isinstance(value, bool) for value in values.values()):
            raise ConfigError(f"invalid sva lean witness: frames[{index}] needs a "
                              "cycle and a Boolean signals map")
        if when in checked:
            raise ConfigError(f"invalid sva lean witness: duplicate cycle {when}")
        checked[when] = dict(values)
    antecedent_at = checked.get(cycle, {}).get(entry["antecedent"])
    if reached and antecedent_at is not True:
        raise ConfigError("sva_lean_witness_antecedent_missing: the reached "
                          "witness does not set the antecedent at cycle")
    consequent_cycle = cycle + entry["delay"]
    consequent_at = checked.get(consequent_cycle, {}).get(entry["consequent"])
    if reached and consequent_at is not True:
        raise ConfigError("sva_lean_witness_consequent_missing: the reached "
                          "witness does not set the consequent at the observed cycle")
    return {
        "path": relative,
        "sha256": sha,
        "property": prop,
        "antecedent": entry["antecedent"],
        "consequent": entry["consequent"],
        "delay": entry["delay"],
        "cycle": cycle,
        "reached": reached,
        "frames": json.loads(canonical(frames)),
    }


def load_sva_lean(source: str | Path, cfg: Any, root: Path) -> dict[str, Any]:
    """Read and validate one ``rtllink.sva-lean-proof`` evidence document.

    The properties are lowered with the emitter's own function and signal map;
    a second naming table is never trusted.  The bundle bytes, Lean file bytes,
    theorem declarations and witness bytes are re-read here.  No Lean is run.
    """
    where = Path(source)
    try:
        raw = where.read_bytes()
    except OSError as exc:
        raise ConfigError(f"invalid sva lean proof: cannot read {where}: {exc}") from exc
    try:
        document = json.loads(raw.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ConfigError(f"invalid sva lean proof JSON: {where}: {exc}") from exc
    if not isinstance(document, dict):
        raise ConfigError("invalid sva lean proof: not a JSON object")
    if document.get("schema_version") != SCHEMA_VERSION \
            or document.get("kind") != SVA_LEAN_KIND:
        raise ConfigError("invalid sva lean proof: schema_version/kind")
    for key in ("design", "top"):
        expected = cfg.name if key == "design" else getattr(cfg, key, None)
        if document.get(key) != expected:
            raise ConfigError(f"sva_lean_origin_mismatch: {key} "
                              f"{document.get(key)!r} is not {expected!r}")
    theorem = document.get("theorem")
    if not isinstance(theorem, str) or not _LEAN_IDENTIFIER.match(theorem):
        raise ConfigError("invalid sva lean proof: theorem must be an identifier")
    theorems = document.get("theorems")
    if not isinstance(theorems, list) or not theorems or any(
            not isinstance(name, str) or not _LEAN_IDENTIFIER.match(name)
            for name in theorems) or len(set(theorems)) != len(theorems) \
            or theorem not in theorems:
        raise ConfigError("invalid sva lean proof: theorems must list distinct "
                          "identifiers including theorem")
    module = document.get("module")
    if not isinstance(module, str) or not module.strip() or any(
            not _LEAN_IDENTIFIER.match(part) for part in module.split(".")):
        raise ConfigError("invalid sva lean proof: unsafe module name")
    lean_path = root.joinpath("lean", *module.split(".")).with_suffix(".lean")
    relative = _repo_relative(lean_path, root)
    if relative is None:
        raise ConfigError("invalid sva lean proof: module outside repository")
    # The lowering is the single source of truth for the signal map, subset
    # flags and theorem names.  Evidence that disagrees is refused, not merged.
    expected = emit_sva_lean(document.get("properties"), module=module)
    if json.loads(canonical(document.get("signal_map"))) != expected["signal_map"]:
        raise ConfigError("sva_lean_signal_map_mismatch: evidence does not use "
                          "the emitter signal map")
    if json.loads(canonical(document.get("subset"))) != expected["subset"]:
        raise ConfigError("sva_lean_subset_mismatch: evidence exceeds the "
                          "single-clock, two-valued subset")
    if json.loads(canonical(document.get("operators"))) != expected["operators"]:
        raise ConfigError("sva_lean_operators_mismatch: evidence operators do not "
                          "match the lowered properties")
    lowered_names = sorted(item["theorem"] for item in expected["properties"])
    if sorted(theorems) != lowered_names:
        raise ConfigError("sva_lean_theorems_mismatch: evidence does not declare "
                          "all lowered theorem names")
    proof_kind = document.get("proof_kind")
    if proof_kind not in SVA_LEAN_PROOF_KINDS:
        raise ConfigError(f"invalid sva lean proof: proof_kind must be one of "
                          f"{list(SVA_LEAN_PROOF_KINDS)}")
    kernel_checked = document.get("kernel_checked")
    if not isinstance(kernel_checked, bool):
        raise ConfigError("invalid sva lean proof: kernel_checked must be true "
                          "or false")
    non_claims = document.get("non_claims", [])
    if not isinstance(non_claims, list) or not all(
            isinstance(item, str) and item.strip() for item in non_claims):
        raise ConfigError("invalid sva lean proof: non_claims must be non-empty "
                          "strings")
    lean_sha = document.get("lean_sha256")
    if not isinstance(lean_sha, str) or not SHA256_PATTERN.match(lean_sha):
        raise ConfigError("invalid sva lean proof: lean_sha256 must be 64 lowercase "
                          "hex")
    actual_lean = file_sha256(lean_path)
    if actual_lean is None:
        raise ConfigError(f"sva_lean_lean_file_missing: {relative}")
    if actual_lean != lean_sha:
        raise ConfigError(f"sva_lean_sha256_mismatch: {relative} has {actual_lean}, "
                          f"recorded {lean_sha}")
    try:
        source_text = lean_path.read_text(encoding="utf-8")
    except (OSError, UnicodeDecodeError) as exc:
        raise ConfigError(f"invalid sva lean proof: cannot read {relative}: {exc}") \
            from exc
    for name in lowered_names:
        if not lean_declares_theorem(source_text, name):
            raise ConfigError(f"sva_lean_theorem_missing: {name} is not declared "
                              f"in {relative}")
    witness = _sva_lean_witness(document.get("witness"), cfg, root,
                                expected["properties"])
    if not kernel_checked:
        status = "UNVERIFIED"
    elif witness is None:
        status = "WITNESS_MISSING"
    elif not witness["reached"]:
        status = "VACUOUS"
    else:
        status = "KERNEL_TYPECHECKED"
    bundle = _repo_relative(where, root)
    if bundle is None or _is_generated_rel(bundle):
        raise ConfigError("invalid sva lean proof: evidence file is outside the "
                          "repository or generated")
    return {
        "schema_version": SCHEMA_VERSION,
        "kind": SVA_LEAN_KIND,
        "design": document["design"],
        "top": document["top"],
        "theorem": theorem,
        "theorems": sorted(theorems),
        "module": module,
        "lean_path": relative,
        "lean_sha256": lean_sha,
        "subset": expected["subset"],
        "operators": expected["operators"],
        "signal_map": expected["signal_map"],
        "properties": expected["properties"],
        "witness": witness,
        "status": status,
        "proof_kind": proof_kind,
        "kernel_checked": kernel_checked,
        "non_claims": list(non_claims),
        "bundle": {"path": bundle, "sha256": bytes_sha256(raw)},
    }


def project_sva_lean(cfg: Any, contract: dict[str, Any], root: Path,
                     evidence: dict[str, Any]) -> dict[str, Any]:
    """Project one digest-bound ``evidence.sva_lean`` record."""
    if not isinstance(evidence, dict):
        raise ConfigError("invalid sva lean proof: evidence must be an object")
    gates = project_gates(cfg, contract)
    theorem = evidence.get("theorem")
    theorems = evidence.get("theorems")
    module = evidence.get("module")
    expected_theorem = gates.get("sva_lean_theorem")
    expected_theorems = gates.get("sva_lean_theorems")
    expected_module = gates.get("sva_lean_module")
    if expected_theorem is not None and theorem != expected_theorem:
        raise ConfigError("sva_lean_theorem_mismatch: contract declares "
                          f"{expected_theorem!r}, evidence has {theorem!r}")
    if expected_theorems is not None and theorems != expected_theorems:
        raise ConfigError("sva_lean_theorems_mismatch: contract declares "
                          f"{expected_theorems!r}, evidence has {theorems!r}")
    if expected_module is not None and module != expected_module:
        raise ConfigError("sva_lean_module_mismatch: contract declares "
                          f"{expected_module!r}, evidence has {module!r}")
    payload = {
        "required": gates.get("sva_lean_required", False),
        "status": evidence.get("status"),
        "theorem": theorem,
        "theorems": theorems,
        "module": module,
        "path": evidence.get("lean_path"),
        "lean_sha256": evidence.get("lean_sha256"),
        "subset": evidence.get("subset"),
        "operators": evidence.get("operators"),
        "signal_map": evidence.get("signal_map"),
        "properties": evidence.get("properties"),
        "witness": evidence.get("witness"),
        "proof_kind": evidence.get("proof_kind"),
        "non_claims": evidence.get("non_claims"),
        "tcb_ids": [entry["id"] for entry in project_tcb(cfg, contract)],
        "bundle": evidence.get("bundle"),
    }
    payload["sha256"] = canonical_hash(payload)
    return payload


def sva_lean_tcb(cfg: Any, record: dict[str, Any]) -> dict[str, Any]:
    """The issue #58 TCB entry: SVA lowering plus the Lean kernel."""
    return {
        "id": SVA_LEAN_TCB_ID,
        "description": (
            f"signoff.emit_sva_lean lowered the single-clock, two-valued "
            f"subset with PORT_ATOMS into {record.get('path')}; Lean kernel "
            f"typechecks {record.get('theorem')} with an antecedent-reach witness"),
        "why_trusted": (
            "only the lowered fixture property is claimed; the emitter signal "
            "map and the Lean kernel are trusted, no RTL assertion is proved"),
        "mitigation": (
            "bundle / witness / Lean bytes sha256 and theorem declarations "
            "re-read at verify; witness absence or vacuity is UNRESOLVED"),
        "registered": list(record.get("tcb_ids") or []),
        "proof_kind": record.get("proof_kind"),
    }


def project_coverage(cfg: Any, contract: dict[str, Any], root: Path,
                     *, kernel_checked: bool,
                     sva_evidence: dict[str, Any] | None = None) -> dict[str, Any]:
    formal = contract.get("formal") or {}
    acceptance = contract.get("acceptance") or {}
    gates = project_gates(cfg, contract)
    status = "PROVED" if kernel_checked else "UNVERIFIED"
    vacuity = "OK" if kernel_checked else "UNKNOWN"
    killed_by: dict[str, list[str]] = {}
    for target in acceptance.get("mutant_targets") or []:
        if not isinstance(target, dict):
            continue
        killer = target.get("killed_by")
        if not isinstance(killer, str):
            continue
        for name in re.findall(r"[A-Za-z_][A-Za-z0-9_]*", killer):
            killed_by.setdefault(name, []).append(target.get("name", ""))
    properties = []
    names = gates["required_theorems"] + [
        name for name in (formal.get("supporting_theorems") or [])
        if name not in gates["required_theorems"]]
    for name in names:
        properties.append({
            "id": name,
            "kind": "kernel_theorem" if name in gates["required_theorems"]
                    else "supporting_theorem",
            "status": status,
            "module": formal.get("theorem_module"),
            "statement_sha256": _statement_hash(formal, name),
            "vacuity": vacuity,
            "killed_by": sorted(set(killed_by.get(name, []))),
        })
    for transfer in formal.get("transferred") or []:
        if not isinstance(transfer, dict):
            continue
        properties.append({
            "id": transfer.get("generated"),
            "kind": "abstract_transfer",
            "status": status,
            "module": formal.get("abstract_module"),
            "statement_sha256": canonical_hash(transfer.get("abstract")),
            "vacuity": vacuity,
            "killed_by": sorted(set(killed_by.get(transfer.get("generated"), []))),
        })
    evidence = (contract.get("signoff") or {}).get("sva_evidence", [])
    if not isinstance(evidence, list):
        evidence = []
    sva = sva_evidence if sva_evidence is not None else project_sva(cfg, contract, root)
    waiver = sva.get("waiver")
    reason = (waiver["reason"] if sva_waiver_is_valid(waiver)
              else str(formal.get("sva_scope_reason", SVA_OUT_OF_SCOPE)))
    sva_status = "EXTERNAL_EVIDENCE" if sva.get("bundle") is not None \
                 else "OUT_OF_SCOPE"
    return {
        "properties": properties,
        "sva": {
            "status": sva_status,
            "reason": reason,
            "external_evidence": json.loads(canonical(evidence)),
            "evidence": sva,
        },
        "uncovered": list(formal.get("not_claimed") or []),
    }


def detail_hash(step: dict[str, Any]) -> str:
    """Hash only the deterministic whitelist of one check step."""
    detail = step.get("detail") or {}
    payload = {"name": step.get("name"), "status": step.get("status")}
    for key in DETAIL_KEYS:
        if key in detail:
            payload[key] = detail[key]
    for key, fields in (("crosscheck", CROSSCHECK_KEYS), ("axioms", AXIOM_KEYS)):
        nested = detail.get(key)
        if isinstance(nested, dict):
            payload[key] = {k: nested[k] for k in fields if k in nested}
    return canonical_hash(payload)


# ---------------------------------------------------------------------------
# X/CDC counterexample triage (issue #53): additive, digest-bound evidence
# ---------------------------------------------------------------------------

def counterexample_id(witness: Any) -> str:
    """Stable id of a recorded counterexample.

    xcheck emits the witness as plain JSON with no id of its own.  Hashing its
    canonical form makes the id identical across runs and independent of
    timestamps, paths and elapsed times.
    """
    return "cx-" + bytes_sha256(canonical(witness).encode("utf-8"))[:16]


def project_counterexamples(report: dict[str, Any]) -> list[dict[str, Any]]:
    """Counterexamples from an *executed* xcheck step, sorted by stable id.

    Only xcheck owns X/CDC witnesses: an unrelated step carrying a same-named
    key is not triage evidence.  A SKIP, or a step that claims it did not run,
    cannot produce a reviewable counterexample either.  The step-level fallback
    lets the same function re-project witnesses from ``report_ref.inline``.
    """
    found: dict[str, dict[str, Any]] = {}
    for step in report.get("steps", []):
        if not isinstance(step, dict) or step.get("name") != "xcheck":
            continue
        if step.get("status") == report_mod.SKIP:
            continue
        detail = step.get("detail")
        if isinstance(detail, dict) and "ran" in detail and not detail["ran"]:
            continue
        raw = detail.get("counterexample") if isinstance(detail, dict) else None
        if not isinstance(raw, dict):
            raw = step.get("counterexample")
        if not isinstance(raw, dict):
            continue
        witness = json.loads(canonical(raw))
        cid = counterexample_id(witness)
        found.setdefault(cid, {
            "id": cid,
            "step": str(step.get("name") or ""),
            "witness": witness,
            "detail_hash": detail_hash(step),
        })
    return [found[key] for key in sorted(found)]


def project_triage_evidence(cfg: Any, inputs: dict[str, Any],
                            counterexamples: list[dict[str, Any]]) -> dict[str, Any]:
    """The *current* hashes a recorded waiver is checked against.

    A cone is bound to the pinned netlist, every local source input (#47) and
    the counterexample id.  Rewriting one byte of RTL therefore moves both the
    aggregate input hash and the cone anchor: a waiver reviewed against the old
    cone can never keep a new design PASS.
    """
    netlist = cfg.netlist_sha256
    files = {
        entry["path"]: entry.get("sha256")
        for entry in (inputs or {}).get("files", [])
        if isinstance(entry, dict) and isinstance(entry.get("path"), str)
    }
    inputs_sha = (inputs or {}).get("sha256")
    cones = {
        item["id"]: canonical_hash({"netlist": netlist, "inputs": inputs_sha,
                                    "counterexample": item["id"]})
        for item in counterexamples
        if isinstance(item, dict) and isinstance(item.get("id"), str)
    }
    evidence = {"netlist": netlist, "inputs": inputs_sha,
                "files": files, "cones": cones}
    evidence["sha256"] = canonical_hash(evidence)
    return evidence


def normalize_triage_entry(entry: Any) -> dict[str, str]:
    """Validate and canonicalise one triage entry (unknown keys are ignored)."""
    if not isinstance(entry, dict):
        raise ConfigError("invalid triage: each entry must be a JSON object")
    cid, status = entry.get("id"), entry.get("status")
    reviewer, rationale = entry.get("reviewer"), entry.get("rationale")
    sha, target = entry.get("sha256"), entry.get("target", "cone")
    if not isinstance(cid, str) or not cid.strip():
        raise ConfigError("invalid triage: entry id must be a non-empty string")
    if status not in TRIAGE_STATUSES:
        raise ConfigError(f"invalid triage: status {status!r} for {cid!r} must be "
                          f"one of {list(TRIAGE_STATUSES)}")
    if not isinstance(reviewer, str) or not reviewer.strip():
        raise ConfigError(f"invalid triage: reviewer is empty for {cid!r}")
    if not isinstance(rationale, str) or not rationale.strip():
        raise ConfigError(f"invalid triage: rationale is empty for {cid!r}")
    if not isinstance(sha, str) or not SHA256_PATTERN.fullmatch(sha.strip().lower()):
        raise ConfigError(f"invalid triage: sha256 is not 64 lowercase hex for {cid!r}")
    if not isinstance(target, str) or not target.strip():
        raise ConfigError(f"invalid triage: target is empty for {cid!r}")
    return {
        "id": cid.strip(),
        "status": status,
        "reviewer": _one_line(reviewer),
        "rationale": _one_line(rationale),
        "sha256": sha.strip().lower(),
        "target": target.strip(),
    }


def normalize_triage_entries(entries: Any) -> list[dict[str, str]]:
    """Normalise entries and reject duplicate counterexample ids."""
    if not isinstance(entries, list):
        raise ConfigError("invalid triage: entries must be a list")
    normalized = [normalize_triage_entry(entry) for entry in entries]
    ids = [entry["id"] for entry in normalized]
    duplicates = sorted({cid for cid in ids if ids.count(cid) > 1})
    if duplicates:
        raise ConfigError(f"invalid triage: duplicate counterexample id {duplicates[0]!r}")
    return sorted(normalized, key=lambda entry: entry["id"])


def load_triage(path: str | Path) -> list[dict[str, str]]:
    """Read a ``--triage`` file; a malformed file is a config error (exit 2)."""
    where = Path(path)
    try:
        raw = where.read_bytes()
    except OSError as exc:
        raise ConfigError(f"cannot read triage: {where}: {exc}") from exc
    try:
        data = json.loads(raw.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ConfigError(f"invalid triage JSON: {where}: {exc}") from exc
    if not isinstance(data, dict):
        raise ConfigError(f"invalid triage: {where} is not a JSON object")
    if data.get("schema_version") != 1:
        raise ConfigError("invalid triage: schema_version 1 is required, got "
                          f"{data.get('schema_version')!r}")
    if data.get("kind") != TRIAGE_KIND:
        raise ConfigError(f"invalid triage: kind {TRIAGE_KIND!r} is required, "
                          f"got {data.get('kind')!r}")
    return normalize_triage_entries(data.get("entries"))


def project_triage(cfg: Any, inputs: dict[str, Any], report: dict[str, Any],
                   entries: list[dict[str, Any]] | None) -> dict[str, Any]:
    """Project the digest-bound triage section of the manifest body."""
    counterexamples = project_counterexamples(report)
    payload = {
        "entries": normalize_triage_entries(entries or []),
        "counterexamples": counterexamples,
        "evidence": project_triage_evidence(cfg, inputs, counterexamples),
    }
    return {**payload, "sha256": canonical_hash(payload)}


def triage_target_hash(evidence: Any, entry: dict[str, Any]) -> str | None:
    """The current hash of the artifact an entry claims to have reviewed."""
    if not isinstance(evidence, dict):
        return None
    target = entry.get("target", "cone")
    if target == "netlist":
        value = evidence.get("netlist")
        return value if isinstance(value, str) else None
    if target == "cone":
        cones = evidence.get("cones")
        value = cones.get(entry.get("id")) if isinstance(cones, dict) else None
        return value if isinstance(value, str) else None
    files = evidence.get("files")
    value = files.get(target) if isinstance(files, dict) else None
    return value if isinstance(value, str) else None


def triage_findings(body: dict[str, Any]) -> tuple[list[str], list[str],
                                                   list[str], list[str]]:
    """Pure triage verdicts as (config, failed, unresolved, notes) reasons."""
    config: list[str] = []
    failed: list[str] = []
    unresolved: list[str] = []
    notes: list[str] = []
    triage = body.get("triage")
    if triage is None:
        return config, failed, unresolved, notes  # pre-#53 manifest
    if not isinstance(triage, dict):
        return ["triage_invalid"], failed, unresolved, notes
    entries = triage.get("entries") or []
    counterexamples = triage.get("counterexamples") or []
    evidence = triage.get("evidence") or {}
    if not isinstance(entries, list) or not isinstance(counterexamples, list) \
            or not isinstance(evidence, dict):
        return ["triage_invalid"], failed, unresolved, notes
    reviewed: dict[str, dict[str, str]] = {}
    for raw in entries:
        try:
            entry = normalize_triage_entry(raw)
        except ConfigError:
            config.append("triage_invalid")
            continue
        if entry["id"] in reviewed:
            config.append(f"triage_duplicate:{entry['id']}")
            continue
        reviewed[entry["id"]] = entry
    seen: set[str] = set()
    for item in counterexamples:
        cid = item.get("id") if isinstance(item, dict) else None
        if not isinstance(cid, str) or not cid:
            config.append("triage_invalid")
            continue
        seen.add(cid)
        if cid not in reviewed:
            unresolved.append(f"triage_unreviewed:{cid}")
    for cid, entry in reviewed.items():
        expected = triage_target_hash(evidence, entry)
        if expected is None:
            config.append(f"triage_target_invalid:{cid}")
        elif entry["sha256"] != expected:
            unresolved.append(f"triage_stale:{cid}")
        if entry["status"] == "real-defect":
            failed.append(f"triage_real_defect:{cid}")
        if cid not in seen:
            notes.append(f"triage_orphan:{cid}")
    return config, failed, unresolved, notes


def with_triage_drift(assessment: dict[str, Any], reasons: list[str]) -> dict[str, Any]:
    """Apply file-level triage drift to an otherwise recomputed assessment."""
    merged = dict(assessment)
    merged["reasons"] = sorted(set(assessment.get("reasons") or []) | set(reasons))
    if merged.get("result") == "PASS":
        merged["result"] = "UNRESOLVED"
    return merged


def canonical_report(report: dict[str, Any]) -> str:
    """Time-independent JSON text for a stdin report carried in the manifest.

    ``check --json`` includes ``timestamp``, ``elapsed_s`` and step messages,
    so embedding its raw bytes would make the manifest digest change on every
    run.  Keep only the deterministic gate inputs (already projected into the
    body as ``report_ref`` / ``decisions``) and bind those instead.
    """
    payload = {
        "schema_version": report.get("schema_version"),
        "design": report.get("design"),
        "top": report.get("top"),
        "exit_code": report.get("exit_code"),
        "summary": report.get("summary"),
        "steps": [
            _canonical_report_step(step)
            for step in report.get("steps", [])
            if isinstance(step, dict)
        ],
    }
    # Issue #71: additive.  Reports without a counterexample VCD project
    # byte-identically to pre-#71 manifests.
    counterexample = report.get("counterexample")
    if isinstance(counterexample, dict):
        payload["counterexample"] = {
            key: counterexample.get(key)
            for key in ("path", "sha256", "step", "kind", "sources")
            if key in counterexample
        }
    return canonical(payload)


def _canonical_report_step(step: dict[str, Any]) -> dict[str, Any]:
    """One time-independent step projection; witnesses stay re-projectable."""
    projected = {"name": step.get("name"), "status": step.get("status"),
                 "detail_hash": detail_hash(step)}
    detail = step.get("detail")
    witness = detail.get("counterexample") if isinstance(detail, dict) else None
    if isinstance(witness, dict):
        # The witness is deterministic JSON.  Carrying it here -- together
        # with its detail_hash -- lets verify() re-project the counterexample
        # list from a stdin manifest instead of trusting body.triage.
        projected["counterexample"] = json.loads(canonical(witness))
    return projected


def project_vcd_ref(cfg: Any, report: dict[str, Any], root: Path) -> dict[str, Any] | None:
    """Project issue #71's diagnostic VCD as a ``{path, sha256}`` bundle.

    The VCD stays a generated artifact (#47): it is never a signoff *input*
    and never makes the source tree dirty.  Only this additive body field
    binds its bytes; reports without a VCD project to no field at all.
    """
    record = report.get("counterexample")
    if not isinstance(record, dict):
        return None
    raw_path, sha = record.get("path"), record.get("sha256")
    if not isinstance(raw_path, str) or not raw_path:
        raise ConfigError("invalid counterexample: path must be a non-empty string")
    if not isinstance(sha, str) or not SHA256_PATTERN.fullmatch(sha.strip().lower()):
        raise ConfigError("invalid counterexample: sha256 must be 64 lowercase hex")
    candidate = (Path(cfg.example_dir) / raw_path).resolve()
    relative = _repo_relative(candidate, Path(root))
    if relative is None:
        raise ConfigError("invalid counterexample: VCD path is outside the repository")
    return {
        "path": relative,
        "sha256": sha.strip().lower(),
        "step": str(record.get("step") or ""),
        "kind": str(record.get("kind") or ""),
        "sources": list(record.get("sources") or []),
    }


def project_decisions(report: dict[str, Any]) -> list[dict[str, Any]]:
    decisions = []
    for index, step in enumerate(report["steps"]):
        detail = step.get("detail") or {}
        status = step["status"]
        ran = status != report_mod.SKIP and bool(detail.get("ran", True))
        decisions.append({
            "step": step["name"],
            "status": status,
            "ran": ran,
            "index": index,
            "detail_hash": detail_hash(step),
        })
    return decisions


def _audit_step(report: dict[str, Any]) -> dict[str, Any] | None:
    for step in report["steps"]:
        if step["name"] == "audit":
            return step
    return None


def project_audit(report: dict[str, Any], cfg: Any | None = None) -> dict[str, Any]:
    step = _audit_step(report)
    detail = (step or {}).get("detail") or {}
    axioms = detail.get("axioms") or {}
    mutants_dir = Path(cfg.mutants_dir) if cfg is not None else None
    mutants = []
    for item in detail.get("mutants") or []:
        if not isinstance(item, dict):
            continue
        name = str(item.get("file", item.get("name", "")))
        mutants.append({
            "file": name,
            "sha256": (file_sha256(mutants_dir / name)
                       if mutants_dir is not None and name else None),
            "killed": item.get("killed"),
            "status": item.get("status"),
        })
    witness_path = Path(cfg.vacuity) if cfg is not None else None
    vacuity = {
        "ok": detail.get("vacuity_ok"),
        "status": detail.get("vacuity_status", "UNKNOWN"),
        "witness": str(witness_path.relative_to(cfg.example_dir))
                   if witness_path is not None and
                   witness_path.is_relative_to(cfg.example_dir)
                   else str(witness_path or "audit/vacuity.lean"),
        "witness_sha256": file_sha256(witness_path) if witness_path is not None else None,
        "detail_hash": detail_hash(step) if step else None,
    }
    total = detail.get("mutants_total", len(mutants))
    evaluated = detail.get("mutants_evaluated", 0)
    killed = detail.get("mutants_killed", 0)
    unknown = detail.get("mutants_unknown", 0)
    independent = sum(1 for m in mutants if str(m["file"]).startswith("indep_"))
    return {
        "vacuity": vacuity,
        "mutants": {
            "total": total,
            "evaluated": evaluated,
            "killed": killed,
            "unknown": unknown,
            "independent": independent,
            "capped": bool(detail.get("mutants_capped", False)),
            "entries": mutants,
        },
        "axioms": {
            "ok": bool(axioms.get("ok", False)),
            "custom": list(axioms.get("custom_axioms") or []),
            "native_decide": bool(axioms.get("native_decide", False)),
            "bv_decide": bool(axioms.get("bv_decide", False)),
            "bv_decide_allowed": bool(axioms.get("bv_decide_allowed", False)),
        },
    }


def _default_lake_build(report: dict[str, Any]) -> dict[str, Any]:
    """Attest build success from the audit's Lean results when not told otherwise.

    An undecided audit cannot attest a build either: ``None`` becomes
    UNRESOLVED in the gate, never a silent PASS and never a proof failure.
    """
    step = _audit_step(report)
    status = step.get("status") if step else None
    if report.get("exit_code") in (1, 2) or status == report_mod.FAIL:
        code = 1
    elif report.get("exit_code") == 0 and status == report_mod.PASS:
        code = 0
    else:
        code = None
    return {"exit_code": code, "source": "report:audit"}


def build_manifest(cfg: Any, report: dict[str, Any], *,
                   report_sha256: str, report_path: str = "report.json",
                   lake_build: dict[str, Any] | None = None,
                   contract: dict[str, Any] | None = None,
                   report_source: str = "file",
                   report_inline: str | None = None,
                   equivalence: dict[str, Any] | None = None,
                   triage: list[dict[str, Any]] | None = None,
                   sva_evidence: str | Path | None = None,
                   sva_waiver: str | Path | None = None,
                   lean_equiv: dict[str, Any] | None = None,
                   frontend_equiv: dict[str, Any] | None = None,
                   clr_condition: dict[str, Any] | None = None,
                   spec_connection: dict[str, Any] | None = None,
                   bv_decide_proof: dict[str, Any] | None = None,
                   sva_lean: dict[str, Any] | None = None) -> dict[str, Any]:
    """Project one deterministic sign-off document; no writes, no Lean runs.

    ``report_source`` records where the report came from.  A stdin report has
    no sibling file to re-read at verify time, so its time-independent
    projection (:func:`canonical_report`) is carried in ``report_ref.inline``
    and the digest binds it like any other body field.  The caller's
    ``report_sha256`` is replaced by the hash of that projection for stdin.

    ``equivalence`` is additive evidence (epic #14 S3): a digest-bound result
    from ``rtllink equivalence --json``.  It is stored in ``body.equivalence``
    and bound by the same digest, but it never changes ``evaluate_gate()``.
    Existing fields, including ``pins.netlist.modified``, ``tcb`` and the
    verbatim ``non_claims``, are untouched.  ``pins.inputs`` (issue #47) adds
    SHA-256 pins for the local RTL / shims / include files / patch / build
    scripts; uncommitted changes to those inputs are a config error.  The
    legacy ``pin_sha256`` projection is deliberately unchanged so pre-#47
    manifests stay verifiable.  ``tools.pins_sha256`` (issue #51) additionally
    binds the Lean toolchain, the mathlib revision and the reconciled rtllink
    version: a stale or inconsistent declaration is a config error here and a
    reported drift in :func:`verify`; the #47 input pins are not changed.

    ``triage`` (issue #53) is additive X/CDC review evidence.  It is projected
    from the counterexamples in ``report`` and the optional --triage entries
    into ``body.triage``, bound by the same digest, and re-evaluated by
    ``evaluate_gate``: an unreviewed or stale counterexample is UNRESOLVED.
    None of the #47 / #51 fields or checks change.

    ``sva_evidence`` / ``sva_waiver`` (issue #59) are external SVA evidence,
    never Lean proofs.  Their bytes, referenced logs and declared result are
    projected into ``body.coverage.sva.evidence`` and bound by the digest; a
    contract declaring ``signoff.sva_evidence_required`` makes them gate
    inputs.  SVA-to-Lean conversion is tracked separately in #58.

    ``lean_equiv`` (issue #62) is the normalised ``rtllink.lean-equivalence``
    evidence document.  It is projected into ``body.evidence.lean_equivalence``
    and adds a ``TCB-LEAN-EQUIV`` entry to ``body.tcb``; both are digest-bound.
    Without the attachment, neither field exists and the historical projection
    is unchanged.  A contract declaring ``signoff.lean_equivalence_required``
    makes this a gate input; ``verify()`` re-reads the Lean file, the theorem
    declaration and both image files instead of trusting the body.

    ``bv_decide_proof`` (issue #63) is the large-block strategy evidence: the
    control/data split, copy split, per-cone ``bv_decide`` obligations, their
    theorem names, Lean SHA, generated axiom names (plus a re-readable
    attestation) and the advisory label for Python sampling.  It is projected
    into ``body.evidence.bv_decide`` and adds ``TCB-BV-DECIDE``; both are
    digest-bound.  Without it, neither field exists and the projection is
    unchanged.  ``verify()`` re-reads the bundle, Lean file, theorem declarations
    and axiom attestation without running Lean.  The contract opts in through
    ``signoff.bv_decide_required`` (and optional name/axiom bindings).

    ``sva_lean`` (issue #58) is the direct SVA-to-Lean subset proof: the
    emitter's own lowering supplies the signal map, subset flags and theorem
    names; the bundle binds the Lean file SHA and an antecedent-reach witness.
    It is projected into ``body.evidence.sva_lean`` and adds ``TCB-SVA-LEAN``.
    Both are digest-bound; ``verify()`` re-reads them without running Lean.
    Evidence without a witness (or with ``reached: false``) is UNRESOLVED when
    ``signoff.sva_lean_required`` is declared, and the fixture stays visible
    as a note.  Without the attachment, the projection is unchanged.
    """
    require_pinned(cfg)
    if report_source not in ("file", "stdin"):
        raise ConfigError(f"invalid report source: {report_source!r}")
    if report_source == "stdin" and not isinstance(report_inline, str):
        raise ConfigError("stdin report requires its inline text")
    validate_report(report, report_path)
    check_report_fresh(cfg, report)
    # Issue #85: ``tool_root`` owns .lake / lean / tool pins / proofs and the
    # tool-side evidence; ``root`` owns only the local RTL files hashed into
    # pins.inputs and the matching git dirty watch.  They are the same path for
    # the bundled examples and differ for a standalone project outside the
    # checkout.  Passing ``root`` to the tool-side projections would look for
    # bundled proofs / vendored sources under the standalone design directory.
    tool_root = cfg.root
    root = getattr(cfg, "inputs_root", tool_root)
    contract = contract if contract is not None else load_contract(cfg)
    # Issue #51: fail closed on a missing toolchain pin or a version that is
    # not the same in pyproject.toml / lakefile.toml / __init__.py.
    tool_pins = project_tool_pins(tool_root)
    # Issue #47: bind the local files that produced the pinned netlist and
    # refuse to sign off a dirty source tree (generated artifacts excluded).
    inputs = project_inputs(cfg, contract, root)
    watch = _watch_paths(cfg, contract, root, inputs)
    tools_git = _git_info(root, watch)
    if tools_git["dirty"]:
        raise ConfigError(
            "source_dirty: signoff inputs have uncommitted changes; "
            "commit or restore them before signoff")
    pins = project_pins(cfg, contract, tool_root)
    pins["inputs"] = inputs
    # Issue #59: external SVA evidence / declared non-goal are projected into
    # coverage.sva.evidence and bound by the same digest.  No Lean runs here.
    sva = project_sva(cfg, contract, tool_root, evidence_path=sva_evidence,
                      waiver_path=sva_waiver)
    decisions = project_decisions(report)
    kernel_checked = (report.get("exit_code") == 0 and any(
        d["step"] == "audit" and d["status"] == report_mod.PASS and d["ran"]
        for d in decisions))
    summary = report["summary"]
    report_ref = {
        "source": report_source,
        "path": report_path,
        "sha256": report_sha256,
        "exit_code": report["exit_code"],
        "summary": {status: int(summary[status]) for status in STATUSES},
    }
    if report_source == "stdin":
        report_ref["inline"] = canonical_report(report)
        report_ref["sha256"] = bytes_sha256(report_ref["inline"].encode("utf-8"))
    body = {
        "report_ref": report_ref,
        "design": project_design(cfg, contract),
        "tools": {
            "rtllink": {**tools_git, "version": tool_pins["rtllink"]["version"]},
            "python": platform.python_version(),
            "lean": _lean_info(tool_root),
            "mathlib": _mathlib_info(tool_root),
            "yosys": {"declared": cfg.yosys_version, "observed": None,
                      "source": "design.toml/netlist.yosys"},
            "lake_build": dict(lake_build) if lake_build is not None
                          else _default_lake_build(report),
            "pins_sha256": canonical_hash(tool_pins),
        },
        "pins": pins,
        "proofs": project_proofs(cfg, contract, tool_root,
                                 kernel_checked=kernel_checked),
        "decisions": decisions,
        "audit": project_audit(report, cfg),
        "coverage": project_coverage(cfg, contract, tool_root,
                                     kernel_checked=kernel_checked,
                                     sva_evidence=sva),
        "triage": project_triage(cfg, inputs, report, triage),
        "tcb": project_tcb(cfg, contract),
        "non_claims": list(contract.get("non_claims") or []),
        "gates": project_gates(cfg, contract),
        "scope": {
            "crosscheck": "excluded" if any(
                d["step"] == "crosscheck"
                and (d["status"] == report_mod.SKIP or not d["ran"])
                for d in decisions) else "included",
            "xcheck": next((d["status"] for d in decisions
                            if d["step"] == "xcheck"), report_mod.SKIP),
            "rationale": "recorded from report steps; SKIP is never rewritten as PASS",
        },
    }
    # Issue #71: additive diagnostic VCD bundle.  Reports without a VCD keep
    # the exact pre-#71 body (and therefore digest); #47 inputs are untouched.
    vcd_ref = project_vcd_ref(cfg, report, _vcd_root(cfg, root))
    if vcd_ref is not None:
        body["counterexample_vcd"] = vcd_ref
    if equivalence is not None:
        # Lazy import: equivalence.py shares canonical() with this module.
        from . import equivalence as equivalence_mod
        body["equivalence"] = equivalence_mod.normalize_result(equivalence,
                                                               cfg=cfg)
    if lean_equiv is not None:
        # Issue #62: additive evidence plus an explicit transformer TCB entry.
        # Both are inside the digest; verify re-projects them from the checkout.
        record = project_lean_equivalence(cfg, contract, tool_root, lean_equiv)
        body.setdefault("evidence", {})["lean_equivalence"] = record
        body["tcb"] = [*body["tcb"], lean_equivalence_tcb(cfg, record)]
    if frontend_equiv is not None:
        # Issue #156 Task 2: additive sv2v-vs-slang equivalence evidence plus
        # its transformer TCB entry.  Both are digest-bound and re-projected
        # by verify(); existing #62/#145 fields are unchanged.
        record = project_frontend_equivalence(cfg, contract, tool_root,
                                              frontend_equiv)
        body.setdefault("evidence", {})["frontend_equivalence"] = record
        body["tcb"] = [*body["tcb"], frontend_equivalence_tcb(cfg, record)]
    if clr_condition is not None:
        # Issue #156 Task 3: additive clr_i=1 emitted-model evidence plus its
        # TCB entry.  Both are digest-bound and re-projected by verify();
        # existing #62/#145 and Task 2 fields are unchanged.
        record = project_clr_condition(cfg, contract, tool_root, clr_condition)
        body.setdefault("evidence", {})["clr_condition"] = record
        body["tcb"] = [*body["tcb"], clr_condition_tcb(cfg, record)]
    if spec_connection is not None:
        # Issue #156 Task 4: additive spec-transfer connection evidence plus its
        # TCB entry.  Both are digest-bound and re-projected by verify();
        # existing #62/#145, Task 2 and Task 3 fields are unchanged.
        record = project_spec_connection(cfg, contract, tool_root,
                                         spec_connection)
        body.setdefault("evidence", {})["spec_connection"] = record
        body["tcb"] = [*body["tcb"], spec_connection_tcb(cfg, record)]
    if bv_decide_proof is not None:
        # Issue #63: additive strategy evidence plus a SAT/LRAT transformer TCB
        # entry.  Both are inside the digest; verify re-projects from checkout.
        record = project_bv_decide(cfg, contract, tool_root, bv_decide_proof)
        body.setdefault("evidence", {})["bv_decide"] = record
        body["tcb"] = [*body["tcb"], bv_decide_tcb(cfg, record)]
    if sva_lean is not None:
        # Issue #58: additive proof evidence plus the SVA lowering TCB entry.
        # Both are inside the digest; verify re-projects from the checkout.
        record = project_sva_lean(cfg, contract, tool_root, sva_lean)
        body.setdefault("evidence", {})["sva_lean"] = record
        body["tcb"] = [*body["tcb"], sva_lean_tcb(cfg, record)]
    # Issue #187: additive TCB specification manifest for every referenced
    # TCB ID.  Existing body.tcb entries are unchanged.
    body["tcb_spec"] = project_tcb_spec(body["tcb"])
    from datetime import datetime  # local import: the digest never sees it
    return {
        "schema_version": SCHEMA_VERSION,
        "kind": KIND,
        "digest": canonical_hash(body),
        "generated_at": datetime.now().astimezone().isoformat(timespec="seconds"),
        "assessment": evaluate_gate(body),
        "body": body,
    }


# ---------------------------------------------------------------------------
# Gate policy -- a pure function of the digest-protected body
# ---------------------------------------------------------------------------

def assessment_exit(assessment: dict[str, Any]) -> int:
    """Map an assessment to the existing CLI exit-code vocabulary."""
    reasons = assessment.get("reasons", []) if isinstance(assessment, dict) else []
    if any(reason.startswith("config:") for reason in reasons):
        return 2
    result = assessment.get("result") if isinstance(assessment, dict) else None
    return {"PASS": 0, "FAIL": 1, "UNRESOLVED": 3}.get(result, 1)


def _is_placeholder(value: Any) -> bool:
    """Issue #87: an unfilled ``TODO:`` scaffold entry is not evidence."""
    return isinstance(value, str) and bool(re.match(r"\s*TODO\s*:", value,
                                                    re.IGNORECASE))


# Issue #113: a standalone wheel has no Lean/mathlib build and no toolchain
# pins.  The pins are re-projected from the checkout by ``project_tool_pins``
# (generation strict, verification relaxed), so bundling a copy in the wheel
# would either break that contract or attest to an environment that never
# produced the evidence.  Point users at the two environments that own them.
SIGNOFF_IMAGE = f"ghcr.io/kyama17/rtllink:v{_rtllink_version}"
PIN_ENVIRONMENT_GUIDANCE = (
    "sign-off needs the toolchain pins and a Lean/mathlib build that the PyPI "
    "wheel does not contain: use a source checkout "
    "(`pip install -e .` + `lake update` + `lake exe cache get`) or the GHCR "
    f"image {SIGNOFF_IMAGE}"
)
PIN_ERROR_NAMES = (
    "toolchain_pin_missing", "version_mismatch", "mathlib_revision_missing",
    "toolchain_drift", "mathlib_revision_drift", "version_drift",
)


def pin_environment_hint(reason: Any) -> str | None:
    """Issue #113: one actionable hint for a pin-related sign-off error.

    Display-only: neither the canonical error line nor the manifest body,
    digest, assessment or exit code is changed.  Unrelated reasons get None.
    """
    text = str(reason)
    for name in PIN_ERROR_NAMES:
        if name in text:
            return f"{name}: {PIN_ENVIRONMENT_GUIDANCE}"
    return None


def gate_hints(reasons: Any) -> list[str]:
    """Issue #87/#113: turn reasons into hints naming the next action.

    Pure and display-only: ``assessment.reasons``, exit codes, the manifest
    body and its digest are never changed.  Unknown reasons simply get no hint.
    """
    if isinstance(reasons, str):
        reasons = [reasons]
    if not isinstance(reasons, (list, tuple)):
        return []
    text_reasons = [str(reason) for reason in reasons]
    hints: list[str] = []
    if "mutants_independent_missing" in text_reasons:
        hints.append(
            "mutants_independent_missing: add a reviewer-authored "
            "audit/mutants/indep_*.lean mutant (auto_*/sva_* are implementer-"
            "authored) and set contract.json signoff.required_independent_mutants")
    if "non_claims_empty" in text_reasons:
        hints.append(
            "non_claims_empty: add at least one non-goal to contract.json's "
            "non_claims[] (TODO entries must be replaced with real non-claims)")
    if "non_claims_placeholder" in text_reasons:
        hints.append(
            "non_claims_placeholder: replace every TODO: entry in contract.json's "
            "non_claims[] with a real non-goal")
    for reason in text_reasons:
        if reason.startswith("undeclared_skip:"):
            step = reason.split(":", 1)[1]
            hints.append(
                f"{reason}: declare {step} in contract.json's "
                "signoff.skipped_steps[] as {step, status: SKIP, reason}, "
                "or make that step PASS")
        elif reason.startswith("skip_reason_placeholder:"):
            step = reason.split(":", 1)[1]
            hints.append(
                f"{reason}: replace the TODO: reason for {step} in contract.json's "
                "signoff.skipped_steps[] with a real non-target explanation")
        elif reason.startswith("skip_declaration_mismatch:"):
            step = reason.split(":", 1)[1]
            hints.append(
                f"{reason}: align contract.json's signoff.skipped_steps[] and "
                f"required_steps[] with the report's {step} decision")
        elif reason.startswith("required_step_missing:"):
            step = reason.split(":", 1)[1]
            hints.append(
                f"{reason}: add {step} to contract.json's "
                "signoff.required_steps[] or declare it as a SKIP")
        elif reason.startswith("required_step_failed:"):
            step = reason.split(":", 1)[1]
            hints.append(f"{reason}: the {step} step must PASS before signoff")
        elif reason == "bv_decide_not_allowed":
            hints.append(
                "bv_decide_not_allowed: set [lean] backend = \"bv_decide\" in "
                "design.toml (spec --sva generates bv_decide proofs)")
        # Issue #130 step 2: real RTL assertions enter the gate as hash-bound
        # external evidence.  Display-only, like the other hints: reasons,
        # digest, gate policy and exit codes are untouched.
        elif reason == "lean_equivalence_missing":
            hints.append(
                "lean_equivalence_missing: the contract requires kernel-checked "
                "Lean equivalence evidence; attach the reviewed "
                "rtllink.lean-equivalence result with signoff --lean-equiv "
                "<RESULT_JSON> (do not change proof_kind or weaken the contract)")
        elif reason == "lean_equivalence_unverified":
            hints.append(
                "lean_equivalence_unverified: the attached lean-equivalence "
                "evidence was not kernel-checked; supply real kernel-checked "
                "--lean-equiv evidence (no fabricated status)")
        elif reason == "sva_evidence_missing":
            hints.append(
                "sva_evidence_missing: the contract requires external SVA "
                "evidence; run an external tool (e.g. sby) on the same "
                "RTL/params, commit a kind=rtllink.sva-evidence result JSON "
                "plus its log, then pass signoff --sva-evidence <RESULT_JSON> "
                "(or declare a reviewed non-goal with --sva-waiver)")
        elif reason == "sva_evidence_waiver_not_accepted":
            hints.append(
                "sva_evidence_waiver_not_accepted: a required SVA gate needs "
                "real external proof; attach signoff "
                "--sva-evidence <RESULT_JSON>")
        elif reason == "config:input_hash_mismatch":
            hints.append(
                "config:input_hash_mismatch: an RTL/shim/include outside the "
                "inputs root changed; check design.toml's sources and "
                "[signoff] inputs_root, or set it to the project directory")
    # Issue #113: a wheel-only sign-off fails on the pin projection before any
    # manifest exists, so the same guidance is also surfaced on that path by
    # cli.cmd_signoff via pin_environment_hint().
    for reason in text_reasons:
        hint = pin_environment_hint(reason)
        if hint is not None and hint not in hints:
            hints.append(hint)
    return hints


def evaluate_gate(body: dict[str, Any]) -> dict[str, Any]:
    """Recompute ``signoff-v1`` from a manifest body -- no files, no Lean."""
    config: list[str] = []
    failed: list[str] = []
    unresolved: list[str] = []
    notes: list[str] = []

    def config_reason(text: str) -> None:
        config.append("config:" + text)

    gates = body.get("gates") or {}
    required_steps = gates.get("required_steps") or list(DEFAULT_REQUIRED_STEPS)
    declared_skips = {
        item.get("step"): item for item in (gates.get("skipped_steps") or [])
        if isinstance(item, dict) and isinstance(item.get("step"), str)
    }
    decisions = {d.get("step"): d for d in body.get("decisions", [])
                 if isinstance(d, dict)}
    for name in required_steps:
        decision = decisions.get(name)
        if name in declared_skips:
            # A step cannot be both required and declared non-target.
            failed.append(f"skip_declaration_mismatch:{name}")
        if decision is None:
            failed.append(f"required_step_missing:{name}")
            continue
        status = decision.get("status")
        if status in UNRESOLVED:
            unresolved.append(f"unresolved_step:{name}")
        elif status in (report_mod.FAIL, report_mod.ERROR):
            failed.append(f"required_step_failed:{name}")
        elif status != report_mod.PASS or not decision.get("ran"):
            # SKIP, or a step that claims PASS without actually running.
            failed.append(f"required_step_missing:{name}")
    for name, declaration in declared_skips.items():
        decision = decisions.get(name)
        # Issue #87: a scaffold TODO reason is not a non-target explanation.
        if _is_placeholder(declaration.get("reason")):
            failed.append(f"skip_reason_placeholder:{name}")
        # An exempt SKIP is a claim about the report, not a rewrite: it is
        # honoured only when the step really was skipped and did not run.
        if (decision is None or decision.get("status") != report_mod.SKIP
                or decision.get("ran")
                or declaration.get("status") != report_mod.SKIP
                or not declaration.get("reason")):
            failed.append(f"skip_declaration_mismatch:{name}")
    for name, decision in decisions.items():
        # Every SKIP in a report needs a machine-readable non-target reason in
        # the contract; otherwise deleting the declaration would silently
        # turn a non-target step into unexamined evidence.
        if decision.get("status") == report_mod.SKIP and name not in declared_skips:
            failed.append(f"undeclared_skip:{name}")

    scope = body.get("scope") or {}
    if scope.get("crosscheck") == "excluded":
        failed.append("crosscheck_excluded")

    ref = body.get("report_ref") or {}
    source = ref.get("source", "file")  # PR-S1 manifests predate this field
    if source == "stdin":
        # Visibility, not a verdict: stdin reports are verified from their
        # inline projection, not from a sibling file on disk.
        notes.append("report_source:stdin")
    elif source != "file":
        config_reason(f"report_source_invalid:{source}")
    code = ref.get("exit_code")
    if code == 2:
        config_reason("report_exit_2")
    elif code == 1:
        failed.append("report_exit_1")
    elif code == 3:
        unresolved.append("report_exit_3")
    summary = ref.get("summary") or {}
    if summary.get("TIMEOUT"):
        unresolved.append("summary_timeout")
    if summary.get("UNKNOWN"):
        unresolved.append("summary_unknown")

    # Issue #47: a manifest made from a dirty source tree is not a sign-off,
    # even if its netlist pin and proofs are otherwise consistent.  Only
    # post-#47 manifests carry `pins.inputs`, i.e. the scoped dirty flag that
    # this check describes.  Old manifests used a raw `git status` flag which
    # was true for generated artifacts, so they must not be failed here.
    rtllink = (body.get("tools") or {}).get("rtllink") or {}
    if "inputs" in (body.get("pins") or {}) and rtllink.get("dirty"):
        config_reason("source_dirty")

    # Issue #156 Task 3: a contract may explicitly declare ``audit`` as a
    # non-target skipped step (and exclude it from required_steps) for a
    # lightweight matrix workflow that only gates inventory/gen/crosscheck.
    # The skip declaration itself was already validated above, so audit-derived
    # vacuity/mutants/axioms/lake_build checks only apply when audit is in
    # scope.  Required audit contracts are completely unchanged.
    audit_in_scope = "audit" not in declared_skips
    audit = body.get("audit") or {}
    if audit_in_scope:
        vacuity = audit.get("vacuity") or {}
        vac_status = vacuity.get("status")
        if vac_status in UNRESOLVED or vacuity.get("ok") is None:
            unresolved.append("vacuity_unresolved")
        elif not vacuity.get("ok"):
            failed.append("vacuity_fail")

        mutants = audit.get("mutants") or {}
        unknown = mutants.get("unknown", 0)
        if unknown:
            # An undecided mutant is not a killed one, but it is not a survivor
            # either: compare against the evaluated denominator only.
            unresolved.append("mutants_unknown")
            if mutants.get("killed") != mutants.get("evaluated"):
                failed.append("mutants_survived")
        else:
            if mutants.get("evaluated") != mutants.get("total"):
                failed.append("mutants_incomplete")
            if mutants.get("killed") != mutants.get("total"):
                failed.append("mutants_survived")
        if mutants.get("capped"):
            failed.append("mutants_capped")
        required_independent = gates.get("required_independent_mutants",
                                         DEFAULT_REQUIRED_INDEPENDENT_MUTANTS)
        if isinstance(required_independent, bool) or not isinstance(
                required_independent, int) or required_independent < 0:
            config_reason("required_independent_mutants_invalid")
        elif (mutants.get("independent") or 0) < required_independent:
            failed.append("mutants_independent_missing")

        axioms = audit.get("axioms") or {}
        for name in axioms.get("custom") or []:
            failed.append(f"custom_axiom:{name}")
        if axioms.get("native_decide"):
            failed.append("native_decide")
        if axioms.get("bv_decide") and not axioms.get("bv_decide_allowed"):
            failed.append("bv_decide_not_allowed")
        if not axioms.get("ok") and not axioms.get("custom") \
                and not axioms.get("native_decide") \
                and not (axioms.get("bv_decide") and not axioms.get("bv_decide_allowed")):
            failed.append("axioms_unresolved")

    proofs = body.get("proofs") or {}
    proved = {p.get("name"): p for p in proofs.get("proved", [])
              if isinstance(p, dict)}
    for name in gates.get("required_theorems") or []:
        theorem = proved.get(name)
        if theorem is None:
            failed.append(f"missing_theorem:{name}")
            continue
        if not theorem.get("frozen_match"):
            config_reason(f"frozen_hash_mismatch:{name}")
        if theorem.get("status") == "UNVERIFIED":
            # An audit that did not decide cannot attest a kernel theorem;
            # that is unresolved, never a proven-false verdict.
            unresolved.append(f"theorem_unverified:{name}")
        elif theorem.get("status") != "KERNEL_TYPECHECKED":
            failed.append(f"theorem_invalid:{name}")

    non_claims = body.get("non_claims") or []
    real_claims = [claim for claim in non_claims
                   if not isinstance(claim, str) or not _is_placeholder(claim)]
    if not real_claims:
        failed.append("non_claims_empty")
    elif len(real_claims) != len(non_claims):
        failed.append("non_claims_placeholder")
    if not body.get("tcb"):
        failed.append("tcb_empty")
    if audit_in_scope:
        build = (body.get("tools") or {}).get("lake_build") or {}
        build_code = build.get("exit_code")
        if build_code is None:
            unresolved.append("lake_build_unknown")
        elif build_code != 0:
            failed.append("lake_build_failed")
    # Issue #59: SVA evidence is a gate input only when the contract declares
    # it required.  A declared non-goal is checked field by field; it never
    # turns a required-evidence gate into a silent PASS.  This stays pure:
    # file-level re-hashing belongs to verify(), as with #47 / #51 / #53.
    sva = (body.get("coverage") or {}).get("sva") or {}
    sva_evidence = sva.get("evidence")
    if sva_evidence is not None:
        if not isinstance(sva_evidence, dict):
            config_reason("sva_evidence_invalid")
        else:
            payload = {key: value for key, value in sva_evidence.items()
                       if key != "sha256"}
            if sva_evidence.get("sha256") is not None and \
                    canonical_hash(payload) != sva_evidence["sha256"]:
                config_reason("sva_evidence_sha256_mismatch")
            waiver = sva_evidence.get("waiver")
            if waiver is not None and not sva_waiver_is_valid(waiver):
                config_reason("sva_waiver_invalid")
            if gates.get("sva_evidence_required"):
                status = sva_evidence.get("status")
                bundle = sva_evidence.get("bundle")
                if status == "OUT_OF_SCOPE":
                    # A declared non-goal is not a substitute for required
                    # evidence, no matter how complete its waiver fields are.
                    failed.append("sva_evidence_waiver_not_accepted")
                elif status == "MISSING" or not isinstance(bundle, dict) \
                        or not bundle.get("sha256"):
                    failed.append("sva_evidence_missing")
                elif status == "FAIL":
                    failed.append("sva_evidence_result_fail")
                elif status == "UNKNOWN":
                    unresolved.append("sva_evidence_unresolved")
                elif status != "PASS":
                    failed.append("sva_evidence_invalid")
    elif gates.get("sva_evidence_required"):
        failed.append("sva_evidence_missing")

    # Issue #62: Lean equivalence evidence is a gate input only when the
    # contract declares it required.  A fixture is visible as a note and never
    # silently becomes an independent-image claim; file-level re-hashing and
    # theorem-presence checks live in verify(), as with #47 / #51 / #53 / #59.
    lean_required = gates.get("lean_equivalence_required", False)
    lean = (body.get("evidence") or {}).get("lean_equivalence")
    if lean is not None:
        if not isinstance(lean, dict):
            config_reason("lean_equivalence_invalid")
        else:
            payload = {key: value for key, value in lean.items()
                       if key != "sha256"}
            if lean.get("sha256") is not None and \
                    canonical_hash(payload) != lean["sha256"]:
                config_reason("lean_equivalence_sha256_mismatch")
            if lean_required and not lean.get("required"):
                config_reason("lean_equivalence_required_mismatch")
            status = lean.get("status")
            if lean_required:
                if status == "UNVERIFIED":
                    unresolved.append("lean_equivalence_unverified")
                elif status not in LEAN_EQUIV_STATUSES:
                    failed.append("lean_equivalence_invalid")
                elif gates.get("lean_equivalence_independent_image_required") \
                        and lean.get("proof_kind") != "independent-image":
                    failed.append("lean_equivalence_independent_image_missing")
                entries = [entry for entry in (body.get("tcb") or [])
                           if isinstance(entry, dict)
                           and entry.get("id") == LEAN_EQUIV_TCB_ID]
                if len(entries) != 1:
                    failed.append("lean_equivalence_tcb_missing")
            if lean.get("proof_kind") == "fixture":
                notes.append("lean_equivalence_fixture")
    elif lean_required:
        failed.append("lean_equivalence_missing")

    # Issue #156 Task 2: additive frontend-equivalence evidence.  When attached
    # it is always checked for self-consistency and its TCB entry; it gates only
    # if a contract opts in through lean_equivalence_frontend_required.
    frontend_required = gates.get("lean_equivalence_frontend_required", False)
    frontend = (body.get("evidence") or {}).get("frontend_equivalence")
    if frontend is not None:
        if not isinstance(frontend, dict):
            config_reason("frontend_equivalence_invalid")
        else:
            payload = {key: value for key, value in frontend.items()
                       if key != "sha256"}
            if frontend.get("sha256") is not None and \
                    canonical_hash(payload) != frontend["sha256"]:
                config_reason("frontend_equivalence_sha256_mismatch")
            if frontend_required and not frontend.get("required"):
                config_reason("frontend_equivalence_required_mismatch")
            status = frontend.get("status")
            if status not in FRONTEND_EQUIV_STATUSES:
                failed.append("frontend_equivalence_invalid")
            elif frontend_required and status == "UNVERIFIED":
                unresolved.append("frontend_equivalence_unverified")
            entries = [entry for entry in (body.get("tcb") or [])
                       if isinstance(entry, dict)
                       and entry.get("id") == FRONTEND_EQUIV_TCB_ID]
            if len(entries) != 1:
                failed.append("frontend_equivalence_tcb_missing")
    elif frontend_required:
        failed.append("frontend_equivalence_missing")

    # Issue #156 Task 3: additive clr_i=1 evidence.  When attached it is always
    # checked for self-consistency and its TCB entry; it gates only if a
    # contract opts in through lean_equivalence_clr_required.
    clr_required = gates.get("lean_equivalence_clr_required", False)
    clr = (body.get("evidence") or {}).get("clr_condition")
    if clr is not None:
        if not isinstance(clr, dict):
            config_reason("clr_condition_invalid")
        else:
            payload = {key: value for key, value in clr.items()
                       if key != "sha256"}
            if clr.get("sha256") is not None and \
                    canonical_hash(payload) != clr["sha256"]:
                config_reason("clr_condition_sha256_mismatch")
            if clr_required and not clr.get("required"):
                config_reason("clr_condition_required_mismatch")
            status = clr.get("status")
            if status not in CLR_CONDITION_STATUSES:
                failed.append("clr_condition_invalid")
            elif clr_required and status == "UNVERIFIED":
                unresolved.append("clr_condition_unverified")
            entries = [entry for entry in (body.get("tcb") or [])
                       if isinstance(entry, dict)
                       and entry.get("id") == CLR_CONDITION_TCB_ID]
            if len(entries) != 1:
                failed.append("clr_condition_tcb_missing")
    elif clr_required:
        failed.append("clr_condition_missing")

    # Issue #156 Task 4 (second half): additive spec-connection evidence.
    spec_required = gates.get("lean_equivalence_spec_connection_required", False)
    spec = (body.get("evidence") or {}).get("spec_connection")
    if spec is not None:
        if not isinstance(spec, dict):
            config_reason("spec_connection_invalid")
        else:
            payload = {key: value for key, value in spec.items()
                       if key != "sha256"}
            if spec.get("sha256") is not None and \
                    canonical_hash(payload) != spec["sha256"]:
                config_reason("spec_connection_sha256_mismatch")
            if spec_required and not spec.get("required"):
                config_reason("spec_connection_required_mismatch")
            status = spec.get("status")
            if status not in SPEC_CONNECTION_STATUSES:
                failed.append("spec_connection_invalid")
            elif spec_required and status == "UNVERIFIED":
                unresolved.append("spec_connection_unverified")
            entries = [entry for entry in (body.get("tcb") or [])
                       if isinstance(entry, dict)
                       and entry.get("id") == SPEC_CONNECTION_TCB_ID]
            if len(entries) != 1:
                failed.append("spec_connection_tcb_missing")
    elif spec_required:
        failed.append("spec_connection_missing")

    # Issue #63: a bv_decide proof is a gate input only when the contract says
    # so.  File-level re-hashing and theorem/axiom re-reads belong to verify(),
    # as with #47 / #51 / #53 / #59 / #62; here everything is body-only.
    bv_required = gates.get("bv_decide_required", False)
    bv = (body.get("evidence") or {}).get("bv_decide")
    if bv is not None:
        if not isinstance(bv, dict):
            config_reason("bv_decide_invalid")
        else:
            payload = {key: value for key, value in bv.items() if key != "sha256"}
            if bv.get("sha256") is not None and \
                    canonical_hash(payload) != bv["sha256"]:
                config_reason("bv_decide_sha256_mismatch")
            if bv_required and not bv.get("required"):
                config_reason("bv_decide_required_mismatch")
            crosscheck = bv.get("crosscheck")
            if not isinstance(crosscheck, dict) or crosscheck.get("role") != "advisory":
                config_reason("bv_decide_crosscheck_role_invalid")
            else:
                # Visibility, never a verdict: Python sampling is not coverage.
                notes.append("bv_decide_crosscheck_advisory")
            if bv.get("proof_kind") == "fixture":
                notes.append("bv_decide_fixture")
            if bv.get("proof_kind") == "scale-opt-in":
                notes.append("bv_decide_scale_opt_in")
            if bv_required:
                status = bv.get("status")
                if status == "UNVERIFIED":
                    unresolved.append("bv_decide_unverified")
                elif status not in BV_DECIDE_STATUSES:
                    failed.append("bv_decide_invalid")
                else:
                    strategy = bv.get("strategy")
                    if not isinstance(strategy, dict) or not all(
                            strategy.get(key) is True for key in
                            ("control_data_split", "copy_split", "cone_bv_decide")) \
                            or strategy.get("backend") != "bv_decide" \
                            or strategy.get("certificate") != "SAT+LRAT":
                        failed.append("bv_decide_strategy_incomplete")
                    axioms = bv.get("axioms")
                    if not isinstance(axioms, list) or not axioms:
                        failed.append("bv_decide_axioms_missing")
                    else:
                        allowed_axioms = gates.get("bv_decide_axioms")
                        if allowed_axioms is not None and sorted(axioms) != allowed_axioms:
                            config_reason("bv_decide_axioms_mismatch")
                        for name in axioms:
                            if not isinstance(name, str) \
                                    or not BV_DECIDE_GENERATED_AXIOM.match(name):
                                failed.append("bv_decide_axiom_not_allowed")
                    declared_theorem = gates.get("bv_decide_theorem")
                    if declared_theorem is not None and \
                            bv.get("theorem") != declared_theorem:
                        config_reason("bv_decide_theorem_mismatch")
                    declared_theorems = gates.get("bv_decide_theorems")
                    if declared_theorems is not None:
                        names = sorted({entry.get("name") for entry in
                                        (bv.get("theorems") or [])
                                        if isinstance(entry, dict)
                                        and isinstance(entry.get("name"), str)})
                        if names != declared_theorems:
                            config_reason("bv_decide_theorems_mismatch")
                    declared_module = gates.get("bv_decide_module")
                    if declared_module is not None and \
                            bv.get("module") != declared_module:
                        config_reason("bv_decide_module_mismatch")
                    entries = [entry for entry in (body.get("tcb") or [])
                               if isinstance(entry, dict)
                               and entry.get("id") == BV_DECIDE_TCB_ID]
                    if len(entries) != 1:
                        failed.append("bv_decide_tcb_missing")
    elif bv_required:
        failed.append("bv_decide_missing")

    # Issue #58: the SVA-to-Lean proof is a gate input only when the contract
    # declares it required.  A missing or vacuous antecedent-reach witness is
    # UNRESOLVED, never a silent PASS; file-level re-hashing and theorem/subset
    # re-reads belong to verify().  Everything here is body-only.
    sva_lean_required = gates.get("sva_lean_required", False)
    svl = (body.get("evidence") or {}).get("sva_lean")
    if svl is not None:
        if not isinstance(svl, dict):
            config_reason("sva_lean_invalid")
        else:
            payload = {key: value for key, value in svl.items() if key != "sha256"}
            if svl.get("sha256") is not None and \
                    canonical_hash(payload) != svl["sha256"]:
                config_reason("sva_lean_sha256_mismatch")
            if sva_lean_required and not svl.get("required"):
                config_reason("sva_lean_required_mismatch")
            if svl.get("proof_kind") == "fixture":
                notes.append("sva_lean_fixture")
            status = svl.get("status")
            if sva_lean_required:
                if status == "UNVERIFIED":
                    unresolved.append("sva_lean_unverified")
                elif status == "WITNESS_MISSING":
                    unresolved.append("sva_lean_witness_missing")
                elif status == "VACUOUS":
                    unresolved.append("sva_lean_vacuous")
                elif status not in SVA_LEAN_STATUSES:
                    failed.append("sva_lean_invalid")
                else:
                    witness = svl.get("witness")
                    if not isinstance(witness, dict) or witness.get("reached") is not True:
                        unresolved.append("sva_lean_witness_missing")
                    declared_theorem = gates.get("sva_lean_theorem")
                    if declared_theorem is not None and \
                            svl.get("theorem") != declared_theorem:
                        config_reason("sva_lean_theorem_mismatch")
                    declared_theorems = gates.get("sva_lean_theorems")
                    if declared_theorems is not None and \
                            svl.get("theorems") != declared_theorems:
                        config_reason("sva_lean_theorems_mismatch")
                    declared_module = gates.get("sva_lean_module")
                    if declared_module is not None and \
                            svl.get("module") != declared_module:
                        config_reason("sva_lean_module_mismatch")
                    entries = [entry for entry in (body.get("tcb") or [])
                               if isinstance(entry, dict)
                               and entry.get("id") == SVA_LEAN_TCB_ID]
                    if len(entries) != 1:
                        failed.append("sva_lean_tcb_missing")
    elif sva_lean_required:
        failed.append("sva_lean_missing")
    if gates.get("timeout_source") and gates["timeout_source"] != "default":
        # Visibility, not a verdict: a raised limit is never hidden.
        notes.append(f"timeout_source:{gates['timeout_source']}")

    # Issue #53: triage is evaluated from the digest-bound body only -- this
    # function stays pure (no files, no Lean) as signoff-v1 requires.
    t_config, t_failed, t_unresolved, t_notes = triage_findings(body)
    config.extend("config:" + reason for reason in t_config)
    failed.extend(t_failed)
    unresolved.extend(t_unresolved)
    notes.extend(t_notes)

    reasons = sorted(set(failed)) + sorted(set(unresolved)) + sorted(set(notes))
    if config:
        result = "FAIL"
        reasons = sorted(set(config)) + reasons
    elif failed:
        result = "FAIL"
    elif unresolved:
        result = "UNRESOLVED"
    else:
        result = "PASS"
    return {"policy": POLICY, "result": result, "reasons": reasons}


# ---------------------------------------------------------------------------
# Standalone verification
# ---------------------------------------------------------------------------

def _config_error_assessment(text: str, *, original: dict[str, Any] | None = None,
                             policy: str = POLICY) -> dict[str, Any]:
    base = original or {}
    return {
        "policy": policy,
        "result": "FAIL",
        "reasons": sorted(set(["config:" + text, *base.get("reasons", [])])),
    }


def verify(signoff_path: str | Path, *, cfg: Any | None = None) -> dict[str, Any]:
    """Verify one manifest: digest, report bytes, projections and policy.

    Returns an assessment.  Exit code 2 reasons start with ``config:``;
    callers use :func:`assessment_exit`.  No Lean is executed and no file is
    modified.

    ``cfg`` is an optional caller-supplied :class:`DesignConfig`.  Issue #57's
    matrix manifests are derived from a base design plus a ``[matrix]`` entry,
    so their sibling ``design.toml`` cannot re-derive that configuration on its
    own.  Passing the derived cfg makes the same verification reusable there
    without changing the default (sibling ``design.toml``) behaviour.
    """
    path = Path(signoff_path)
    try:
        raw = path.read_bytes()
    except OSError as exc:
        return _config_error_assessment(f"manifest_unreadable:{path}: {exc}")
    try:
        document = json.loads(raw.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        return _config_error_assessment(f"invalid_manifest:{path}: {exc}")
    if not isinstance(document, dict):
        return _config_error_assessment("invalid_manifest: not a JSON object")
    stored = document.get("assessment")
    if not isinstance(stored, dict):
        stored = {"policy": POLICY, "result": "FAIL", "reasons": []}
    if document.get("schema_version") != SCHEMA_VERSION \
            or document.get("kind") != KIND \
            or not isinstance(document.get("body"), dict) \
            or not isinstance(document.get("digest"), str) \
            or not isinstance(document.get("generated_at"), str):
        return _config_error_assessment("invalid_manifest: missing top-level keys",
                                        original=stored)
    body = document["body"]
    if canonical_hash(body) != document["digest"]:
        return _config_error_assessment("digest_mismatch", original=stored)

    errors: list[str] = []
    triage_drift: list[str] = []  # file-level waiver expiry, not a config error
    # Issue #53: the counterexample list is re-projected from report_ref, never
    # taken from the manifest body alone (review of PR #56).
    reported_counterexamples: list[dict[str, Any]] | None = None
    ref = body.get("report_ref") or {}
    source = ref.get("source", "file")  # PR-S1 manifests predate this field
    if source == "stdin":
        # A pipe leaves no file to re-read.  The report's deterministic
        # projection is inside the digest-protected body: check its hash and
        # that it still agrees with the projected gate inputs.
        inline = ref.get("inline")
        if not isinstance(inline, str):
            errors.append("report_ref_inline_missing")
        else:
            try:
                inline_report = json.loads(inline)
                validate_report(inline_report, "<stdin>")
            except (json.JSONDecodeError, ConfigError):
                errors.append("report_ref_inline_invalid")
            else:
                reported_counterexamples = project_counterexamples(inline_report)
                if canonical(inline_report) != inline:
                    # The inline projection is itself canonical JSON; no
                    # timestamp, indentation or step message may sneak in.
                    errors.append("report_ref_inline_nondeterministic")
                elif bytes_sha256(inline.encode("utf-8")) != ref.get("sha256"):
                    errors.append("report_ref_mismatch")
                design = body.get("design") or {}
                body_hashes = [d.get("detail_hash") for d in body.get("decisions", [])
                               if isinstance(d, dict)]
                inline_hashes = [s.get("detail_hash") for s in inline_report["steps"]]
                if (inline_report.get("exit_code") != ref.get("exit_code")
                        or inline_report.get("summary") != ref.get("summary")
                        or inline_report.get("design") != design.get("name")
                        or inline_report.get("top") != design.get("top")
                        or inline_hashes != body_hashes):
                    errors.append("report_ref_inline_mismatch")
    elif source == "file":
        report_path = path.parent / str(ref.get("path", "report.json"))
        actual_sha = file_sha256(report_path)
        if actual_sha is None:
            errors.append(f"report_ref_missing:{ref.get('path')}")
        elif actual_sha != ref.get("sha256"):
            errors.append("report_ref_mismatch")
        else:
            try:
                report_obj, _ = load_report(report_path)
            except ConfigError as exc:
                errors.append("report_ref_invalid:" + _one_line(exc))
            else:
                reported_counterexamples = project_counterexamples(report_obj)
    else:
        errors.append(f"report_ref_source_invalid:{source}")

    design_path = path.parent / "design.toml"
    if cfg is None and not design_path.is_file():
        errors.append("design_toml_missing")
    else:
        try:
            if cfg is None:
                cfg = load_config(design_path)
            contract = load_contract(cfg)
            # Issue #85: same split as build_manifest() -- tool pins stay on
            # the tool checkout, local inputs on the design's inputs root.
            tool_root = cfg.root
            root = getattr(cfg, "inputs_root", tool_root)
            # Issue #71: additive VCD bundle.  Old manifests have no such
            # field and skip this check entirely.  The VCD is a generated
            # artifact (#47), so only its bytes are bound here.
            vcd = body.get("counterexample_vcd")
            if isinstance(vcd, dict):
                vcd_path = Path(_vcd_root(cfg, root)) / str(vcd.get("path") or "")
                actual_vcd_sha = (file_sha256(vcd_path)
                                  if vcd_path.is_file() else None)
                if actual_vcd_sha is None:
                    errors.append("vcd_missing")
                elif actual_vcd_sha != str(vcd.get("sha256") or "").strip().lower():
                    errors.append("vcd_sha256_mismatch")
            expected_design = project_design(cfg, contract)
            if expected_design.get("fingerprint") != \
                    (body.get("design") or {}).get("fingerprint"):
                errors.append("stale_report:design_mismatch")
            expected_pins = project_pins(cfg, contract, tool_root, strict=False)
            if expected_pins["pin_sha256"] != (body.get("pins") or {}).get("pin_sha256"):
                errors.append("pin_mismatch")
            # Issue #47: recompute every local input hash.  A pre-#47 manifest
            # has no `inputs` field; it cannot be re-bound and is left to the
            # existing (netlist-only) checks for backwards compatibility.
            recorded_inputs = (body.get("pins") or {}).get("inputs")
            recomputed = project_inputs(cfg, contract, root, strict=False)
            if recorded_inputs is not None:
                if recomputed != recorded_inputs or not inputs_agree_with_frozen(
                        contract, recomputed):
                    errors.append("input_hash_mismatch")
                if _git_info(root, _watch_paths(cfg, contract, root,
                                                recomputed))["dirty"]:
                    errors.append("source_dirty")
            # Issue #53: re-bind triage evidence against the current checkout.
            # An expired waiver is UNRESOLVED (a gate verdict), not a config
            # error: the #47 / #51 checks above keep their own exit-2 reasons.
            triage = body.get("triage")
            if isinstance(triage, dict):
                payload = {key: triage[key] for key in
                           ("entries", "counterexamples", "evidence")
                           if key in triage}
                if triage.get("sha256") is not None and \
                        canonical_hash(payload) != triage["sha256"]:
                    errors.append("triage_sha256_mismatch")
                recorded_cxs = [
                    cx for cx in (triage.get("counterexamples") or [])
                    if isinstance(cx, dict) and isinstance(cx.get("id"), str)]
                if reported_counterexamples is not None:
                    recorded_by_id = {cx["id"]: cx for cx in recorded_cxs}
                    reported_by_id = {cx["id"]: cx for cx in reported_counterexamples}
                    if set(recorded_by_id) != set(reported_by_id):
                        errors.append("triage_counterexample_set_mismatch")
                    for cid, cx in recorded_by_id.items():
                        other = reported_by_id.get(cid)
                        if other is not None and \
                                canonical_hash(cx.get("witness")) != \
                                canonical_hash(other.get("witness")):
                            errors.append(f"triage_counterexample_changed:{cid}")
                anchors_from = (recorded_cxs if reported_counterexamples is None
                                else reported_counterexamples)
                current = project_triage_evidence(cfg, recomputed, anchors_from)
                if current != triage.get("evidence"):
                    for raw in triage.get("entries") or []:
                        if not isinstance(raw, dict):
                            continue
                        expected = triage_target_hash(current, raw)
                        sha = raw.get("sha256")
                        if isinstance(sha, str) and expected != sha.lower():
                            triage_drift.append(f"triage_stale:{raw.get('id')}")
                    if not triage_drift:
                        triage_drift.append("triage_evidence_drift")
            if project_gates(cfg, contract) != body.get("gates"):
                errors.append("gates_mismatch")
            # Issue #59: re-read the external SVA evidence / non-goal waiver
            # from the checkout.  The body is digest-bound but never a second
            # source of truth: re-hash its files and re-project every field,
            # exactly as #47 / #51 / #53 re-derive their evidence.
            sva_section = (body.get("coverage") or {}).get("sva")
            recorded_sva = sva_section.get("evidence") \
                if isinstance(sva_section, dict) else None
            if recorded_sva is not None:
                if not isinstance(recorded_sva, dict):
                    errors.append("sva_evidence_invalid")
                else:
                    payload = {key: value for key, value in recorded_sva.items()
                               if key != "sha256"}
                    if recorded_sva.get("sha256") is not None and \
                            canonical_hash(payload) != recorded_sva["sha256"]:
                        errors.append("sva_evidence_sha256_mismatch")
                    evidence_path = None
                    bundle = recorded_sva.get("bundle")
                    if bundle is not None:
                        if not isinstance(bundle, dict) or not isinstance(
                                bundle.get("path"), str):
                            errors.append("sva_evidence_invalid")
                        else:
                            candidate = (tool_root / bundle["path"]).resolve()
                            if not candidate.is_relative_to(tool_root) \
                                    or not candidate.is_file():
                                errors.append("sva_evidence_bundle_missing")
                            else:
                                evidence_path = candidate
                                if file_sha256(candidate) != bundle.get("sha256"):
                                    errors.append("sva_evidence_hash_mismatch")
                    recorded_files = recorded_sva.get("files")
                    if recorded_files is not None and not isinstance(recorded_files, list):
                        errors.append("sva_evidence_invalid")
                    for item in recorded_files or []:
                        if not isinstance(item, dict) or not isinstance(
                                item.get("path"), str):
                            errors.append("sva_evidence_invalid")
                            continue
                        candidate = (tool_root / item["path"]).resolve()
                        if not candidate.is_relative_to(tool_root) or not candidate.is_file():
                            errors.append("sva_evidence_file_missing")
                        elif file_sha256(candidate) != item.get("sha256"):
                            errors.append("sva_evidence_hash_mismatch")
                    waiver_path = None
                    waiver = recorded_sva.get("waiver")
                    if waiver is not None:
                        if not isinstance(waiver, dict) or not isinstance(
                                waiver.get("path"), str):
                            errors.append("sva_waiver_invalid")
                        else:
                            candidate = (tool_root / waiver["path"]).resolve()
                            if not candidate.is_relative_to(tool_root) \
                                    or not candidate.is_file():
                                errors.append("sva_waiver_missing")
                            else:
                                waiver_path = candidate
                                if file_sha256(candidate) != waiver.get("sha256"):
                                    errors.append("sva_waiver_hash_mismatch")
                    try:
                        current_sva = project_sva(cfg, contract, tool_root,
                                                  evidence_path=evidence_path,
                                                  waiver_path=waiver_path)
                    except ConfigError:
                        errors.append("sva_evidence_invalid")
                    else:
                        if current_sva != recorded_sva:
                            errors.append("sva_evidence_changed")
            # Issue #62: re-read the Lean equivalence evidence from the
            # checkout.  The body is digest-bound but never a second source of
            # truth: bundle bytes, Lean file bytes, the theorem declaration and
            # both image bytes are re-derived here.  No Lean is executed.
            recorded_lean = (body.get("evidence") or {}).get("lean_equivalence")
            if recorded_lean is not None:
                if not isinstance(recorded_lean, dict):
                    errors.append("lean_equivalence_invalid")
                else:
                    payload = {key: value for key, value in recorded_lean.items()
                               if key != "sha256"}
                    if recorded_lean.get("sha256") is not None and \
                            canonical_hash(payload) != recorded_lean["sha256"]:
                        errors.append("lean_equivalence_sha256_mismatch")
                    bundle = recorded_lean.get("bundle")
                    if not isinstance(bundle, dict) or not isinstance(
                            bundle.get("path"), str):
                        errors.append("lean_equivalence_invalid")
                    else:
                        candidate = (tool_root / bundle["path"]).resolve()
                        if not candidate.is_relative_to(tool_root) or not candidate.is_file():
                            errors.append("lean_equivalence_bundle_missing")
                        else:
                            if file_sha256(candidate) != bundle.get("sha256"):
                                errors.append("lean_equivalence_bundle_sha256_mismatch")
                            try:
                                current_lean = project_lean_equivalence(
                                    cfg, contract, tool_root,
                                    load_lean_equivalence(candidate, cfg, tool_root,
                                                          contract=contract))
                            except ConfigError as exc:
                                text = str(exc)
                                if "lean_equivalence_sha256_mismatch" in text:
                                    errors.append("lean_equivalence_sha256_mismatch")
                                elif "lean_equivalence_theorem_missing" in text:
                                    errors.append("lean_equivalence_theorem_missing")
                                elif "lean_equivalence_image" in text:
                                    errors.append("lean_equivalence_image_mismatch")
                                else:
                                    errors.append("lean_equivalence_invalid")
                            else:
                                if current_lean != recorded_lean:
                                    errors.append("lean_equivalence_changed")
                    entries = [entry for entry in (body.get("tcb") or [])
                               if isinstance(entry, dict)
                               and entry.get("id") == LEAN_EQUIV_TCB_ID]
                    if entries != [lean_equivalence_tcb(cfg, recorded_lean)]:
                        errors.append("lean_equivalence_tcb_mismatch")
            # Issue #156 Task 2: re-read the frontend-equivalence evidence from
            # the checkout.  Bundle bytes, Lean bytes, all theorem declarations,
            # three image bytes and the axiom whitelist are re-derived here.
            recorded_frontend = (body.get("evidence") or {}).get("frontend_equivalence")
            if recorded_frontend is not None:
                if not isinstance(recorded_frontend, dict):
                    errors.append("frontend_equivalence_invalid")
                else:
                    payload = {key: value for key, value in recorded_frontend.items()
                               if key != "sha256"}
                    if recorded_frontend.get("sha256") is not None and \
                            canonical_hash(payload) != recorded_frontend["sha256"]:
                        errors.append("frontend_equivalence_sha256_mismatch")
                    bundle = recorded_frontend.get("bundle")
                    if not isinstance(bundle, dict) or not isinstance(
                            bundle.get("path"), str):
                        errors.append("frontend_equivalence_invalid")
                    else:
                        candidate = (tool_root / bundle["path"]).resolve()
                        if not candidate.is_relative_to(tool_root) or not candidate.is_file():
                            errors.append("frontend_equivalence_bundle_missing")
                        else:
                            if file_sha256(candidate) != bundle.get("sha256"):
                                errors.append("frontend_equivalence_bundle_sha256_mismatch")
                            try:
                                current_frontend = project_frontend_equivalence(
                                    cfg, contract, tool_root,
                                    load_frontend_equivalence(
                                        candidate, cfg, tool_root,
                                        contract=contract))
                            except ConfigError as exc:
                                text = str(exc)
                                if "frontend_equivalence_sha256_mismatch" in text:
                                    errors.append("frontend_equivalence_sha256_mismatch")
                                elif "frontend_equivalence_theorem_missing" in text:
                                    errors.append("frontend_equivalence_theorem_missing")
                                elif "frontend_equivalence_image" in text:
                                    errors.append("frontend_equivalence_image_mismatch")
                                elif "frontend_equivalence_theorems_mismatch" in text:
                                    errors.append("frontend_equivalence_theorem_mismatch")
                                elif "frontend_equivalence_axiom" in text:
                                    errors.append("frontend_equivalence_axiom_not_allowed")
                                else:
                                    errors.append("frontend_equivalence_invalid")
                            else:
                                if current_frontend != recorded_frontend:
                                    errors.append("frontend_equivalence_changed")
                    entries = [entry for entry in (body.get("tcb") or [])
                               if isinstance(entry, dict)
                               and entry.get("id") == FRONTEND_EQUIV_TCB_ID]
                    if entries != [frontend_equivalence_tcb(cfg, recorded_frontend)]:
                        errors.append("frontend_equivalence_tcb_mismatch")
            # Issue #156 Task 3: re-read the clr_i=1 evidence from the checkout.
            # Bundle bytes, Lean bytes, all theorem declarations, three image
            # bytes, three model bytes and the axiom whitelist are re-derived.
            recorded_clr = (body.get("evidence") or {}).get("clr_condition")
            if recorded_clr is not None:
                if not isinstance(recorded_clr, dict):
                    errors.append("clr_condition_invalid")
                else:
                    payload = {key: value for key, value in recorded_clr.items()
                               if key != "sha256"}
                    if recorded_clr.get("sha256") is not None and \
                            canonical_hash(payload) != recorded_clr["sha256"]:
                        errors.append("clr_condition_sha256_mismatch")
                    bundle = recorded_clr.get("bundle")
                    if not isinstance(bundle, dict) or not isinstance(
                            bundle.get("path"), str):
                        errors.append("clr_condition_invalid")
                    else:
                        candidate = (tool_root / bundle["path"]).resolve()
                        if not candidate.is_relative_to(tool_root) or not candidate.is_file():
                            errors.append("clr_condition_bundle_missing")
                        else:
                            if file_sha256(candidate) != bundle.get("sha256"):
                                errors.append("clr_condition_bundle_sha256_mismatch")
                            try:
                                current_clr = project_clr_condition(
                                    cfg, contract, tool_root,
                                    load_clr_condition(
                                        candidate, cfg, tool_root,
                                        contract=contract))
                            except ConfigError as exc:
                                text = str(exc)
                                if "clr_condition_sha256_mismatch" in text:
                                    errors.append("clr_condition_sha256_mismatch")
                                elif "clr_condition_theorem_missing" in text:
                                    errors.append("clr_condition_theorem_missing")
                                elif "clr_condition_image" in text:
                                    errors.append("clr_condition_image_mismatch")
                                elif "clr_condition_model" in text:
                                    errors.append("clr_condition_model_mismatch")
                                elif "clr_condition_theorems_mismatch" in text:
                                    errors.append("clr_condition_theorem_mismatch")
                                elif "clr_condition_axiom" in text:
                                    errors.append("clr_condition_axiom_not_allowed")
                                else:
                                    errors.append("clr_condition_invalid")
                            else:
                                if current_clr != recorded_clr:
                                    errors.append("clr_condition_changed")
                    entries = [entry for entry in (body.get("tcb") or [])
                               if isinstance(entry, dict)
                               and entry.get("id") == CLR_CONDITION_TCB_ID]
                    if entries != [clr_condition_tcb(cfg, recorded_clr)]:
                        errors.append("clr_condition_tcb_mismatch")
            # Issue #156 Task 4: re-read the spec-connection evidence from the
            # checkout.  Bundle bytes, Lean bytes, all theorem declarations,
            # three image bytes, three model bytes, pinned legacy files and the
            # axiom whitelist are re-derived here.
            recorded_spec = (body.get("evidence") or {}).get("spec_connection")
            if recorded_spec is not None:
                if not isinstance(recorded_spec, dict):
                    errors.append("spec_connection_invalid")
                else:
                    payload = {key: value for key, value in recorded_spec.items()
                               if key != "sha256"}
                    if recorded_spec.get("sha256") is not None and \
                            canonical_hash(payload) != recorded_spec["sha256"]:
                        errors.append("spec_connection_sha256_mismatch")
                    bundle = recorded_spec.get("bundle")
                    if not isinstance(bundle, dict) or not isinstance(
                            bundle.get("path"), str):
                        errors.append("spec_connection_invalid")
                    else:
                        candidate = (tool_root / bundle["path"]).resolve()
                        if not candidate.is_relative_to(tool_root) or not candidate.is_file():
                            errors.append("spec_connection_bundle_missing")
                        else:
                            if file_sha256(candidate) != bundle.get("sha256"):
                                errors.append("spec_connection_bundle_sha256_mismatch")
                            try:
                                current_spec = project_spec_connection(
                                    cfg, contract, tool_root,
                                    load_spec_connection(
                                        candidate, cfg, tool_root,
                                        contract=contract))
                            except ConfigError as exc:
                                text = str(exc)
                                if "spec_connection_sha256_mismatch" in text:
                                    errors.append("spec_connection_sha256_mismatch")
                                elif "spec_connection_theorem_missing" in text:
                                    errors.append("spec_connection_theorem_missing")
                                elif "spec_connection_image" in text:
                                    errors.append("spec_connection_image_mismatch")
                                elif "spec_connection_model" in text:
                                    errors.append("spec_connection_model_mismatch")
                                elif "spec_connection_legacy" in text:
                                    errors.append("spec_connection_legacy_mismatch")
                                elif "spec_connection_theorems_mismatch" in text:
                                    errors.append("spec_connection_theorem_mismatch")
                                elif "spec_connection_axiom" in text:
                                    errors.append("spec_connection_axiom_not_allowed")
                                else:
                                    errors.append("spec_connection_invalid")
                            else:
                                if current_spec != recorded_spec:
                                    errors.append("spec_connection_changed")
                    entries = [entry for entry in (body.get("tcb") or [])
                               if isinstance(entry, dict)
                               and entry.get("id") == SPEC_CONNECTION_TCB_ID]
                    if entries != [spec_connection_tcb(cfg, recorded_spec)]:
                        errors.append("spec_connection_tcb_mismatch")
            # Issue #63: re-read the bv_decide evidence from the checkout.  The
            # body is digest-bound but never a second source of truth: bundle
            # bytes, Lean bytes, theorem declarations and the generated-axiom
            # attestation are re-derived here.  Lean itself is not executed.
            recorded_bv = (body.get("evidence") or {}).get("bv_decide")
            if recorded_bv is not None:
                if not isinstance(recorded_bv, dict):
                    errors.append("bv_decide_invalid")
                else:
                    payload = {key: value for key, value in recorded_bv.items()
                               if key != "sha256"}
                    if recorded_bv.get("sha256") is not None and \
                            canonical_hash(payload) != recorded_bv["sha256"]:
                        errors.append("bv_decide_sha256_mismatch")
                    bundle = recorded_bv.get("bundle")
                    if not isinstance(bundle, dict) or not isinstance(
                            bundle.get("path"), str):
                        errors.append("bv_decide_invalid")
                    else:
                        candidate = (tool_root / bundle["path"]).resolve()
                        if not candidate.is_relative_to(tool_root) or not candidate.is_file():
                            errors.append("bv_decide_bundle_missing")
                        else:
                            if file_sha256(candidate) != bundle.get("sha256"):
                                errors.append("bv_decide_bundle_sha256_mismatch")
                            try:
                                current_bv = project_bv_decide(
                                    cfg, contract, tool_root,
                                    load_bv_decide_proof(candidate, cfg, tool_root))
                            except ConfigError as exc:
                                text = str(exc)
                                if "bv_decide_sha256_mismatch" in text:
                                    errors.append("bv_decide_sha256_mismatch")
                                elif "bv_decide_theorem_missing" in text:
                                    errors.append("bv_decide_theorem_missing")
                                elif "bv_decide_origin_mismatch" in text:
                                    errors.append("bv_decide_origin_mismatch")
                                elif "bv_decide_attestation" in text \
                                        or "bv_decide_axiom" in text:
                                    errors.append("bv_decide_axiom_attestation_mismatch")
                                else:
                                    errors.append("bv_decide_invalid")
                            else:
                                if current_bv != recorded_bv:
                                    errors.append("bv_decide_changed")
                    entries = [entry for entry in (body.get("tcb") or [])
                               if isinstance(entry, dict)
                               and entry.get("id") == BV_DECIDE_TCB_ID]
                    if entries != [bv_decide_tcb(cfg, recorded_bv)]:
                        errors.append("bv_decide_tcb_mismatch")
            # Issue #58: re-read the SVA-to-Lean evidence from the checkout.
            # The body is digest-bound but never a second source of truth:
            # bundle, Lean file, witness bytes, theorem declarations and the
            # emitter-derived signal map / subset are re-derived here.  Lean
            # itself is not executed (signoff-v1 contract).
            recorded_svl = (body.get("evidence") or {}).get("sva_lean")
            if recorded_svl is not None:
                if not isinstance(recorded_svl, dict):
                    errors.append("sva_lean_invalid")
                else:
                    payload = {key: value for key, value in recorded_svl.items()
                               if key != "sha256"}
                    if recorded_svl.get("sha256") is not None and \
                            canonical_hash(payload) != recorded_svl["sha256"]:
                        errors.append("sva_lean_sha256_mismatch")
                    bundle = recorded_svl.get("bundle")
                    if not isinstance(bundle, dict) or not isinstance(
                            bundle.get("path"), str):
                        errors.append("sva_lean_invalid")
                    else:
                        candidate = (tool_root / bundle["path"]).resolve()
                        if not candidate.is_relative_to(tool_root) or not candidate.is_file():
                            errors.append("sva_lean_bundle_missing")
                        else:
                            if file_sha256(candidate) != bundle.get("sha256"):
                                errors.append("sva_lean_bundle_sha256_mismatch")
                            try:
                                current_svl = project_sva_lean(
                                    cfg, contract, tool_root,
                                    load_sva_lean(candidate, cfg, tool_root))
                            except ConfigError as exc:
                                text = str(exc)
                                if "sva_lean_sha256_mismatch" in text:
                                    errors.append("sva_lean_sha256_mismatch")
                                elif "sva_lean_witness" in text:
                                    errors.append("sva_lean_witness_invalid")
                                elif "sva_lean_theorem_missing" in text:
                                    errors.append("sva_lean_theorem_missing")
                                elif "sva_lean_origin_mismatch" in text \
                                        or "sva_lean_signal_map" in text \
                                        or "sva_lean_subset" in text \
                                        or "sva_lean_operators" in text \
                                        or "sva_lean_theorems_mismatch" in text:
                                    errors.append("sva_lean_evidence_mismatch")
                                else:
                                    errors.append("sva_lean_invalid")
                            else:
                                if current_svl != recorded_svl:
                                    errors.append("sva_lean_changed")
                    entries = [entry for entry in (body.get("tcb") or [])
                               if isinstance(entry, dict)
                               and entry.get("id") == SVA_LEAN_TCB_ID]
                    if entries != [sva_lean_tcb(cfg, recorded_svl)]:
                        errors.append("sva_lean_tcb_mismatch")
            if list(contract.get("non_claims") or []) != body.get("non_claims"):
                errors.append("non_claims_mismatch")
            # Issue #187: recompute the TCB spec manifest (no Lean involved).
            # A pre-#187 manifest without ``tcb_spec`` skips this check and
            # remains verifiable; existing body.tcb semantics are unchanged.
            errors.extend(verify_tcb_spec(body))
            # Issue #51: re-project the toolchain pins from the checkout.  A
            # changed lean-toolchain / lake-manifest.json / version declaration
            # invalidates an older manifest even when its digest is intact.
            # ``strict=False`` turns a broken pin into a reported FAIL rather
            # than an exception; the #47 checks above are untouched.
            tools = body.get("tools") or {}
            recorded_pins = {
                "lean": {"toolchain": (tools.get("lean") or {}).get("toolchain")},
                "mathlib": {"revision": (tools.get("mathlib") or {}).get("revision")},
                "rtllink": {"version": (tools.get("rtllink") or {}).get("version")},
            }
            current_pins = project_tool_pins(tool_root, strict=False)
            if recorded_pins["lean"]["toolchain"] != current_pins["lean"]["toolchain"]:
                errors.append("toolchain_drift")
            if recorded_pins["mathlib"]["revision"] != current_pins["mathlib"]["revision"]:
                errors.append("mathlib_revision_drift")
            if recorded_pins["rtllink"]["version"] != current_pins["rtllink"]["version"]:
                errors.append("version_drift")
            # ``pins_sha256`` is new in #51; pre-#51 manifests have no such
            # field and remain verifiable through the three checks above.
            pinned_sha = tools.get("pins_sha256")
            if pinned_sha is not None and pinned_sha != canonical_hash(recorded_pins):
                errors.append("tool_pins_sha256_mismatch")
        except ConfigError as exc:
            errors.append("config_error:" + _one_line(exc))

    attached = body.get("equivalence")
    if attached is not None:
        # Additive evidence: bound by the manifest digest, and self-bound by
        # the equivalence result digest.  It is not a signoff-v1 gate input.
        try:
            from . import equivalence as equivalence_mod
            equivalence_mod.verify_result(attached, cfg=cfg)
        except ConfigError as exc:
            if "equivalence_image_mismatch" in str(exc):
                errors.append("equivalence_image_mismatch")
            elif "digest mismatch" in str(exc):
                errors.append("equivalence_digest_mismatch")
            else:
                errors.append("equivalence_invalid")

    assessment = evaluate_gate(body)
    if canonical(assessment) != canonical(stored):
        errors.append("assessment_mismatch")
    if errors:
        for error in errors:
            assessment = _config_error_assessment(error, original=assessment)
    if triage_drift:
        # A stale waiver is an expired review, not a broken manifest: turn a
        # PASS into UNRESOLVED without touching the digest-checked body.
        assessment = with_triage_drift(assessment, triage_drift)
    return assessment


# ---------------------------------------------------------------------------
# Parameter matrix (issue #57): N manifests under one aggregate gate
# ---------------------------------------------------------------------------

def matrix_config(cfg: Any, entry: Any) -> Any:
    """Derive the per-configuration cfg used for check + signoff.

    Only the fields a matrix entry may override change; the contract, triage
    roots, toolchain and repo root stay those of the base design.  This is the
    single place where a swept ``params`` value reaches the manifest, so the
    generated manifest's design fingerprint describes that configuration.

    Issue #156 Task 3: ``model`` / ``gen_out`` are additive optional overrides
    so a parameter sweep can emit and crosscheck a distinct generated Lean
    model per configuration (the module namespace usually follows the netlist
    module).  Absent keys leave the historical derivation byte-identical.
    """
    params = {**cfg.params, **entry.params}
    image_raw = entry.image or cfg.netlist_image_raw
    image = ((cfg.example_dir / image_raw).resolve()
             if entry.image else cfg.netlist_image)
    overrides: dict[str, Any] = dict(
        params=params, netlist_image=image, netlist_image_raw=image_raw,
        netlist_sha256=entry.sha256 or cfg.netlist_sha256,
        netlist_module=entry.module or cfg.netlist_module)
    model = getattr(entry, "model", None)
    if model:
        overrides["model"] = (cfg.example_dir / model).resolve()
    gen_out = getattr(entry, "gen_out", None)
    if gen_out:
        overrides["gen_out"] = (cfg.example_dir / gen_out).resolve()
        overrides["gen_out_raw"] = gen_out
    return replace(cfg, **overrides)


def matrix_assessment(entries: list[dict[str, Any]], *,
                      expected_ids: set[str] | None = None) -> dict[str, Any]:
    """Fold per-configuration assessments into the matrix verdict.

    One FAIL *or* UNRESOLVED configuration makes the whole matrix FAIL (issue
    #57); a config-level problem stays an exit-2 reason.  The UNRESOLVED
    vocabulary is not lost: it is recorded as ``config_unresolved:<id>`` and
    never promoted to PASS.
    """
    errors: list[str] = []
    failed: list[str] = []
    unresolved: list[str] = []
    if not entries:
        errors.append("config:matrix_empty")
    seen: set[str] = set()
    for entry in entries:
        cid = entry.get("id") if isinstance(entry, dict) else None
        seen.add(cid)
        assessment = entry.get("assessment") if isinstance(entry, dict) else None
        assessment = assessment if isinstance(assessment, dict) else {}
        reasons = assessment.get("reasons") or []
        if isinstance(reasons, list) and any(
                isinstance(reason, str) and reason.startswith("config:")
                for reason in reasons):
            errors.append(f"config:matrix_config_error:{cid}")
        result = assessment.get("result")
        if result == "FAIL":
            failed.append(f"config_failed:{cid}")
        elif result == "UNRESOLVED":
            unresolved.append(f"config_unresolved:{cid}")
        elif result != "PASS":
            failed.append(f"config_invalid:{cid}")
    if expected_ids is not None:
        for cid in sorted(expected_ids - seen):
            errors.append(f"config:matrix_manifest_missing:{cid}")
        for cid in sorted(seen - expected_ids):
            errors.append(f"config:matrix_manifest_unexpected:{cid}")
    reasons = (sorted(set(errors)) + sorted(set(failed))
               + sorted(set(unresolved)))
    result = "FAIL" if (errors or failed or unresolved) else "PASS"
    return {"policy": MATRIX_POLICY, "result": result, "reasons": reasons}


def build_matrix_document(matrix: Any, cfg: Any,
                          entries: list[dict[str, Any]]) -> dict[str, Any]:
    """Project one deterministic matrix document from verified entries.

    ``generated_at`` and ``assessment`` stay outside the digest exactly as in
    a single manifest.  ``matrix.sha256`` binds the sweep declaration, and each
    entry binds its manifest digest and assessment.  The design path is
    repo-root-relative so the digest does not depend on the caller's cwd.
    """
    from datetime import datetime  # local import: the digest never sees it
    body = {
        "design": {
            "name": cfg.name,
            "top": cfg.top,
            "design_toml": _repo_relative(cfg.path, cfg.root) or cfg.path.name,
            "matrix_sha256": matrix.sha256,
        },
        "configs": [{
            "id": entry["id"],
            "params": dict(entry["params"]),
            "manifest": entry["manifest"],
            "digest": entry["digest"],
            "assessment": dict(entry["assessment"]),
        } for entry in entries],
    }
    body["sha256"] = canonical_hash(body)
    return {
        "schema_version": SCHEMA_VERSION,
        "kind": MATRIX_KIND,
        "digest": canonical_hash(body),
        "generated_at": datetime.now().astimezone().isoformat(timespec="seconds"),
        "assessment": matrix_assessment(
            entries, expected_ids={entry.id for entry in matrix.configs}),
        "body": body,
    }


def verify_matrix(matrix: Any, out_dir: str | Path, cfg: Any, *,
                  document: dict[str, Any] | None = None) -> dict[str, Any]:
    """Re-verify every manifest in a matrix without running Lean or check.

    Each manifest is verified with its own derived cfg (issue #57), so the
    #47 / #51 / #53 checks and the per-manifest exit vocabulary are exactly the
    ones ``verify()`` applies to a standalone signoff.  The aggregate digest,
    declaration hash and folded verdict are then recomputed from what is on
    disk, never trusted from the document.
    """
    directory = Path(out_dir).resolve()
    path = directory / "matrix.json"
    if document is None:
        try:
            document = json.loads(path.read_text(encoding="utf-8"))
        except OSError as exc:
            return _config_error_assessment(f"matrix_unreadable:{path}: {exc}",
                                            policy=MATRIX_POLICY)
        except (UnicodeDecodeError, json.JSONDecodeError) as exc:
            return _config_error_assessment(f"invalid_matrix_json:{path}: {exc}",
                                            policy=MATRIX_POLICY)
    stored = document.get("assessment") if isinstance(document, dict) else None
    stored = stored if isinstance(stored, dict) else {
        "policy": MATRIX_POLICY, "result": "FAIL", "reasons": []}
    if not isinstance(document, dict) or document.get("kind") != MATRIX_KIND \
            or document.get("schema_version") != SCHEMA_VERSION \
            or not isinstance(document.get("body"), dict) \
            or not isinstance(document.get("digest"), str) \
            or not isinstance(document.get("generated_at"), str):
        return _config_error_assessment("invalid_matrix: missing top-level keys",
                                        original=stored, policy=MATRIX_POLICY)
    body = document["body"]
    errors: list[str] = []
    if canonical_hash(body) != document["digest"]:
        errors.append("matrix_digest_mismatch")
    if body.get("sha256") is not None and \
            canonical_hash({key: value for key, value in body.items()
                            if key != "sha256"}) != body["sha256"]:
        errors.append("matrix_body_sha256_mismatch")
    declared = (body.get("design") or {}).get("matrix_sha256")
    if declared != matrix.sha256:
        errors.append("matrix_declaration_mismatch")
    expected_path = _repo_relative(cfg.path, cfg.root) or cfg.path.name
    if (body.get("design") or {}).get("design_toml") != expected_path:
        errors.append("matrix_design_path_mismatch")

    by_id = {entry.id: entry for entry in matrix.configs}
    recorded = body.get("configs")
    if not isinstance(recorded, list):
        recorded = []
        errors.append("matrix_configs_invalid")
    fresh: list[dict[str, Any]] = []
    seen_ids: set[str] = set()
    for item in recorded:
        if not isinstance(item, dict) or item.get("id") not in by_id:
            errors.append("matrix_config_unknown")
            continue
        cid = item["id"]
        if cid in seen_ids:
            errors.append(f"matrix_duplicate_id:{cid}")
            continue
        seen_ids.add(cid)
        entry = by_id[cid]
        # PR #60 review: the aggregate body is digest-bound but not a second
        # source of truth.  Re-bind every declared field against [matrix], not
        # just the manifest digest, or a tampered body with a recomputed digest
        # would keep an old manifest PASS.
        # The document records the *effective* params (base + sweep override),
        # so rebind against that projection rather than the sparse override.
        expected_params = {**cfg.params, **entry.params}
        if item.get("params") != expected_params:
            errors.append(f"matrix_config_params_mismatch:{cid}")
        expected_rel = f"{cid}/signoff.json"
        if item.get("manifest") != expected_rel:
            errors.append(f"matrix_manifest_path_mismatch:{cid}")
        rel_path = Path(expected_rel)
        manifest_path = (directory / rel_path).resolve()
        if not manifest_path.is_relative_to(directory):
            errors.append(f"matrix_manifest_path_invalid:{cid}")
            continue
        try:
            raw = manifest_path.read_bytes()
            actual = json.loads(raw.decode("utf-8"))
        except (OSError, UnicodeDecodeError, json.JSONDecodeError):
            actual = None
        actual_body = actual.get("body") if isinstance(actual, dict) else None
        actual_design = (actual_body or {}).get("design") or {}
        configurations = actual_design.get("configurations")
        actual_id = (configurations[0].get("id")
                     if isinstance(configurations, list) and configurations
                     and isinstance(configurations[0], dict) else None)
        # The manifest's configuration id is derived from the effective params
        # (_config_id), not from the matrix label.  Arbitrary labels such as
        # alpha/beta are legal; compare against the derived configuration.
        if actual_id != _config_id(matrix_config(cfg, entry)):
            errors.append(f"matrix_config_id_mismatch:{cid}")
        assessment = verify(manifest_path, cfg=matrix_config(cfg, entry))
        fresh.append({"id": cid, "params": expected_params,
                      "assessment": assessment})
        if not isinstance(actual, dict) or actual.get("digest") != item.get("digest"):
            errors.append(f"matrix_manifest_digest_mismatch:{cid}")
        if canonical(assessment) != canonical(item.get("assessment")):
            errors.append(f"matrix_assessment_mismatch:{cid}")
    assessment = matrix_assessment(fresh, expected_ids=set(by_id))
    if canonical(assessment) != canonical(stored):
        errors.append("matrix_assessment_mismatch")
    for error in errors:
        assessment = _config_error_assessment(error, original=assessment,
                                              policy=MATRIX_POLICY)
    return assessment
