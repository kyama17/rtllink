"""Structured, deterministic failure diagnostics for ``rtllink check`` reports.

Issue #165 item 4: external agents need one machine-readable place to read
what failed, where in the RTL/detail the evidence lives, which artifact
(counterexample VCD, mutant file, vacuity reason) belongs to the failure, and
what to inspect next.  This module is a pure projection over the existing
``StepResult`` list.  It never runs a tool, reads a file, or changes a status,
exit code, summary count, warning, or sign-off input.

Backward compatibility:

* PASS / SKIP-only reports produce no diagnostics at all, so ``build_report``
  omits the root ``diagnostics`` key and every existing report stays
  byte-identical.
* Each entry is self-contained (``schema_version``, ``kind``, ``severity``,
  ``status``, ``step``, ``message``) plus only the optional fields that the
  step detail actually carries.  No timestamps or random data are included.
* The projection is display-only: ``signoff.canonical_report`` and the
  ``signoff-v1`` gate do not include it.
"""

from __future__ import annotations

from pathlib import Path
from typing import Any

DIAGNOSTICS_SCHEMA_VERSION = 1

# Diagnostic kinds.  ``step_fail`` is the conservative fallback for a FAIL
# step whose detail has no more specific shape.
KINDS = (
    "crosscheck_fail",
    "bv_decide_fail",
    "vacuity_fail",
    "mutant_survived",
    "mutant_unknown",
    "xcheck_fail",
    "contract_error",
    "axiom_error",
    "config_error",
    "runtime_error",
    "unresolved",
    "step_fail",
)

_HINTS = {
    "crosscheck_fail": (
        "Inspect failures[] and the reported RTL sources[].src locations. A "
        "FAIL here is a deterministic failure (not a timeout), but read "
        "failures[] to distinguish a model/netlist mismatch from a "
        "tooling/target error before editing RTL or the crosscheck model."
    ),
    "bv_decide_fail": (
        "Inspect the counterexample signals/assignment (and counterexample "
        "VCD when present), then fix the RTL or strengthen Spec.lean / "
        "invariants or assumptions; a bv_decide FAIL is a real counterexample."
    ),
    "vacuity_fail": (
        "The vacuity witness failed: make the proof antecedent reachable or "
        "add/repair an explicit reachability witness; do not weaken the proof "
        "obligation to make it pass."
    ),
    "mutant_survived": (
        "The mutant survived (it typechecked): add or strengthen a property, "
        "invariant or Spec.lean obligation so this mutated behaviour must "
        "fail typechecking. Never weaken, delete, or edit the mutant to kill it."
    ),
    "mutant_unknown": (
        "The mutant result is unresolved (timeout/unknown), not a kill: "
        "re-run with a larger --lean-timeout or inspect the Lean environment."
    ),
    "xcheck_fail": (
        "Inspect the stateful-X failure list and counterexample/VCD; fix the "
        "RTL, or triage a conservative witness with a reviewed triage record."
    ),
    "contract_error": (
        "Fix the contract.json lint error(s) so audit and sign-off can "
        "evaluate the design; the contract is not a proof obligation hint."
    ),
    "axiom_error": (
        "Remove disallowed axioms or native_decide usage, or switch to an "
        "allowed proof route; an axiom violation is never a valid proof."
    ),
    "config_error": (
        "Fix the configuration or input named by the error; config errors "
        "exit 2 and no proof result is implied."
    ),
    "runtime_error": (
        "Resolve the runtime error (exit 1) and re-run; no proof result is "
        "implied by an ERROR step."
    ),
    "unresolved": (
        "The step was not decided (TIMEOUT/UNKNOWN): it is not a PASS and no "
        "counterexample/VCD is fabricated. Re-run or adjust the tool "
        "timeout/environment."
    ),
    "step_fail": (
        "Inspect the step detail and fix the design or tooling; this step "
        "did not PASS."
    ),
}


def _sources(detail: dict[str, Any]) -> list[dict[str, str]]:
    """Normalise RTL ``sources`` entries, stable-sorted and de-duplicated."""
    raw = detail.get("sources")
    if not isinstance(raw, list):
        record = detail.get("counterexample_vcd")
        raw = record.get("sources") if isinstance(record, dict) else None
    out: list[dict[str, str]] = []
    seen: set[tuple[str, str]] = set()
    if isinstance(raw, list):
        for item in raw:
            if not isinstance(item, dict):
                continue
            name, src = item.get("name"), item.get("src")
            if not isinstance(name, str) or not isinstance(src, str):
                continue
            if not name or not src:
                continue
            key = (name, src)
            if key in seen:
                continue
            seen.add(key)
            out.append({"name": name, "src": src})
    return sorted(out, key=lambda item: (item["name"], item["src"]))


def _signals(detail: dict[str, Any]) -> list[str]:
    """Signal names carried by a SAT model, extraction record or witness."""
    names: set[str] = set()
    model = detail.get("sat_model")
    if isinstance(model, dict):
        names.update(str(key) for key in model)
    extraction = detail.get("counterexample_extraction")
    if isinstance(extraction, dict):
        variables = extraction.get("variables")
        if isinstance(variables, list):
            names.update(str(item) for item in variables
                         if isinstance(item, str) and item)
    witness = detail.get("counterexample")
    if isinstance(witness, dict):
        names.update(str(key) for key in witness)
    return sorted(names)


def _counterexample(detail: dict[str, Any], step_name: str) -> dict[str, str] | None:
    record = detail.get("counterexample_vcd")
    if not isinstance(record, dict):
        return None
    path, sha = record.get("path"), record.get("sha256")
    if not path or not sha:
        return None
    return {
        "path": str(path),
        "sha256": str(sha),
        "kind": str(record.get("kind") or ""),
        "step": str(record.get("step") or step_name),
    }


def _failures(detail: dict[str, Any]) -> list[str]:
    raw = detail.get("failures")
    if not isinstance(raw, list):
        return []
    return [str(item) for item in raw]


def _is_bv_decide(detail: dict[str, Any], failures: list[str]) -> bool:
    record = detail.get("counterexample_vcd")
    if isinstance(record, dict) and record.get("kind") == "bv_decide-counterexample":
        return True
    if isinstance(detail.get("counterexample_extraction"), dict):
        return True
    return any(item.startswith("bv_decide FAIL") for item in failures)


def _mutant_info(item: dict[str, Any], audit_detail: dict[str, Any]) -> dict[str, Any]:
    raw_file = item.get("file", item.get("name", ""))
    file_name = str(raw_file or "")
    info: dict[str, Any] = {
        "file": file_name,
        "name": Path(file_name).stem if file_name else "",
        "status": str(item.get("status") or ""),
        "killed": item.get("killed"),
    }
    author = item.get("author")
    if isinstance(author, str) and author:
        info["author"] = author
    reason = item.get("reason")
    if isinstance(reason, str) and reason:
        info["reason"] = reason
    snippet = item.get("snippet")
    if isinstance(snippet, str) and snippet:
        info["snippet"] = snippet
    # Optional operator/cell metadata from an audit --auto-mutants manifest.
    auto = audit_detail.get("auto_mutants")
    entries = auto.get("entries") if isinstance(auto, dict) else None
    if isinstance(entries, list):
        for entry in entries:
            if not isinstance(entry, dict):
                continue
            if str(entry.get("file") or "") == file_name:
                for key in ("operator", "cell"):
                    value = entry.get(key)
                    if isinstance(value, str) and value:
                        info[key] = value
                break
    return info


def _entry(kind: str, *, severity: str, status: str, step: str,
           message: str, **optional: Any) -> dict[str, Any]:
    entry: dict[str, Any] = {
        "schema_version": DIAGNOSTICS_SCHEMA_VERSION,
        "kind": kind,
        "severity": severity,
        "status": status,
        "step": step,
        "message": message,
    }
    for key, value in optional.items():
        if value is None:
            continue
        if isinstance(value, str) and not value.strip():
            continue
        if isinstance(value, (list, dict)) and not value:
            continue
        entry[key] = value
    entry["hints"] = [_HINTS.get(kind, _HINTS["step_fail"])]
    return entry


def _step_summary(step: Any, failures: list[str], default: str) -> str:
    message = str(getattr(step, "message", "") or "").strip()
    detail = getattr(step, "detail", {})
    if message:
        return message
    if isinstance(detail, dict):
        detail_message = detail.get("message")
        if isinstance(detail_message, str) and detail_message.strip():
            return detail_message.strip()
    if failures:
        return "; ".join(failures[:3])
    return default


def _diagnose_step(step: Any) -> list[dict[str, Any]]:
    name = str(getattr(step, "name", "") or "")
    status = str(getattr(step, "status", "") or "")
    detail = getattr(step, "detail", {})
    if not isinstance(detail, dict):
        detail = {}
    message = str(getattr(step, "message", "") or "")
    error_kind = getattr(step, "error_kind", None)

    if status == "ERROR":
        kind = "config_error" if error_kind == "config" else "runtime_error"
        summary = message or str(detail.get("message") or "") or f"{name} error"
        return [_entry(kind, severity="error", status=status, step=name,
                       message=summary)]

    if status in ("TIMEOUT", "UNKNOWN"):
        reason = detail.get("reason")
        summary = message or (str(reason) if reason else "") \
            or detail.get("message") or f"{name} {status}"
        return [_entry("unresolved", severity="warning", status=status, step=name,
                       message=str(summary), reason=reason)]

    if status != "FAIL":
        return []

    failures = _failures(detail)
    sources = _sources(detail)
    signals = _signals(detail)
    counterexample = _counterexample(detail, name)
    out: list[dict[str, Any]] = []

    if name in ("crosscheck", "spec"):
        if _is_bv_decide(detail, failures):
            kind = "bv_decide_fail"
        elif name == "crosscheck":
            kind = "crosscheck_fail"
        else:
            kind = "step_fail"
        out.append(_entry(
            kind, severity="error", status=status, step=name,
            message=_step_summary(step, failures, f"{name} FAIL"),
            failures=failures, reason=detail.get("reason"),
            sources=sources, signals=signals,
            counterexample=counterexample,
        ))
        return out

    if name == "xcheck":
        out.append(_entry(
            "xcheck_fail", severity="error", status=status, step=name,
            message=_step_summary(step, failures, "xcheck FAIL"),
            failures=failures, reason=detail.get("reason"),
            sources=sources, signals=signals,
            counterexample=counterexample,
        ))
        return out

    if name == "audit":
        contract_errors = detail.get("contract_errors")
        if isinstance(contract_errors, list):
            for item in contract_errors:
                text = str(item)
                out.append(_entry(
                    "contract_error", severity="error", status=status,
                    step=name, message=text, failures=[text],
                ))

        vacuity_status = detail.get("vacuity_status")
        if vacuity_status == "FAIL":
            reason = detail.get("vacuity_reason")
            vacuity: dict[str, Any] = {
                "status": str(vacuity_status),
                "ok": detail.get("vacuity_ok"),
            }
            if reason:
                vacuity["reason"] = str(reason)
            summary = message or (
                f"vacuity FAIL: {reason}" if reason else "vacuity FAIL")
            out.append(_entry(
                "vacuity_fail", severity="error", status=status, step=name,
                message=summary, failures=[str(reason)] if reason else None,
                reason=reason, sources=sources, signals=signals,
                counterexample=counterexample, vacuity=vacuity,
            ))
        elif vacuity_status in ("TIMEOUT", "UNKNOWN"):
            # The audit step itself FAILed for another reason (contract,
            # mutant, ...), while vacuity is undecided.  Never report this as
            # a vacuity proof failure or attach the vacuum-failure hint.
            reason = detail.get("vacuity_reason")
            vacuity = {
                "status": str(vacuity_status),
                "ok": detail.get("vacuity_ok"),
            }
            if reason:
                vacuity["reason"] = str(reason)
            summary = (f"vacuity {vacuity_status}: {reason}" if reason
                       else f"vacuity {vacuity_status}")
            out.append(_entry(
                "unresolved", severity="warning", status=str(vacuity_status),
                step=name, message=summary, reason=reason,
                vacuity=vacuity,
            ))

        mutants = detail.get("mutants")
        if isinstance(mutants, list):
            for item in mutants:
                if not isinstance(item, dict):
                    continue
                if item.get("killed") is False:
                    info = _mutant_info(item, detail)
                    label = info["name"] or info["file"] or "mutant"
                    out.append(_entry(
                        "mutant_survived", severity="error", status=status,
                        step=name,
                        message=f"mutant survived: {label} (status={info['status']})",
                        target=info["file"] or None, mutant=info,
                    ))
                elif item.get("killed") is None:
                    info = _mutant_info(item, detail)
                    label = info["name"] or info["file"] or "mutant"
                    mstatus = "TIMEOUT" if info["status"] == "timeout" else "UNKNOWN"
                    out.append(_entry(
                        "mutant_unknown", severity="warning", status=mstatus,
                        step=name,
                        message=f"mutant unresolved: {label} (status={info['status']})",
                        target=info["file"] or None, mutant=info,
                    ))

        axioms = detail.get("axioms")
        if isinstance(axioms, dict) and axioms.get("ok") is False:
            problems: list[str] = []
            custom = axioms.get("custom_axioms")
            if isinstance(custom, list):
                problems.extend(str(item) for item in custom)
            if axioms.get("native_decide"):
                problems.append("native_decide")
            if axioms.get("bv_decide") and axioms.get("bv_decide_allowed") is False:
                problems.append("bv_decide_not_allowed")
            out.append(_entry(
                "axiom_error", severity="error", status=status, step=name,
                message="axiom scan failed" + (
                    ": " + ", ".join(problems) if problems else ""),
                failures=problems,
            ))

        if not out:
            nested = detail.get("crosscheck")
            nested_failed = (
                isinstance(nested, dict)
                and nested.get("pass") is False
                and nested.get("status") != "SKIP"
                and nested.get("excluded_from_pass") is not True
            )
            # In real check runs a crosscheck FAIL propagates to the audit
            # status.  The crosscheck step already owns that diagnostic, so
            # do not add a noisy audit step_fail duplicate when no audit-owned
            # failure is present.
            only_crosscheck = (
                nested_failed
                and not detail.get("contract_errors")
                and detail.get("vacuity_status")
                not in ("FAIL", "TIMEOUT", "UNKNOWN")
                and detail.get("mutants_ok") is not False
                and not detail.get("mutants_survived")
                and not detail.get("mutants_unknown")
                and isinstance(detail.get("axioms"), dict)
                and detail["axioms"].get("ok") is not False
            )
            if not only_crosscheck:
                # e.g. zero mutants on disk, mutants capped/incomplete, or a
                # FAIL shape not yet specialised.  Keep a generic entry.
                out.append(_entry(
                    "step_fail", severity="error", status=status, step=name,
                    message=_step_summary(step, failures, "audit FAIL"),
                    failures=failures, reason=detail.get("reason"),
                    sources=sources, counterexample=counterexample,
                ))
        return out

    out.append(_entry(
        "step_fail", severity="error", status=status, step=name,
        message=_step_summary(step, failures, f"{name} FAIL"),
        failures=failures, reason=detail.get("reason"),
        sources=sources, signals=signals, counterexample=counterexample,
    ))
    return out


def build_diagnostics(steps: list[Any]) -> list[dict[str, Any]]:
    """Project a step list into deterministic structured diagnostics.

    Steps are visited in report order; within one step the emitter uses a
    fixed order (contract errors, vacuity, mutants, axioms, fallback).  A
    passing / skipped step never produces a diagnostic, so a successful check
    report has no diagnostics at all.
    """
    out: list[dict[str, Any]] = []
    for step in steps:
        out.extend(_diagnose_step(step))
    return out
