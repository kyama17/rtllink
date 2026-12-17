"""``report.json`` / ``report.md`` generation for ``rtllink check``."""

from __future__ import annotations

import datetime as dt
import json
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from . import diagnostics as diagnostics_mod

PASS = "PASS"
FAIL = "FAIL"
SKIP = "SKIP"
ERROR = "ERROR"
TIMEOUT = "TIMEOUT"  # a Lean call exceeded its time limit
UNKNOWN = "UNKNOWN"  # the call was made but the result is undecidable

_STATUS_MARK = {
    PASS: "✅", FAIL: "❌", SKIP: "⏭️", ERROR: "⚠️",
    TIMEOUT: "⏳", UNKNOWN: "❓",
}
UNRESOLVED = (TIMEOUT, UNKNOWN)


@dataclass
class StepResult:
    """One pipeline step of ``rtllink check``."""

    name: str
    status: str
    detail: dict[str, Any] = field(default_factory=dict)
    message: str = ""
    elapsed_s: float = 0.0
    error_kind: str | None = None  # "config" (exit 2) or "runtime" (exit 1)
    exception: BaseException | None = field(  # debug traceback only, never in JSON
        default=None, repr=False, compare=False
    )

    def as_dict(self) -> dict[str, Any]:
        return {
            "name": self.name,
            "status": self.status,
            "message": self.message,
            "error_kind": self.error_kind,
            "elapsed_s": round(self.elapsed_s, 3),
            "detail": self.detail,
        }


def exit_code(steps: list[StepResult]) -> int:
    """CI contract: 0 = all resolved, 1 = FAIL/ERROR, 2 = bad config,
    3 = unresolved (TIMEOUT/UNKNOWN, with no FAIL/ERROR).

    A config error takes precedence over everything: its result cannot be
    trusted, so a step that failed on bad input must never sign off as PASS.
    Otherwise FAIL/ERROR take precedence over an unrelated timeout, and an
    unresolved step is never a PASS.
    """
    if any(step.error_kind == "config" for step in steps):
        return 2
    if any(step.status in (FAIL, ERROR) for step in steps):
        return 1
    if any(step.status in UNRESOLVED for step in steps):
        return 3
    return 0


def counterexample_record(steps: list[StepResult]) -> dict[str, Any] | None:
    """Project the last recorded counterexample VCD into the report root.

    Issue #71: the path / SHA are a diagnostic artifact, not a step, so they
    stay out of ``summary``.  A run with no VCD has no key at all, which keeps
    every existing report byte-identical.
    """
    found: dict[str, Any] | None = None
    for step in steps:
        detail = step.detail if isinstance(step.detail, dict) else {}
        record = detail.get("counterexample_vcd")
        if not isinstance(record, dict) or not record.get("path") \
                or not record.get("sha256"):
            continue
        found = {
            "path": str(record["path"]),
            "sha256": str(record["sha256"]),
            "step": step.name,
            "kind": str(record.get("kind") or ""),
            "sources": list(record.get("sources") or []),
        }
    return found


def build_report(cfg: Any, steps: list[StepResult]) -> dict[str, Any]:
    counts = {status: sum(1 for s in steps if s.status == status)
              for status in (PASS, FAIL, SKIP, ERROR, *UNRESOLVED)}
    report: dict[str, Any] = {
        "schema_version": 2,
        "tool": "rtllink",
        "design": cfg.name,
        "top": cfg.top,
        "timestamp": dt.datetime.now().astimezone().isoformat(timespec="seconds"),
        "exit_code": exit_code(steps),
        "summary": counts,
        "steps": [step.as_dict() for step in steps],
        # Diagnostics, not steps: never counted in ``summary`` and never a
        # sign-off condition.  Mirrors cfg.warnings for check --json so stdout
        # and report.json stay identical (issue #11 / #10).
        "warnings": list(getattr(cfg, "warnings", ())),
    }
    counterexample = counterexample_record(steps)
    if counterexample is not None:
        report["counterexample"] = counterexample
    # Issue #165: additive, failure-only structured diagnostics.  A report
    # with no failing/error/unresolved step has no ``diagnostics`` key at all,
    # so every existing PASS report stays byte-identical.
    diagnostics = diagnostics_mod.build_diagnostics(steps)
    if diagnostics:
        report["diagnostics"] = diagnostics
    return report


def _cell(value: Any) -> str:
    """Escape one Markdown table cell; never emit embedded newlines."""
    return " ".join(str(value).split()).replace("|", "\\|")


def _step_map(report: dict[str, Any]) -> dict[str, dict[str, Any]]:
    steps: dict[str, dict[str, Any]] = {}
    for step in report.get("steps", []):
        if isinstance(step, dict) and step.get("name"):
            steps[str(step["name"])] = step
    return steps


def _detail(step: dict[str, Any] | None) -> dict[str, Any]:
    if not isinstance(step, dict):
        return {}
    detail = step.get("detail")
    return detail if isinstance(detail, dict) else {}


def _message(step: dict[str, Any] | None) -> str:
    if not isinstance(step, dict):
        return ""
    return str(step.get("message") or "")


def _status_text(status: str | None, *, missing: bool = False) -> str:
    """Exact step status with explicit unverified/unresolved wording."""
    if missing or status is None:
        return "— NOT PRESENT (unverified)"
    mark = _STATUS_MARK.get(status, "")
    if status == PASS:
        return f"{mark} PASS"
    if status == SKIP:
        return f"{mark} SKIP — NOT verified"
    if status == FAIL:
        return f"{mark} FAIL"
    if status == ERROR:
        return f"{mark} ERROR — NOT verified"
    if status == TIMEOUT:
        return f"{mark} TIMEOUT — unresolved (not PASS)"
    if status == UNKNOWN:
        return f"{mark} UNKNOWN — unresolved (not PASS)"
    return f"{mark} {status} — NOT verified"


def _aggregate_status(states: list[str | None]) -> str:
    """Combine several step states without ever promoting a SKIP to PASS."""
    present = [status for status in states if status is not None]
    if not present:
        return "— NOT PRESENT (unverified)"
    for status in (FAIL, ERROR, TIMEOUT, UNKNOWN):
        if status in present:
            return _status_text(status)
    if all(status == PASS for status in states):
        return f"{_STATUS_MARK.get(PASS, '')} PASS"
    return "⚠️ PARTIAL — NOT fully verified"


def _maybe_bits(detail: dict[str, Any], keys: tuple[str, ...]) -> str:
    bits = [f"{key}={detail[key]}" for key in keys if key in detail]
    return ", ".join(bits)


def _contract_data(cfg: Any) -> dict[str, Any] | None:
    """Read ``contract.json`` for display only; never fail report rendering."""
    if cfg is None:
        return None
    path = getattr(cfg, "contract", None)
    if path is None:
        return None
    try:
        data = json.loads(Path(path).read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError, TypeError, ValueError):
        return None
    return data if isinstance(data, dict) else None


def _design_scope_text(cfg: Any) -> str:
    if cfg is None:
        return ""
    bits: list[str] = []
    emitter = getattr(cfg, "emitter", None)
    if emitter:
        bits.append(f"emitter=`{emitter}`")
    backend = getattr(cfg, "backend", None)
    if backend:
        bits.append(f"backend=`{backend}`")
    params = getattr(cfg, "params", None)
    if isinstance(params, dict) and params:
        rendered = ", ".join(f"{key}={params[key]}" for key in sorted(params))
        bits.append(f"params=`{rendered}`")
    allowed = getattr(cfg, "allowed_axioms", None)
    if isinstance(allowed, (list, tuple)):
        bits.append("allowed_axioms=`" + ", ".join(str(item) for item in allowed) + "`")
    return "; ".join(bits)


def _assurance_summary(report: dict[str, Any], cfg: Any = None) -> list[str]:
    """Human-readable projection of what the check steps did (and did not) check.

    Display-only: every status comes verbatim from the existing steps.  A
    SKIP / missing / unresolved step is never promoted to verified, and
    SVA / frame / liveness / external evidence are reported as out of scope
    for ``rtllink check`` rather than invented.
    """
    steps = _step_map(report)
    rows: list[tuple[str, str, str]] = []

    # 1. Netlist pin and model generation.
    inv, gen = steps.get("inventory"), steps.get("gen")
    inv_detail, gen_detail = _detail(inv), _detail(gen)
    inv_bits: list[str] = []
    if inv is None:
        inv_bits.append("not present in report (unverified)")
    else:
        facts = _maybe_bits(inv_detail, ("cells", "sha256"))
        if facts:
            inv_bits.append(f"inventory {facts}")
        if inv.get("status") == PASS:
            inv_bits.append("pinned netlist image checked")
        else:
            inv_bits.append(_status_text(inv.get("status")))
            if _message(inv):
                inv_bits.append(_message(inv))
    gen_bits: list[str] = []
    if gen is None:
        gen_bits.append("not present in report (unverified)")
    else:
        facts = _maybe_bits(gen_detail, ("checks", "sha256", "ran"))
        if facts:
            gen_bits.append(f"gen {facts}")
        if gen.get("status") == PASS:
            gen_bits.append("model generation checked")
        else:
            gen_bits.append(_status_text(gen.get("status")))
            if _message(gen):
                gen_bits.append(_message(gen))
    rows.append((
        "Netlist pin & model generation",
        _aggregate_status([
            inv.get("status") if inv is not None else None,
            gen.get("status") if gen is not None else None,
        ]),
        "; ".join(inv_bits + gen_bits),
    ))

    # 2. Independent Python crosscheck.
    cc = steps.get("crosscheck")
    if cc is None:
        cc_result = _status_text(None, missing=True)
        cc_text = "not present in report (unverified)"
    else:
        cc_detail = _detail(cc)
        cc_facts = _maybe_bits(cc_detail, ("checks", "ran", "pass"))
        cc_result = _status_text(cc.get("status"))
        if cc.get("status") == PASS:
            cc_text = "independent Python crosscheck passed"
            if cc_facts:
                cc_text += f" ({cc_facts})"
            if cc_detail.get("mode") == "hybrid":
                cc_text += ("; hybrid selection covers only the selected "
                            "vectors — exhaustiveness is not claimed by this "
                            "Python crosscheck")
        elif cc.get("status") == SKIP:
            cc_text = "NOT verified: " + (_message(cc) or "crosscheck skipped")
        else:
            cc_text = _message(cc) or cc_detail.get("message") or cc_result
            if cc_facts:
                cc_text += f" ({cc_facts})"
    rows.append(("Independent Python crosscheck", cc_result, cc_text))

    # 3. Lean/model audit: vacuity, mutants, axiom policy.
    audit = steps.get("audit")
    if audit is None:
        audit_result = _status_text(None, missing=True)
        audit_text = "not present in report (unverified)"
    else:
        audit_detail = _detail(audit)
        audit_result = _status_text(audit.get("status"))
        if audit.get("status") == SKIP:
            audit_text = "NOT verified: " + (
                _message(audit) or "audit skipped")
        else:
            parts: list[str] = []
            if audit.get("status") != PASS and _message(audit):
                parts.append(_message(audit))
            vacuity_status = audit_detail.get("vacuity_status")
            if vacuity_status is not None:
                vac = f"vacuity={vacuity_status}"
                if audit_detail.get("vacuity_reason"):
                    vac += f" ({audit_detail['vacuity_reason']})"
                parts.append(vac)
            elif audit.get("status") == PASS:
                parts.append("vacuity: not reported (not confirmed by this summary)")
            if any(key in audit_detail for key in
                   ("mutants_total", "mutants_evaluated", "mutants_killed")):
                killed = audit_detail.get("mutants_killed")
                evaluated = audit_detail.get(
                    "mutants_evaluated", audit_detail.get("mutants_total"))
                mut = f"mutants={killed}/{evaluated} killed"
                total = audit_detail.get("mutants_total")
                if total is not None and total != evaluated:
                    mut += f" (total={total})"
                if audit_detail.get("mutants_survived"):
                    mut += f", survived={audit_detail['mutants_survived']}"
                if audit_detail.get("mutants_unknown"):
                    mut += f", unknown={audit_detail['mutants_unknown']}"
                if audit_detail.get("mutants_capped"):
                    mut += (f", capped {audit_detail.get('mutants_limit')}/"
                            f"{audit_detail.get('mutants_total_on_disk')} "
                            "(scope-reduced)")
                parts.append(mut)
            elif audit.get("status") == PASS:
                parts.append("mutants: not reported (not confirmed by this summary)")
            axioms = audit_detail.get("axioms")
            if isinstance(axioms, dict):
                axiom_bits = []
                if "allowed_axioms" in axioms:
                    axiom_bits.append("allowed=" + ",".join(
                        str(item) for item in axioms.get("allowed_axioms") or []))
                if isinstance(axioms.get("custom_axioms"), list):
                    custom = ",".join(
                        str(item) for item in axioms["custom_axioms"]) or "none"
                    axiom_bits.append("custom=" + custom)
                if "native_decide" in axioms:
                    axiom_bits.append(
                        f"native_decide={bool(axioms['native_decide'])}")
                if "bv_decide" in axioms:
                    allowed_bv = axioms.get("bv_decide_allowed")
                    axiom_bits.append(
                        f"bv_decide={bool(axioms['bv_decide'])} "
                        f"(allowed={allowed_bv})")
                label = "OK" if axioms.get("ok") else "FAIL"
                ai = f"axioms={label}"
                if axiom_bits:
                    ai += " (" + "; ".join(axiom_bits) + ")"
                parts.append(ai)
            elif audit.get("status") == PASS:
                parts.append("axioms: not reported (not confirmed by this summary)")
            contract_errors = audit_detail.get("contract_errors")
            if isinstance(contract_errors, list) and contract_errors:
                parts.append(f"contract_errors={len(contract_errors)}")
            audit_text = "; ".join(parts) if parts else (
                _message(audit) or "no audit detail reported")
    rows.append(("Lean/model audit (vacuity, mutants, axioms)",
                 audit_result, audit_text))

    # 4. X / 4-valued behavior.
    xcheck = steps.get("xcheck")
    if xcheck is None:
        x_result = _status_text(None, missing=True)
        x_text = "not present in report (unverified); no X-free claim"
    else:
        x_detail = _detail(xcheck)
        x_result = _status_text(xcheck.get("status"))
        if xcheck.get("status") == PASS:
            x_facts = _maybe_bits(x_detail, ("checks",))
            x_text = "configured Stateful-X check passed"
            if x_facts:
                x_text += f" ({x_facts})"
            x_text += ("; this covers only the configured xcheck scope and is "
                       "not a general X-free proof for arbitrary RTL")
        elif xcheck.get("status") == SKIP:
            x_text = "NOT verified: " + (
                _message(xcheck) or "xcheck skipped") + "; no X-free claim"
        else:
            x_text = _message(xcheck) or x_result
            x_text += "; X / 4-valued behavior is not verified as PASS"
    rows.append(("X / 4-valued behavior", x_result, x_text))

    # 5. Safety property enumeration (never inferred from a PASS summary).
    rows.append((
        "Safety / property scope",
        "— NOT ENUMERATED by check",
        "This summary does not enumerate or independently prove individual "
        "safety/invariant properties; only the configured Lean proof/audit "
        "results above and the contract scope below apply.",
    ))

    # 6. SVA / Frame / Liveness / external evidence: absent from check.
    rows.append((
        "SVA / Frame / Liveness / external evidence",
        "— NOT CHECKED by rtllink check",
        "No SVA, frame-condition, liveness or external-evidence result is "
        "present in this check report. SVA is handled separately "
        "(`rtllink spec --sva` / `--sva-evidence`); frame/liveness and external "
        "evidence require sign-off evidence or separate review. This report "
        "does not prove them.",
    ))

    lines = [
        "## Assurance summary",
        "",
        "Display-only projection of the check steps above. It adds no new proof, "
        "leaves `report.json` and sign-off digests unchanged, and never upgrades "
        "a SKIP, absent, FAIL, ERROR, TIMEOUT or UNKNOWN step to verified.",
        "",
        "| Area | Result | What was checked / limit |",
        "| --- | --- | --- |",
    ]
    for area, result, text in rows:
        lines.append(f"| {_cell(area)} | {_cell(result)} | {_cell(text)} |")
    if report.get("diagnostics"):
        lines.append("")
        lines.append("Failure/unresolved details are in the `## Diagnostics` "
                     "section below; failing steps are not verified.")
    lines += ["", "### Contract scope and non-claims", ""]
    contract = _contract_data(cfg)
    scope = _design_scope_text(cfg)
    if scope:
        lines.append(f"- Design scope: {scope}")
    if contract is None:
        lines.append("- Contract scope unavailable: no readable `contract.json` "
                     "was supplied to the report renderer (NOT verified here).")
    else:
        signoff = contract.get("signoff")
        signoff = signoff if isinstance(signoff, dict) else {}
        required = signoff.get("required_steps")
        if isinstance(required, list) and required:
            lines.append("- Contract required_steps (declared in `contract.json`): "
                         + ", ".join(f"`{item}`" for item in required))
        else:
            lines.append("- Contract required_steps: not declared")
        skipped = signoff.get("skipped_steps")
        if isinstance(skipped, list) and skipped:
            for item in skipped:
                if isinstance(item, dict):
                    reason = f": {item.get('reason')}" if item.get("reason") else ""
                    lines.append(
                        f"- Contract skipped_steps: `{item.get('step', '?')}` "
                        f"({item.get('status', 'SKIP')}){reason}")
        else:
            lines.append("- Contract skipped_steps: none declared")
        non_claims = contract.get("non_claims")
        if isinstance(non_claims, list) and non_claims:
            lines.append(f"- Contract non_claims (verbatim from `contract.json`; "
                         f"{len(non_claims)} declared, display-only, not "
                         "re-verified by this summary):")
            for item in non_claims:
                lines.append(f"  - {item}")
        else:
            lines.append("- Contract non_claims: none declared")
    return lines


def markdown(report: dict[str, Any], cfg: Any = None) -> str:
    """Render a compact, human-readable report.

    *cfg* is optional and additive (issue #165 item 5): when supplied, the
    display-only Assurance summary includes contract scope/non-claims and
    design parameters.  It never changes ``report.json``.
    """
    lines = [
        f"# rtllink report: `{report['design']}`",
        "",
        f"- top: `{report['top']}`",
        f"- timestamp: {report['timestamp']}",
        f"- exit code: **{report['exit_code']}** "
        "(0 = all PASS/SKIP, 1 = FAIL/ERROR, 2 = config error, "
        "3 = TIMEOUT/UNKNOWN (unresolved))",
        "",
        "| Step | Status | Detail |",
        "| --- | --- | --- |",
    ]
    for step in report["steps"]:
        bits = []
        detail = step["detail"]
        for key in ("cells", "checks", "sha256", "mutants_killed", "mutants_evaluated",
                    "mutants_total", "mutants_unknown", "checks_run", "ran"):
            if key in detail:
                bits.append(f"{key}={detail[key]}")
        message = step["message"]
        if message and not (message == f"{detail.get('checks')} checks"
                            and "checks" in detail):
            bits.append(message.replace("|", "\\|"))
        lines.append(
            f"| `{step['name']}` | {_STATUS_MARK.get(step['status'], '')} "
            f"{step['status']} | {', '.join(bits) if bits else '—'} |"
        )
    lines.append("")
    lines.extend(_assurance_summary(report, cfg))
    lines += ["", "## Notes", ""]
    for step in report["steps"]:
        if step["detail"].get("notes"):
            lines.append(f"- **{step['name']}**")
            for note in step["detail"]["notes"]:
                lines.append(f"  - {note}")
    counterexample = report.get("counterexample")
    if counterexample:
        sources = ", ".join(
            f"{item.get('name')}={item.get('src')}"
            for item in counterexample.get("sources", [])
            if isinstance(item, dict) and item.get("src"))
        lines += ["", "## Counterexample", ""]
        lines.append(
            f"- `{counterexample['path']}` sha256={counterexample['sha256']} "
            f"(step={counterexample.get('step')}, kind={counterexample.get('kind')})"
        )
        if sources:
            lines.append(f"- RTL src: {sources}")
    diagnostics = report.get("diagnostics") or []
    if diagnostics:
        lines += ["", "## Diagnostics", ""]
        for item in diagnostics:
            header = f"`{item.get('kind')}` step=`{item.get('step')}` " \
                     f"status={item.get('status')}"
            if item.get("target"):
                header += f" target=`{item['target']}`"
            lines.append(f"- {header}: {item.get('message', '')}")
            ce = item.get("counterexample")
            if isinstance(ce, dict) and ce.get("path"):
                lines.append(
                    f"  - counterexample: `{ce['path']}` "
                    f"sha256={ce.get('sha256', '')} kind={ce.get('kind', '')}"
                )
            mutant = item.get("mutant")
            if isinstance(mutant, dict):
                lines.append(
                    f"  - mutant: `{mutant.get('file', '')}` "
                    f"status={mutant.get('status', '')} "
                    f"killed={mutant.get('killed')}"
                )
            vacuity = item.get("vacuity")
            if isinstance(vacuity, dict):
                reason = f" reason={vacuity['reason']}" if vacuity.get("reason") else ""
                lines.append(
                    f"  - vacuity: status={vacuity.get('status', '')}{reason}"
                )
            sources = item.get("sources") or []
            if sources:
                rendered = ", ".join(
                    f"{src.get('name')}={src.get('src')}"
                    for src in sources
                    if isinstance(src, dict) and src.get("src")
                )
                if rendered:
                    lines.append(f"  - RTL src: {rendered}")
            for hint in item.get("hints") or []:
                lines.append(f"  - hint: {hint}")
    warnings = report.get("warnings") or []
    if warnings:
        lines += ["", "## Warnings", ""]
        lines += [f"- {warning}" for warning in warnings]
    lines.append("")
    return "\n".join(lines)


def write_report(cfg: Any, steps: list[StepResult], out_dir: Path | None = None) -> dict[str, Any]:
    """Write ``report.json`` and ``report.md`` into *out_dir* (example dir)."""
    out_dir = Path(out_dir) if out_dir is not None else cfg.example_dir
    report = build_report(cfg, steps)
    out_dir.mkdir(parents=True, exist_ok=True)
    (out_dir / "report.json").write_text(
        json.dumps(report, indent=2, ensure_ascii=False) + "\n", encoding="utf-8"
    )
    (out_dir / "report.md").write_text(markdown(report, cfg=cfg), encoding="utf-8")
    return report


def print_summary(report: dict[str, Any]) -> None:
    """Print the short CI-facing summary line."""
    s = report["summary"]
    print(
        f"rtllink {report['design']}: exit={report['exit_code']} "
        f"PASS={s[PASS]} FAIL={s[FAIL]} SKIP={s[SKIP]} ERROR={s[ERROR]} "
        f"TIMEOUT={s[TIMEOUT]} UNKNOWN={s[UNKNOWN]}"
    )
