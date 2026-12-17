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


def markdown(report: dict[str, Any]) -> str:
    """Render a compact, human-readable report."""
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
    (out_dir / "report.md").write_text(markdown(report), encoding="utf-8")
    return report


def print_summary(report: dict[str, Any]) -> None:
    """Print the short CI-facing summary line."""
    s = report["summary"]
    print(
        f"rtllink {report['design']}: exit={report['exit_code']} "
        f"PASS={s[PASS]} FAIL={s[FAIL]} SKIP={s[SKIP]} ERROR={s[ERROR]} "
        f"TIMEOUT={s[TIMEOUT]} UNKNOWN={s[UNKNOWN]}"
    )
