"""Advisory JUnit XML / SARIF projections of ``report.json`` + ``signoff.json``.

Issue #74: feed the existing CI dashboards (JUnit test results, GitHub Code
Scanning SARIF) without inventing a second source of truth.  This module only
*reads* the two documents; it never writes to them, never changes a sign-off
digest and is never a sign-off input.  The findings it produces are labelled
``advisory`` in both formats.

The four verification domains that must stay visible in a dashboard are
control FSM, handshake, CDC boundary and X-optimism.  Each has a stable rule id
shared by JUnit ``classname`` and SARIF ``ruleId`` so a result can be tracked
across both viewers.  Status mapping is deliberately conservative: an
unresolved TIMEOUT/UNKNOWN is a SARIF ``warning`` and a JUnit failure, never a
green PASS.

The module is stdlib-only, deterministic (same inputs -> same bytes) and safe
to import from ``cli.py``.
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import tempfile
import xml.etree.ElementTree as ET
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from . import __version__ as TOOL_VERSION
from . import report as report_mod
from .config import ConfigError

SARIF_VERSION = "2.1.0"
SARIF_SCHEMA = "https://json.schemastore.org/sarif-2.1.0.json"
INFORMATION_URI = "https://github.com/kyama17/rtllink"
TOOL_NAME = "rtllink"
KIND = "rtllink-ci-advisory"

DOMAIN_PIPELINE = "pipeline"
DOMAIN_CONTROL = "control-fsm"
DOMAIN_HANDSHAKE = "handshake"
DOMAIN_CDC = "cdc-boundary"
DOMAIN_X = "x-optimism"

# Stable ids: a dashboard rule and a JUnit class name denote the same audit
# area.  RTL0000 is the advisory pipeline/sign-off envelope, RTL0001..0004 are
# the four domains named in issue #74.
RULES: tuple[dict[str, Any], ...] = (
    {
        "id": "RTL0000", "name": "Pipeline", "domain": DOMAIN_PIPELINE,
        "short": "rtllink check/sign-off pipeline completed",
        "full": "Advisory view of the check steps and sign-off envelope that "
                "do not belong to a specific RTL verification domain.",
    },
    {
        "id": "RTL0001", "name": "ControlFSM", "domain": DOMAIN_CONTROL,
        "short": "control FSM / cone model is consistent",
        "full": "Control cones, control assignments, vacuity witnesses, "
                "mutant killing and axiom audit of the generated model.",
    },
    {
        "id": "RTL0002", "name": "Handshake", "domain": DOMAIN_HANDSHAKE,
        "short": "request/ready handshake agrees with the netlist",
        "full": "Independent Python evaluation of handshake-style control "
                "vectors against the pinned netlist (crosscheck).",
    },
    {
        "id": "RTL0003", "name": "CDCBoundary", "domain": DOMAIN_CDC,
        "short": "CDC / asynchronous boundary is conservative",
        "full": "Clock-domain-crossing and Gray-pointer boundary checks, "
                "including reviewed or unreviewed X/CDC counterexamples.",
    },
    {
        "id": "RTL0004", "name": "XOptimism", "domain": DOMAIN_X,
        "short": "Stateful X over-approximation has no observable defect",
        "full": "Finite-domain stateful-X check and its conservative "
                "counterexamples (xcheck / X triage).",
    },
)
RULE_BY_DOMAIN = {rule["domain"]: rule["id"] for rule in RULES}
RULE_BY_ID = {rule["id"]: rule for rule in RULES}

# SARIF 2.1.0 level vocabulary.  PASS/SKIP are informational; an unresolved
# audit is surfaced as a warning (SARIF) and a failure (JUnit), never a PASS.
LEVEL_BY_STATUS = {
    report_mod.PASS: "note",
    report_mod.SKIP: "note",
    report_mod.FAIL: "error",
    report_mod.ERROR: "error",
    report_mod.TIMEOUT: "warning",
    report_mod.UNKNOWN: "warning",
}
TRIAGE_STATUS = {
    "accepted": report_mod.PASS,
    "out-of-scope": report_mod.PASS,
    "real-defect": report_mod.FAIL,
}
ASSESSMENT_STATUS = {
    "PASS": report_mod.PASS,
    "FAIL": report_mod.FAIL,
    "UNRESOLVED": report_mod.UNKNOWN,
}
_CDC_RE = re.compile(r"cdc|gray|async|clock[\s_-]?domain|crossing", re.I)
_X_RE = re.compile(r"stateful[\s_-]?x|x[\s_-]?optimism|4[\s_-]?value|"
                   r"metastab", re.I)
_HANDSHAKE_RE = re.compile(r"handshake|valid[\s_-]?ready|req_i|ready_i", re.I)


def _one_line(value: Any) -> str:
    text = " ".join(str(value).split()) if value is not None else ""
    return text[:2000]


def _text(value: Any) -> str:
    """XML-safe text: drop characters illegal in XML 1.0, keep one line."""
    text = _one_line(value)
    return "".join(ch for ch in text
                   if ch in "\t\n\r" or 0x20 <= ord(ch) <= 0xD7FF
                   or 0xE000 <= ord(ch) <= 0xFFFD
                   or 0x10000 <= ord(ch) <= 0x10FFFF)


def canonical(value: Any) -> str:
    """The same canonical encoding signoff uses (for stable fingerprints)."""
    return json.dumps(value, sort_keys=True, separators=(",", ":"),
                      ensure_ascii=False)


def map_domain(step: dict[str, Any]) -> str:
    """Project one check step onto one of the five advisory rule domains.

    The mapping is intentionally mechanical: names first, then tokens from the
    step's message / notes / witness.  It never rewrites a status and never
    promotes a SKIP to a PASS.
    """
    if not isinstance(step, dict):
        return DOMAIN_PIPELINE
    name = str(step.get("name") or "")
    detail = step.get("detail")
    detail = detail if isinstance(detail, dict) else {}
    witness = detail.get("counterexample")
    witness_kind = str(witness.get("kind") or "") if isinstance(witness, dict) else ""
    text = " ".join(str(item) for item in (
        name, step.get("message"), detail.get("message"), witness_kind,
        " ".join(str(item) for item in (detail.get("notes") or [])
                 if item is not None),
    ) if item is not None)
    if name == "xcheck":
        return DOMAIN_CDC if _CDC_RE.search(witness_kind) else DOMAIN_X
    if name == "crosscheck":
        return DOMAIN_CDC if _CDC_RE.search(text) else DOMAIN_HANDSHAKE
    if name in ("inventory", "gen", "audit"):
        return DOMAIN_CONTROL
    if _X_RE.search(text):
        return DOMAIN_X
    if _CDC_RE.search(text):
        return DOMAIN_CDC
    if _HANDSHAKE_RE.search(text):
        return DOMAIN_HANDSHAKE
    return DOMAIN_PIPELINE


@dataclass(frozen=True)
class Finding:
    """One dashboard-visible advisory observation."""

    rule_id: str
    domain: str
    subject: str
    status: str
    message: str
    properties: dict[str, Any] = field(default_factory=dict)
    elapsed_s: float = 0.0

    @property
    def classname(self) -> str:
        return f"{TOOL_NAME}.{self.rule_id}.{self.domain}"

    def fingerprint(self) -> str:
        raw = f"{self.rule_id}|{self.subject}|{self.domain}".encode("utf-8")
        return hashlib.sha256(raw).hexdigest()[:16]


def _validate_report(report: Any) -> None:
    if not isinstance(report, dict):
        raise ConfigError("invalid report: expected a JSON object")
    steps = report.get("steps")
    if not isinstance(steps, list) or not steps:
        raise ConfigError("invalid report: steps must be a non-empty list")
    for step in steps:
        if (not isinstance(step, dict) or not isinstance(step.get("name"), str)
                or step.get("status") not in LEVEL_BY_STATUS):
            raise ConfigError("invalid report: malformed step entry")
    code = report.get("exit_code")
    if isinstance(code, bool) or not isinstance(code, int) or code not in (0, 1, 2, 3):
        raise ConfigError(f"invalid report: exit_code {code!r} is not 0/1/2/3")


def report_exit(report: dict[str, Any]) -> int:
    """The source report's exit code (the CLI echoes it; 0/1/2/3 only)."""
    _validate_report(report)
    return int(report["exit_code"])


def _scalar(value: Any) -> str | int | float | bool | None:
    if value is None or isinstance(value, (str, int, float, bool)):
        return value
    return _one_line(value)


def _status_of(detail: dict[str, Any], key: str) -> str | None:
    value = detail.get(key)
    return value if value in LEVEL_BY_STATUS else None


def _finding(step: dict[str, Any], domain: str, subject: str, status: str,
             message: Any, extra: dict[str, Any] | None = None) -> Finding:
    detail = step.get("detail")
    detail = detail if isinstance(detail, dict) else {}
    props: dict[str, Any] = {
        "advisory": True,
        "source": "report.json",
        "step": str(step.get("name") or ""),
        "status": status,
    }
    for key in ("cells", "checks", "sha256", "mutants_killed",
                "mutants_evaluated", "mutants_total", "mutants_unknown"):
        if key in detail:
            props[key] = _scalar(detail[key])
    if extra:
        props.update({key: _scalar(value) for key, value in extra.items()})
    elapsed = step.get("elapsed_s")
    try:
        elapsed_s = float(elapsed) if elapsed is not None else 0.0
    except (TypeError, ValueError):
        elapsed_s = 0.0
    return Finding(RULE_BY_DOMAIN[domain], domain, subject, status,
                   _one_line(message), props, max(elapsed_s, 0.0))


def _review_status(cid: str, triage: dict[str, Any] | None) -> tuple[str, str]:
    """Status + human reason for one counterexample, using signoff triage."""
    entries = (triage or {}).get("entries") or []
    for entry in entries:
        if isinstance(entry, dict) and entry.get("id") == cid:
            status = str(entry.get("status") or "")
            return TRIAGE_STATUS.get(status, report_mod.UNKNOWN), status
    return report_mod.UNKNOWN, "unreviewed"


def _triaged_ids(triage: dict[str, Any] | None) -> set[str]:
    """Ids the manifest actually knows about (entries or observed witnesses).

    A report-side witness is suppressed only when the attached triage contains
    that exact id.  A partial or stale triage must never hide a fresh
    counterexample from the dashboard.
    """
    ids: set[str] = set()
    for key in ("entries", "counterexamples"):
        for item in ((triage or {}).get(key) or []):
            if isinstance(item, dict) and isinstance(item.get("id"), str) \
                    and item["id"]:
                ids.add(item["id"])
    return ids


def _witness_id(witness: Any) -> str:
    return "cx-" + hashlib.sha256(canonical(witness).encode("utf-8")).hexdigest()[:16]


def _triage_domain(record: dict[str, Any]) -> str:
    witness = record.get("witness") if isinstance(record, dict) else None
    kind = str(witness.get("kind") or "") if isinstance(witness, dict) else ""
    text = f"{kind} {record.get('id', '')}"
    return DOMAIN_CDC if _CDC_RE.search(text) else DOMAIN_X


def _report_findings(report: dict[str, Any],
                     triage: dict[str, Any] | None) -> list[Finding]:
    out: list[Finding] = []
    for step in report["steps"]:
        name = str(step.get("name") or "")
        status = str(step.get("status"))
        domain = map_domain(step)
        message = _one_line(step.get("message")) or f"{name}: {status}"
        out.append(_finding(step, domain, name, status, message))
        detail = step.get("detail")
        detail = detail if isinstance(detail, dict) else {}

        if name == "audit" and detail:
            vacuity = detail.get("vacuity_status")
            if vacuity == "OK":
                vacuity = report_mod.PASS
            if vacuity in LEVEL_BY_STATUS:
                out.append(_finding(
                    step, DOMAIN_CONTROL, "audit/vacuity", vacuity,
                    f"vacuity {detail.get('vacuity_status')}", {"kind": "vacuity"}))
            if "mutants_killed" in detail:
                killed = detail.get("mutants_killed")
                evaluated = detail.get("mutants_evaluated",
                                       detail.get("mutants_total", 0))
                unknown = detail.get("mutants_unknown", 0)
                # An unresolved step stays unresolved in every derived finding:
                # a TIMEOUT/UNKNOWN audit must not show a green mutant result.
                m_status = status if status in (
                    report_mod.FAIL, report_mod.ERROR, *report_mod.UNRESOLVED
                ) else (report_mod.UNKNOWN if unknown else report_mod.PASS)
                out.append(_finding(
                    step, DOMAIN_CONTROL, "audit/mutants", m_status,
                    f"mutants {killed}/{evaluated} killed; unknown={unknown}",
                    {"kind": "mutants", "killed": killed, "evaluated": evaluated,
                     "unknown": unknown}))
            axioms = detail.get("axioms")
            if isinstance(axioms, dict):
                ok = bool(axioms.get("ok"))
                custom = list(axioms.get("custom_axioms") or [])
                out.append(_finding(
                    step, DOMAIN_CONTROL, "audit/axioms",
                    report_mod.PASS if ok else report_mod.FAIL,
                    f"axioms ok={ok}; custom={custom[:3]}; "
                    f"native_decide={bool(axioms.get('native_decide'))}",
                    {"kind": "axioms", "custom_axioms": len(custom)}))

        if name == "xcheck":
            witness = detail.get("counterexample")
            if isinstance(witness, dict):
                # Align with signoff.project_counterexamples(): a SKIP or a
                # step that did not run cannot own a reviewable witness.
                if status == report_mod.SKIP or detail.get("ran") is False:
                    continue
                cid = _witness_id(witness)
                if cid in _triaged_ids(triage):
                    # The manifest's triage finding is the authoritative view
                    # for this exact id; never report the same id twice.
                    continue
                w_status, reviewed = _review_status(cid, triage)
                w_domain = (DOMAIN_CDC if _CDC_RE.search(str(witness.get("kind") or ""))
                            else DOMAIN_X)
                out.append(_finding(
                    step, w_domain, f"xcheck/counterexample:{cid}", w_status,
                    f"counterexample {cid}: {reviewed} "
                    f"({_one_line(witness.get('kind'))})",
                    {"counterexample": cid, "kind": "counterexample",
                     "review": reviewed}))

        if name == "crosscheck":
            failures = detail.get("failures") or []
            if isinstance(failures, list) and failures:
                for index, failure in enumerate(failures[:5], 1):
                    out.append(_finding(
                        step, domain, f"crosscheck/failure:{index}",
                        report_mod.FAIL, failure,
                        {"kind": "failure", "index": index}))
                if len(failures) > 5:
                    out.append(_finding(
                        step, domain, "crosscheck/failures", report_mod.FAIL,
                        f"{len(failures)} failures (first 5 listed)",
                        {"kind": "failure", "count": len(failures)}))
    return out


def validate_signoff(signoff: Any) -> dict[str, Any]:
    """Fail closed on a document that cannot be an rtllink sign-off manifest.

    Triage ids are used as dict keys and sorted below, so a mixed-type id must
    be rejected here (exit 2) instead of raising TypeError later (exit 1).
    """
    if not isinstance(signoff, dict):
        raise ConfigError("invalid signoff: expected a JSON object")
    if signoff.get("kind") != "rtllink.signoff" \
            or not isinstance(signoff.get("body"), dict):
        raise ConfigError("invalid signoff: kind rtllink.signoff and body required")
    digest = signoff.get("digest")
    if digest is not None and not isinstance(digest, str):
        raise ConfigError("invalid signoff: digest must be a string")
    triage = signoff["body"].get("triage")
    if triage is not None:
        if not isinstance(triage, dict):
            raise ConfigError("invalid signoff: triage must be an object")
        for key in ("entries", "counterexamples"):
            items = triage.get(key, [])
            if not isinstance(items, list):
                raise ConfigError(f"invalid signoff: triage.{key} must be a list")
            for item in items:
                if not isinstance(item, dict) or not isinstance(item.get("id"), str) \
                        or not item["id"]:
                    raise ConfigError(
                        f"invalid signoff: triage.{key} entry needs a string id")
        ids = [item["id"] for item in triage.get("entries", [])]
        if len(set(ids)) != len(ids):
            raise ConfigError("invalid signoff: duplicate triage entry id")
    return signoff


def _signoff_findings(signoff: dict[str, Any]) -> list[Finding]:
    body = signoff["body"]
    envelope: dict[str, Any] = {
        "source": "signoff.json",
        "signoff_digest": str(signoff.get("digest") or "")[:16],
        "advisory": True,
    }
    out: list[Finding] = []

    def envelope_finding(subject: str, status: str, message: Any,
                         extra: dict[str, Any] | None = None) -> Finding:
        props = dict(envelope)
        props["step"] = "signoff"
        props["status"] = status
        if extra:
            props.update(extra)
        return Finding("RTL0000", DOMAIN_PIPELINE, subject, status,
                       _one_line(message), props)

    # signoff.digest is canonical_hash(body) = sha256(canonical(body)), not the
    # canonical text itself.  Comparing the text would mark every valid
    # manifest as a false error in Code Scanning.
    integrity = hashlib.sha256(canonical(body).encode("utf-8")).hexdigest() \
        == signoff.get("digest")
    out.append(envelope_finding(
        "signoff/digest", report_mod.PASS if integrity else report_mod.FAIL,
        "signoff digest matches body" if integrity
        else "signoff digest does not match body"))

    assessment = signoff.get("assessment")
    if isinstance(assessment, dict):
        status = ASSESSMENT_STATUS.get(str(assessment.get("result")),
                                       report_mod.UNKNOWN)
        reasons = ", ".join(str(item) for item in (assessment.get("reasons") or []))
        out.append(envelope_finding(
            "signoff/assessment", status,
            f"signoff-v1 {assessment.get('result')}: {reasons or '-'}",
            {"policy": assessment.get("policy")}))

    triage = body.get("triage")
    triage = triage if isinstance(triage, dict) else None
    if triage is None:
        return out
    reviewed = {item.get("id"): item for item in (triage.get("entries") or [])
                if isinstance(item, dict) and isinstance(item.get("id"), str)}
    seen: set[str] = set()
    for record in (triage.get("counterexamples") or []):
        if not isinstance(record, dict):
            continue
        cid = str(record.get("id") or "")
        if not cid:
            continue
        seen.add(cid)
        entry = reviewed.get(cid)
        status, label = _review_status(cid, triage)
        domain = _triage_domain(record)
        out.append(Finding(
            RULE_BY_DOMAIN[domain], domain, f"signoff/triage:{cid}", status,
            f"counterexample {cid}: {label}" + (
                f" ({_one_line(entry.get('rationale'))})" if entry else ""),
            {"advisory": True, "source": "signoff.json", "step": "signoff",
             "status": status, "counterexample": cid, "review": label,
             "reviewer": (entry or {}).get("reviewer") or ""}))
    for cid, entry in sorted(reviewed.items()):
        if cid in seen:
            continue
        # An old waiver whose counterexample is gone is not a green result:
        # surface it as UNRESOLVED (SARIF warning / JUnit failure).
        domain = DOMAIN_X
        out.append(Finding(
            RULE_BY_DOMAIN[domain], domain, f"signoff/triage:{cid}",
            report_mod.UNKNOWN,
            f"stale review {cid} ({entry.get('status')}) has no counterexample "
            "in this report",
            {"advisory": True, "source": "signoff.json", "step": "signoff",
             "status": report_mod.UNKNOWN, "counterexample": cid,
             "review": entry.get("status")}))
    return out


def findings(report: dict[str, Any],
             signoff: dict[str, Any] | None = None) -> list[Finding]:
    """All advisory findings, in deterministic order (report then signoff)."""
    _validate_report(report)
    triage = None
    if signoff is not None:
        signoff = validate_signoff(signoff)
        body = signoff["body"]
        candidate = body.get("triage")
        triage = candidate if isinstance(candidate, dict) else None
    out = _report_findings(report, triage)
    if signoff is not None:
        out.extend(_signoff_findings(signoff))
    return out


# ---------------------------------------------------------------------------
# JUnit XML
# ---------------------------------------------------------------------------

def _case(element: ET.Element, finding: Finding) -> None:
    case = ET.SubElement(element, "testcase", {
        "classname": finding.classname,
        "name": _text(finding.subject),
        "time": f"{finding.elapsed_s:.3f}",
    })
    props = ET.SubElement(case, "properties")
    for key in sorted(finding.properties):
        value = finding.properties[key]
        if value is None:
            continue
        ET.SubElement(props, "property", {
            "name": _text(key), "value": _text(value),
        })
    message = _text(finding.message) or finding.status
    if finding.status == report_mod.FAIL:
        kind, tag = "failure", "failure"
    elif finding.status == report_mod.ERROR:
        kind, tag = "error", "error"
    elif finding.status in report_mod.UNRESOLVED:
        kind, tag = "failure", "failure"
    elif finding.status == report_mod.SKIP:
        kind, tag = "skipped", "skipped"
    else:
        kind, tag = "", ""
    if tag == "skipped":
        ET.SubElement(case, "skipped", {"message": message})
    elif tag:
        node = ET.SubElement(case, tag, {
            "message": message,
            "type": f"{TOOL_NAME}.{kind}.{finding.status}",
        })
        node.text = message


def build_junit(report: dict[str, Any],
                signoff: dict[str, Any] | None = None) -> str:
    """Return a standard JUnit XML document (advisory, deterministic)."""
    found = findings(report, signoff)
    failures = sum(1 for f in found if f.status in (report_mod.FAIL, *report_mod.UNRESOLVED))
    errors = sum(1 for f in found if f.status == report_mod.ERROR)
    skipped = sum(1 for f in found if f.status == report_mod.SKIP)
    elapsed = sum(f.elapsed_s for f in found)
    design = _text(report.get("design") or "design")
    top = _text(report.get("top") or "")
    counts = {
        "tests": str(len(found)), "failures": str(failures),
        "errors": str(errors), "skipped": str(skipped),
        "time": f"{elapsed:.3f}",
    }
    root = ET.Element("testsuites", {"name": TOOL_NAME, **counts})
    suite = ET.SubElement(root, "testsuite", {
        "name": f"{TOOL_NAME}.{design}", "package": design, **counts,
    })
    props = ET.SubElement(suite, "properties")
    suite_props = {
        "tool": TOOL_NAME, "version": TOOL_VERSION, "design": design,
        "top": top, "report_exit": report.get("exit_code"),
        "kind": KIND, "advisory": True,
        "signoff_digest": str((signoff or {}).get("digest") or "")[:16],
    }
    for key in sorted(suite_props):
        ET.SubElement(props, "property", {
            "name": key, "value": _text(suite_props[key]),
        })
    for item in found:
        _case(suite, item)
    body = ET.tostring(root, encoding="unicode", short_empty_elements=True)
    return '<?xml version="1.0" encoding="utf-8"?>\n' + body + "\n"


# ---------------------------------------------------------------------------
# SARIF 2.1.0
# ---------------------------------------------------------------------------

def _sarif_rules() -> list[dict[str, Any]]:
    rules = []
    for rule in RULES:
        rules.append({
            "id": rule["id"],
            "name": rule["name"],
            "shortDescription": {"text": rule["short"]},
            "fullDescription": {"text": rule["full"]},
            "defaultConfiguration": {"level": "warning"},
            "properties": {"domain": rule["domain"], "advisory": True},
        })
    return rules


def build_sarif(report: dict[str, Any],
                signoff: dict[str, Any] | None = None) -> dict[str, Any]:
    """Return a SARIF 2.1.0 log (advisory, deterministic)."""
    found = findings(report, signoff)
    design = _text(report.get("design") or "design")
    results = []
    for item in found:
        source = "signoff.json" if item.properties.get("source") == "signoff.json" \
            else "report.json"
        result: dict[str, Any] = {
            "ruleId": item.rule_id,
            "level": LEVEL_BY_STATUS.get(item.status, "warning"),
            "message": {"text": item.message},
            "locations": [{
                "physicalLocation": {
                    "artifactLocation": {"uri": source},
                    "region": {"startLine": 1},
                },
            }],
            "partialFingerprints": {"rtllinkFindingId": item.fingerprint()},
            "properties": dict(item.properties),
        }
        result["properties"]["domain"] = item.domain
        result["properties"]["subject"] = item.subject
        results.append(result)
    run: dict[str, Any] = {
        "tool": {
            "driver": {
                "name": TOOL_NAME,
                "version": TOOL_VERSION,
                "informationUri": INFORMATION_URI,
                "rules": _sarif_rules(),
            },
        },
        "results": results,
        "automationDetails": {"id": f"{TOOL_NAME}/{design}"},
        "properties": {
            "kind": KIND,
            "advisory": True,
            "design": design,
            "top": _text(report.get("top") or ""),
            "reportExit": report.get("exit_code"),
            "signoffDigest": str((signoff or {}).get("digest") or "")[:16],
        },
    }
    return {"version": SARIF_VERSION, "$schema": SARIF_SCHEMA, "runs": [run]}


# ---------------------------------------------------------------------------
# Writers
# ---------------------------------------------------------------------------

def _write_text(path: str | Path, text: str) -> Path:
    """Atomically write *text*, refusing a symlinked destination."""
    target = Path(path)
    target.parent.mkdir(parents=True, exist_ok=True)
    if target.is_symlink():
        raise ConfigError(f"refusing to write through a symlink: {target}")
    fd, raw = tempfile.mkstemp(prefix=f".{target.name}.", suffix=".tmp",
                               dir=target.parent)
    tmp = Path(raw)
    try:
        with os.fdopen(fd, "w", encoding="utf-8", newline="") as fh:
            fh.write(text)
            fh.flush()
            os.fsync(fh.fileno())
        if target.exists():
            os.chmod(tmp, target.stat().st_mode & 0o777)
        os.replace(tmp, target)
    finally:
        if tmp.exists():
            tmp.unlink()
    return target


def write_junit(path: str | Path, report: dict[str, Any],
                signoff: dict[str, Any] | None = None) -> dict[str, Any]:
    """Render and atomically write a JUnit document; return its counters."""
    xml = build_junit(report, signoff)
    target = _write_text(path, xml)
    root = ET.fromstring(xml)
    suite = root.find("testsuite")
    counts = dict(root.attrib)
    return {"path": str(target), "format": "junit", **counts,
            "suites": 1 if suite is not None else 0}


def write_sarif(path: str | Path, report: dict[str, Any],
                signoff: dict[str, Any] | None = None) -> dict[str, Any]:
    """Render and atomically write a SARIF document; return its counters."""
    document = build_sarif(report, signoff)
    target = _write_text(path, json.dumps(document, indent=2,
                                          ensure_ascii=False) + "\n")
    run = document["runs"][0]
    return {"path": str(target), "format": "sarif",
            "results": len(run["results"]), "rules": len(run["tool"]["driver"]["rules"]),
            "version": document["version"]}
