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
from functools import lru_cache
from pathlib import Path
from typing import Any

from . import report as report_mod
from .config import ConfigError, load_config, require_pinned

SCHEMA_VERSION = 1
KIND = "rtllink.signoff"
POLICY = "signoff-v1"
DEFAULT_REQUIRED_STEPS = ("inventory", "gen", "crosscheck", "audit")
STATUSES = ("PASS", "FAIL", "SKIP", "ERROR", "TIMEOUT", "UNKNOWN")
UNRESOLVED = tuple(report_mod.UNRESOLVED)

# Deterministic fields of a step detail.  Anything time- or path-dependent
# (message, timestamp, elapsed_s, wall_s, reason, failures, ...) stays out of
# the hash so the same inputs yield the same digest on every run.
DETAIL_KEYS = (
    "ran", "skipped", "pass", "excluded_from_pass", "sha256", "cells",
    "census", "checks", "checks_run", "mutants_killed", "mutants_evaluated",
    "mutants_total", "mutants_unknown", "vacuity_status", "vacuity_ok",
)
CROSSCHECK_KEYS = ("pass", "checks", "ran")
AXIOM_KEYS = ("ok", "custom_axioms", "native_decide", "bv_decide",
              "bv_decide_allowed")
SVA_OUT_OF_SCOPE = (
    "assertion macros are stripped by Yosys 0.71; no SVA survives into the "
    "pinned netlist"
)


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


def _one_line(value: Any) -> str:
    return " ".join(str(value).split())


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
# Environment projection (recorded, never gated on its own)
# ---------------------------------------------------------------------------

def _tool_version(root: Path) -> str:
    pyproject = root / "pyproject.toml"
    try:
        text = pyproject.read_text(encoding="utf-8")
    except OSError:
        return "unknown"
    match = re.search(r'^\s*version\s*=\s*"([^"]+)"', text, re.MULTILINE)
    return match.group(1) if match else "unknown"


def _command_line(command: list[str], root: Path) -> str:
    try:
        proc = subprocess.run(command, cwd=str(root), capture_output=True,
                              text=True, timeout=5)
    except (OSError, subprocess.SubprocessError):
        return "unknown"
    return _one_line((proc.stdout or proc.stderr).splitlines()[0] if
                     (proc.stdout or proc.stderr).strip() else "") or "unknown"


@lru_cache(maxsize=8)
def _git_info(root: Path) -> dict[str, Any]:
    def git(*args: str) -> str:
        try:
            proc = subprocess.run(["git", *args], cwd=str(root),
                                  capture_output=True, text=True, timeout=5)
        except (OSError, subprocess.SubprocessError):
            return ""
        return proc.stdout.strip() if proc.returncode == 0 else ""
    return {"version": _tool_version(root), "git_sha": git("rev-parse", "HEAD"),
            "dirty": bool(git("status", "--porcelain"))}


@lru_cache(maxsize=8)
def _lean_info(root: Path) -> dict[str, Any]:
    try:
        toolchain = (root / "lean-toolchain").read_text(encoding="utf-8").strip()
    except OSError:
        toolchain = "unknown"
    return {"toolchain": toolchain or "unknown",
            "version": _command_line(["lean", "--version"], root),
            "lake": _command_line(["lake", "--version"], root)}


@lru_cache(maxsize=8)
def _mathlib_info(root: Path) -> dict[str, Any]:
    path = root / "lake-manifest.json"
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError):
        return {"revision": None, "source": "lake-manifest.json"}
    packages = data.get("packages", []) if isinstance(data, dict) else []
    for package in packages:
        if isinstance(package, dict) and package.get("name") == "mathlib":
            return {"revision": package.get("rev"), "source": "lake-manifest.json"}
    return {"revision": None, "source": "lake-manifest.json"}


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
    """Project the policy inputs declared by contract.json / design.toml."""
    declared = contract.get("signoff")
    declared = declared if isinstance(declared, dict) else {}
    formal = contract.get("formal") or {}
    steps = list(declared.get("required_steps", DEFAULT_REQUIRED_STEPS))
    if cfg.xcheck_enabled and "xcheck" not in steps:
        steps.append("xcheck")
    theorems = [formal.get("theorem")] if formal.get("theorem") else []
    extra = declared.get("required_theorems", [])
    if isinstance(extra, list):
        theorems += [name for name in extra if isinstance(name, str)]
    return {
        "policy": POLICY,
        "required_steps": steps,
        "required_theorems": sorted(set(theorems)),
        "sva_evidence_required": bool(declared.get("sva_evidence_required", False)),
        "timeout_s": cfg.lean_timeout_s,
        "timeout_source": cfg.lean_timeout_source,
    }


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


def project_coverage(cfg: Any, contract: dict[str, Any], root: Path,
                     *, kernel_checked: bool) -> dict[str, Any]:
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
    return {
        "properties": properties,
        "sva": {
            "status": "OUT_OF_SCOPE",
            "reason": str(formal.get("sva_scope_reason", SVA_OUT_OF_SCOPE)),
            "external_evidence": json.loads(canonical(evidence)),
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


def canonical_report(report: dict[str, Any]) -> str:
    """Time-independent JSON text for a stdin report carried in the manifest.

    ``check --json`` includes ``timestamp``, ``elapsed_s`` and step messages,
    so embedding its raw bytes would make the manifest digest change on every
    run.  Keep only the deterministic gate inputs (already projected into the
    body as ``report_ref`` / ``decisions``) and bind those instead.
    """
    return canonical({
        "schema_version": report.get("schema_version"),
        "design": report.get("design"),
        "top": report.get("top"),
        "exit_code": report.get("exit_code"),
        "summary": report.get("summary"),
        "steps": [
            {"name": step.get("name"), "status": step.get("status"),
             "detail_hash": detail_hash(step)}
            for step in report.get("steps", [])
            if isinstance(step, dict)
        ],
    })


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
                   equivalence: dict[str, Any] | None = None) -> dict[str, Any]:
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
    verbatim ``non_claims``, are untouched.
    """
    require_pinned(cfg)
    if report_source not in ("file", "stdin"):
        raise ConfigError(f"invalid report source: {report_source!r}")
    if report_source == "stdin" and not isinstance(report_inline, str):
        raise ConfigError("stdin report requires its inline text")
    validate_report(report, report_path)
    check_report_fresh(cfg, report)
    root = cfg.root
    contract = contract if contract is not None else load_contract(cfg)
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
            "rtllink": _git_info(root),
            "python": platform.python_version(),
            "lean": _lean_info(root),
            "mathlib": _mathlib_info(root),
            "yosys": {"declared": cfg.yosys_version, "observed": None,
                      "source": "design.toml/netlist.yosys"},
            "lake_build": dict(lake_build) if lake_build is not None
                          else _default_lake_build(report),
        },
        "pins": project_pins(cfg, contract, root),
        "proofs": project_proofs(cfg, contract, root,
                                 kernel_checked=kernel_checked),
        "decisions": decisions,
        "audit": project_audit(report, cfg),
        "coverage": project_coverage(cfg, contract, root,
                                     kernel_checked=kernel_checked),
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
    if equivalence is not None:
        # Lazy import: equivalence.py shares canonical() with this module.
        from . import equivalence as equivalence_mod
        body["equivalence"] = equivalence_mod.normalize_result(equivalence,
                                                               cfg=cfg)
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
    decisions = {d.get("step"): d for d in body.get("decisions", [])
                 if isinstance(d, dict)}
    for name in required_steps:
        decision = decisions.get(name)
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

    audit = body.get("audit") or {}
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
    if not mutants.get("independent"):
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

    if not body.get("non_claims"):
        failed.append("non_claims_empty")
    if not body.get("tcb"):
        failed.append("tcb_empty")
    build = (body.get("tools") or {}).get("lake_build") or {}
    build_code = build.get("exit_code")
    if build_code is None:
        unresolved.append("lake_build_unknown")
    elif build_code != 0:
        failed.append("lake_build_failed")
    if gates.get("sva_evidence_required") and not (
            (body.get("coverage") or {}).get("sva") or {}).get("external_evidence"):
        failed.append("sva_evidence_missing")
    if gates.get("timeout_source") and gates["timeout_source"] != "default":
        # Visibility, not a verdict: a raised limit is never hidden.
        notes.append(f"timeout_source:{gates['timeout_source']}")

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

def _config_error_assessment(text: str, *, original: dict[str, Any] | None = None
                             ) -> dict[str, Any]:
    base = original or {}
    return {
        "policy": POLICY,
        "result": "FAIL",
        "reasons": sorted(set(["config:" + text, *base.get("reasons", [])])),
    }


def verify(signoff_path: str | Path) -> dict[str, Any]:
    """Verify one manifest: digest, report bytes, projections and policy.

    Returns an assessment.  Exit code 2 reasons start with ``config:``;
    callers use :func:`assessment_exit`.  No Lean is executed and no file is
    modified.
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
        errors.append(f"report_ref_source_invalid:{source}")

    design_path = path.parent / "design.toml"
    if not design_path.is_file():
        errors.append("design_toml_missing")
    else:
        try:
            cfg = load_config(design_path)
            contract = load_contract(cfg)
            root = cfg.root
            expected_design = project_design(cfg, contract)
            if expected_design.get("fingerprint") != \
                    (body.get("design") or {}).get("fingerprint"):
                errors.append("stale_report:design_mismatch")
            expected_pins = project_pins(cfg, contract, root, strict=False)
            if expected_pins["pin_sha256"] != (body.get("pins") or {}).get("pin_sha256"):
                errors.append("pin_mismatch")
            if project_gates(cfg, contract) != body.get("gates"):
                errors.append("gates_mismatch")
            if list(contract.get("non_claims") or []) != body.get("non_claims"):
                errors.append("non_claims_mismatch")
            lean = (body.get("tools") or {}).get("lean") or {}
            if lean.get("toolchain") != _lean_info(root)["toolchain"]:
                errors.append("toolchain_drift")
            mathlib = (body.get("tools") or {}).get("mathlib") or {}
            if mathlib.get("revision") != _mathlib_info(root)["revision"]:
                errors.append("mathlib_revision_drift")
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
    return assessment
