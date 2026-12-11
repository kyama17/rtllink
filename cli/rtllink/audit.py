#!/usr/bin/env python3
"""Adversarial audit for the prim_fifo_sync example (Gate G4).

Runs, in order:

1. contract lint (required keys, nl_spec length, forbidden vacuous patterns,
   formal.theorem present in formal.statement);
2. the vacuity witness ``audit/vacuity.lean`` (must typecheck);
3. mutation adequacy (every ``audit/mutants/*.lean`` must FAIL typecheck);
4. an axiom/decide scan of the generated Lean model and the link file;
5. the independent cross-check (passed in, otherwise run here).

The module is stdlib-only and writes no files: Lean output is captured in
memory, never logged into the repository.
"""

from __future__ import annotations

import argparse
import datetime as dt
import json
import os
import re
import shutil
import subprocess
import sys
import time
from concurrent.futures import ThreadPoolExecutor
from dataclasses import dataclass
try:
    import tomllib
except ModuleNotFoundError:  # Python < 3.11
    from . import _toml as tomllib
from pathlib import Path
from typing import Any

from . import bv_decide_cex as bvcex_mod
from . import crosscheck as crosscheck_mod
from . import report as report_mod
from .config import MAX_AUDIT_JOBS, ConfigError

ROOT = Path(__file__).resolve().parents[2]
DEFAULT_EXAMPLE_DIR = ROOT / "examples" / "prim_fifo_sync"
DEFAULT_MODEL = ROOT / "lean" / "RTLLink" / "Spec" / "Gen" / "PrimFifoD2.lean"
DEFAULT_LINK = ROOT / "lean" / "RTLLink" / "Spec" / "PrimFifoLink.lean"

REQUIRED_CONTRACT_KEYS = ["task_id", "title", "nl_spec", "formal", "acceptance", "budget"]
FORBIDDEN_STMT_PATTERNS = [
    r"\bTrue\b", r"\bFalse\b", r"\bsorry\b", r"\badmit\b", r"\bby\s+trivial\b",
]
DEFAULT_ALLOWED_AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
# Per-invocation Lean limit.  300 s is the historical hard-coded value: on the
# development machine a normal call takes ~3-4 s, so it leaves ~75x headroom.
# It is deliberately not raised to make slow proofs pass -- see docs/DESIGN.md.
DEFAULT_LEAN_TIMEOUT = 300
LEAN_TIMEOUT = DEFAULT_LEAN_TIMEOUT  # backwards-compatible alias
_VACUITY_STATUS = {"ok": "OK", "fail": "FAIL", "timeout": "TIMEOUT", "unknown": "UNKNOWN"}
AUDIT_BACKEND_ENV = "RTLLINK_AUDIT_BACKEND"
AUDIT_BACKENDS = ("process", "lean-meta")
# The env var stays read here (PR1).  PR2 adds a CLI slot (``audit_jobs``) and
# a design.toml slot (``audit_jobs_design``) without moving that read into
# config.py; the shared upper bound lives in config.py next to the TOML parser.
AUDIT_JOBS_ENV = "RTLLINK_AUDIT_JOBS"
_AUDIT_JOBS_CAP = 8  # each worker loads a Mathlib environment: guard memory

_PATH_KEYS = (
    "repo_root", "example_dir", "netlist", "contract", "vacuity",
    "mutants_dir", "spec", "model", "link",
)


# ---------------------------------------------------------------------------
# Lean subprocess helper
# ---------------------------------------------------------------------------

def lean_env() -> dict[str, str]:
    """Environment for ``lake env lean``: ~/.elan/bin prepended to PATH."""
    env = os.environ.copy()
    elan_bin = str(Path.home() / ".elan" / "bin")
    if elan_bin not in env.get("PATH", "").split(os.pathsep):
        env["PATH"] = f"{elan_bin}{os.pathsep}{env.get('PATH', '')}"
    return env


def classify_lean(rc: int | None, output: str) -> tuple[str, str]:
    """Classify one Lean result as ``(status, reason)``.

    ``status`` is one of ``ok`` / ``fail`` / ``timeout`` / ``unknown``:

    * ``rc is None`` is ambiguous -- the output text distinguishes a timeout
      (``TimeoutExpired``) from a failure to start ``lake`` (``OSError``);
    * ``rc < 0`` means the process died from a signal (SIGTERM from a CI job
      timeout, OOM kill, ...), which is *not* a proof failure;
    * ``rc > 0`` is a type error, i.e. a real proof failure / dead mutant.
    """
    first = output.splitlines()[0] if output else ""
    if rc is None:
        if "timed out after" in output:
            return "timeout", first
        return "unknown", first or "cannot run lake"
    if rc < 0:
        return "unknown", f"terminated by signal {-rc}"
    if rc == 0:
        return "ok", ""
    return "fail", ""


def run_lean(path: Path, repo_root: Path,
             timeout_s: int | None = None) -> tuple[int | None, float, str]:
    """Typecheck *path*; return (returncode or None, wall seconds, output).

    A missing ``lake`` or a timeout is reported as ``None``; use
    :func:`classify_lean` on the output to tell the two apart.  The optional
    third argument keeps the legacy two-argument call site working.
    """
    limit = DEFAULT_LEAN_TIMEOUT if timeout_s is None else timeout_s
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            ["lake", "env", "lean", str(path)],
            cwd=str(repo_root),
            env=lean_env(),
            capture_output=True,
            text=True,
            timeout=limit,
        )
    except subprocess.TimeoutExpired:
        return None, round(time.monotonic() - t0, 2), f"timed out after {limit} s"
    except OSError as exc:
        return None, round(time.monotonic() - t0, 2), f"cannot run lake: {exc}"
    out = (proc.stdout + "\n" + proc.stderr).strip()
    return proc.returncode, round(time.monotonic() - t0, 2), out


# ---------------------------------------------------------------------------
# Issue #4: resolve ``lake env`` once, then run ``lean`` directly in parallel
# ---------------------------------------------------------------------------

@dataclass
class LeanContext:
    """A single resolved ``lake env``: lean binary, env dump, cwd and wall time.

    ``error`` is set only when the tool could not be resolved; it is never a
    proof result and must go through the issue #15 UNKNOWN path.
    """
    lean_bin: str
    env: dict[str, str]
    wall_s: float
    error: str | None = None
    cwd: str = ""


def _env_failure(error: str, wall_s: float) -> LeanContext:
    """An unresolved environment has no lean binary and no usable env."""
    return LeanContext("", {}, round(wall_s, 2), error)


def resolve_lean_env(repo_root: Path, timeout_s: int | None = None) -> LeanContext:
    """Resolve ``lake env`` exactly once and return the context for ``lean``.

    ``lake env`` dumps ``NAME=VALUE`` lines on **stdout**; its stderr carries
    ``info: ...`` materialisation messages and is deliberately not merged in.
    Every value is inherited from ``lean_env()`` unless overridden by the dump,
    so PATH / LEAN_SYSROOT / (DYLD_)LD_LIBRARY_PATH survive unchanged.
    """
    limit = DEFAULT_LEAN_TIMEOUT if timeout_s is None else timeout_s
    base = lean_env()
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            ["lake", "env"],
            cwd=str(repo_root),
            env=base,
            capture_output=True,
            text=True,
            timeout=limit,
            shell=False,
        )
    except subprocess.TimeoutExpired:
        return _env_failure(f"timed out after {limit} s", time.monotonic() - t0)
    except OSError as exc:
        return _env_failure(f"cannot run lake: {exc}", time.monotonic() - t0)
    wall_s = round(time.monotonic() - t0, 2)
    if proc.returncode != 0:
        return _env_failure(
            f"cannot run lake: 'lake env' exited with {proc.returncode}", wall_s)
    env = dict(base)
    for line in (proc.stdout or "").splitlines():
        if "=" not in line:
            continue
        name, value = line.split("=", 1)
        if not name.isidentifier():
            continue
        env[name] = value
    missing = [k for k in ("LEAN_PATH", "PATH", "LEAN_SYSROOT") if not env.get(k)]
    if missing:
        return _env_failure(
            f"cannot run lake: missing {'/'.join(missing)} in 'lake env' output", wall_s)
    lean_bin = shutil.which("lean", path=env["PATH"])
    if not lean_bin:
        exe = "lean.exe" if os.name == "nt" else "lean"
        fallback = Path(env["LEAN_SYSROOT"]) / "bin" / exe
        if not fallback.is_file():
            return _env_failure(f"cannot run lake: no lean binary in PATH or "
                                f"{fallback}", wall_s)
        lean_bin = str(fallback)
    return LeanContext(str(lean_bin), env, wall_s, cwd=str(repo_root))


def run_lean_direct(path: Path, ctx: LeanContext, timeout_s: int | None = None,
                    repo_root: Path | None = None) -> tuple[int | None, float, str]:
    """Typecheck *path* with the resolved context; same output shape as run_lean."""
    limit = DEFAULT_LEAN_TIMEOUT if timeout_s is None else timeout_s
    cwd = str(repo_root) if repo_root is not None else ctx.cwd
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            [ctx.lean_bin, str(path)],
            cwd=cwd,
            env=ctx.env,
            capture_output=True,
            text=True,
            timeout=limit,
            shell=False,
        )
    except subprocess.TimeoutExpired:
        return None, round(time.monotonic() - t0, 2), f"timed out after {limit} s"
    except OSError as exc:
        return None, round(time.monotonic() - t0, 2), f"cannot run lean: {exc}"
    except Exception as exc:  # a worker must never take down the whole audit
        return None, 0.0, f"cannot run lean: {exc}"
    out = ((proc.stdout or "") + "\n" + (proc.stderr or "")).strip()
    return proc.returncode, round(time.monotonic() - t0, 2), out


def run_lean_many(paths: list[Path], repo_root: Path, ctx: LeanContext,
                  timeout_s: int | None, jobs: int) -> list[tuple[int | None, float, str]]:
    """Run all files in parallel, returning results in **input** order.

    Futures are held in input order and awaited in that same order, so a
    whichever-finishes-first merge can never reorder vacuity or mutants.
    """
    if ctx.error:
        return [(None, 0.0, ctx.error) for _ in paths]
    if not paths:
        return []
    with ThreadPoolExecutor(max_workers=max(1, jobs)) as executor:
        futures = [executor.submit(run_lean_direct, path, ctx, timeout_s, repo_root)
                   for path in paths]
        return [fut.result() for fut in futures]


def audit_jobs_with_source(cfg: dict, n_paths: int) -> tuple[int, str]:
    """Resolve the worker count and its source, highest priority first.

    ``--audit-jobs`` is normalised by cli.py into ``cfg['audit_jobs']`` (the
    PR1 in-memory seam keeps the same top slot).  Next comes the PR1 env var,
    then the explicit ``[audit] jobs`` carried as ``cfg['audit_jobs_design']``
    by ``module_dict()``.  Unset falls back to
    ``min(len(files), cpu_count, 8)``.  Every layer shares the 1..32 range;
    bad values are ConfigError (CLI exit 2), never an audit result.
    """
    value = cfg.get("audit_jobs") if isinstance(cfg, dict) else None
    source = "cli"
    label = "--audit-jobs"
    if value is None:
        value = os.environ.get(AUDIT_JOBS_ENV)
        source, label = "env", AUDIT_JOBS_ENV
    if value is None:
        value = cfg.get("audit_jobs_design") if isinstance(cfg, dict) else None
        source, label = "design.toml", "[audit] jobs"
    if value is None:
        return max(1, min(n_paths, os.cpu_count() or 1, _AUDIT_JOBS_CAP)), "default"
    try:
        jobs = int(value)
    except (TypeError, ValueError) as exc:
        raise ConfigError(f"{label} must be an integer between 1 and "
                          f"{MAX_AUDIT_JOBS}") from exc
    if isinstance(value, bool) or not 1 <= jobs <= MAX_AUDIT_JOBS:
        raise ConfigError(f"{label} must be between 1 and {MAX_AUDIT_JOBS}")
    return jobs, source


def audit_jobs(cfg: dict, n_paths: int) -> int:
    """Worker count for the process backend: 1..32 or ConfigError (exit 2).

    Backwards-compatible wrapper around :func:`audit_jobs_with_source` for the
    PR1 call site and its tests, which only need the number.
    """
    return audit_jobs_with_source(cfg, n_paths)[0]


def _process_result(paths: list[Path], results: list[tuple], vacuity: Path,
                    mutants: list[Path]) -> dict[str, Any]:
    """Shape direct-lean results like the backend report consumed by run()."""
    offset = 0
    vacuity_output = ""
    if paths and paths[0] == vacuity and vacuity.is_file():
        rc, wall_s, output = results[0]
        lean_status, reason = classify_lean(rc, output)
        vacuity_status = _VACUITY_STATUS[lean_status]
        vacuity_ok = None if lean_status in ("timeout", "unknown") else lean_status == "ok"
        vacuity_wall_s, vacuity_reason = wall_s, reason
        # Issue #99: keep the raw diagnostic of a vacuity proof failure so a
        # bv_decide SAT assignment can become a waveform.  Dead mutants are
        # *expected* to fail and must never produce one.
        if lean_status == "fail":
            vacuity_output = output
        offset = 1
    else:
        vacuity_status, vacuity_ok = "FAIL", False
        vacuity_wall_s, vacuity_reason = 0.0, "missing vacuity file"
    records: list[dict[str, Any]] = []
    for path, (rc, wall_s, output) in zip(mutants, results[offset:]):
        status, reason = classify_lean(rc, output)
        killed = None if status in ("timeout", "unknown") else status == "fail"
        records.append({
            "file": path.name,
            "status": status,
            "killed": killed,
            "exit_code": rc,
            "wall_s": wall_s,
            "reason": reason,
            "snippet": output.splitlines()[0] if output else "",
            "author": "independent" if path.name.startswith("indep_") else "implementer",
        })
    shaped: dict[str, Any] = {
        "vacuity_status": vacuity_status,
        "vacuity_ok": vacuity_ok,
        "vacuity_wall_s": vacuity_wall_s,
        "vacuity_reason": vacuity_reason,
        "mutants": records,
    }
    if vacuity_output:  # additive: only a real vacuity proof failure
        shaped["vacuity_output"] = vacuity_output
    return shaped


# ---------------------------------------------------------------------------
# 2+3. Lean backends (legacy ``lake env lean`` / single-process meta program)
# ---------------------------------------------------------------------------

def audit_backend(cfg: dict) -> str:
    """Select the audit backend (default: legacy ``process``).

    Priority: explicit ``audit_backend`` in the cfg dict (A/B tests), the
    ``RTLLINK_AUDIT_BACKEND`` environment variable, then ``[audit] backend`` in
    ``design.toml``.  ``cli.py`` is deliberately left untouched, so the config
    table and the environment variable are the supported switches.
    """
    value = cfg.get("audit_backend")
    if value is None:
        value = os.environ.get(AUDIT_BACKEND_ENV)
    if value is None:
        design = Path(cfg.get("design") or
                      (Path(cfg.get("example_dir") or DEFAULT_EXAMPLE_DIR) / "design.toml"))
        if design.is_file():
            try:
                data = tomllib.loads(design.read_text(encoding="utf-8"))
                table = data.get("audit")
                if isinstance(table, dict):
                    value = table.get("backend")
            except (OSError, UnicodeDecodeError, tomllib.TOMLDecodeError):
                pass
    value = str(value or "process")
    if value not in AUDIT_BACKENDS:
        # A bad backend is a config/argument error (CLI exit 2), never an
        # unresolved Lean result (exit 3) or a proof failure (exit 1).
        raise ConfigError(f"unknown audit backend: {value!r} "
                          f"(expected one of {AUDIT_BACKENDS})")
    return value


def _batch_error(error: str, mutants: list[Path], wall_s: float = 0.0) -> dict[str, Any]:
    """An unresolved backend invocation is not a proof result.

    Every file is reported as ``status="unknown"`` with ``killed=None`` so
    issue #15's ``mutants_evaluated`` denominator excludes them instead of
    treating a tool failure as a dead or surviving mutant.
    """
    return {
        "pass": False,
        "vacuity_status": "UNKNOWN",
        "vacuity_ok": None,
        "vacuity_wall_s": 0.0,
        "vacuity_reason": error,
        "mutants": [{
            "file": p.name,
            "status": "unknown",
            "killed": None,
            "exit_code": None,
            "wall_s": 0.0,
            "reason": error,
            "snippet": "",
            "author": "independent" if p.name.startswith("indep_") else "implementer",
        } for p in mutants],
        "mutants_killed": 0,
        "mutants_total": len(mutants),
        "backend_wall_s": wall_s,
        "backend_error": error,
    }


def run_lean_batch(cfg: dict, vacuity: Path, mutants: list[Path],
                   repo_root: Path) -> dict[str, Any]:
    """Typecheck vacuity + all mutants in a single ``lake exe rtllink-audit``.

    The manifest travels over stdin, so no files are written.  The report uses
    the same keys as the legacy backend; ``backend_error`` is set only when the
    audit itself could not run (never for a genuine type-check failure).
    """
    paths = [Path(p).resolve() for p in mutants]
    vacuity = Path(vacuity).resolve()
    repo_root = Path(repo_root).resolve()
    manifest = {
        "version": 1,
        "root": str(repo_root),
        "vacuity": str(vacuity),
        "mutants": [str(p) for p in paths],
    }
    max_hb = cfg.get("max_heartbeats")
    if isinstance(max_hb, int) and not isinstance(max_hb, bool):
        manifest["options"] = {"maxHeartbeats": max_hb}
    # Issue #15: the batch limit follows the configured per-file Lean timeout
    # instead of a hard-coded 300 s; still allow a minute per file because the
    # Environment is loaded once and shared by all of them.
    timeout_s = cfg.get("lean_timeout_s", DEFAULT_LEAN_TIMEOUT)
    batch_timeout = max(timeout_s, 60 * (len(paths) + 1))
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            ["lake", "exe", "rtllink-audit", "--manifest", "-"],
            input=json.dumps(manifest),
            cwd=str(repo_root),
            env=lean_env(),
            capture_output=True,
            text=True,
            timeout=batch_timeout,
        )
    except subprocess.TimeoutExpired:
        return _batch_error(f"lean-meta backend timed out after {batch_timeout} s", paths,
                            round(time.monotonic() - t0, 2))
    except OSError as exc:
        return _batch_error(f"cannot run lake exe rtllink-audit: {exc}", paths,
                            round(time.monotonic() - t0, 2))
    wall_s = round(time.monotonic() - t0, 2)

    if proc.returncode == 2:
        detail = (proc.stderr or proc.stdout).strip().splitlines()
        return _batch_error(f"lean-meta backend failed (exit 2): "
                            f"{detail[0] if detail else 'no diagnostic'}", paths, wall_s)
    if proc.returncode not in (0, 1):
        return _batch_error(f"lean-meta backend failed (exit {proc.returncode})", paths, wall_s)
    try:
        report = json.loads(proc.stdout)
    except (json.JSONDecodeError, TypeError) as exc:
        return _batch_error(f"lean-meta backend produced invalid JSON: {exc}", paths, wall_s)
    if not isinstance(report, dict) or report.get("version") != 1:
        return _batch_error("lean-meta backend report has unsupported version", paths, wall_s)
    try:
        vac = report["vacuity"]
        lean_mutants = report["mutants"]
        if not isinstance(vac, dict) or not isinstance(lean_mutants, list):
            raise KeyError("vacuity/mutants")
        if len(lean_mutants) != len(paths):
            raise ValueError(f"mutant count mismatch: {len(lean_mutants)} != {len(paths)}")
        records: list[dict[str, Any]] = []
        for path, raw in zip(paths, lean_mutants):
            # The Lean report has no per-file exit code; a type error (killed)
            # maps to the legacy rc=1 and a clean file to rc=0.  Unresolved
            # invocations never reach this branch (see _batch_error).
            status = "fail" if bool(raw["killed"]) else "ok"
            killed = status == "fail"
            records.append({
                "file": path.name,
                "status": status,
                "killed": killed,
                "exit_code": 1 if killed else 0,
                "wall_s": float(raw.get("wall_s", 0.0)),
                "reason": "",
                "snippet": str(raw.get("snippet") or ""),
                "author": "independent" if path.name.startswith("indep_") else "implementer",
            })
        total = len(records)
        killed = sum(1 for m in records if m["killed"] is True)
        if (int(report.get("mutants_total", total)) != total or
                int(report.get("mutants_killed", killed)) != killed):
            raise ValueError("mutant totals disagree with the per-file results")
        vac_status = "ok" if bool(vac.get("ok")) else "fail"
        result: dict[str, Any] = {
            "pass": bool(report.get("pass")),
            "vacuity_status": _VACUITY_STATUS[vac_status],
            "vacuity_ok": vac_status == "ok",
            "vacuity_wall_s": float(vac.get("wall_s", 0.0)),
            "vacuity_reason": "",
            "mutants": records,
            "mutants_killed": killed,
            "mutants_total": total,
            "backend": "lean-meta",
        }
        # Issue #99: the Lean report carries full message text, so a failed
        # vacuity proof can feed the same diagnostic parser as the process
        # backend.  Additive and only on a real FAIL.
        if vac_status == "fail":
            messages = vac.get("messages") or []
            result["vacuity_output"] = "\n".join(
                str(item.get("text") or "") for item in messages
                if isinstance(item, dict))
        result["backend_wall_s"] = wall_s
        for key in ("env_load_wall_s", "total_wall_s"):
            if key in report:
                result[key] = float(report[key])
        return result
    except (KeyError, TypeError, ValueError) as exc:
        return _batch_error(f"lean-meta backend report is inconsistent: {exc}", paths, wall_s)


# ---------------------------------------------------------------------------
# 1. Contract lint
# ---------------------------------------------------------------------------

def lint_contract(contract_path: Path) -> list[str]:
    if not contract_path.is_file():
        return [f"missing contract file: {contract_path}"]
    try:
        contract = json.loads(Path(contract_path).read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
        return [f"cannot read contract {contract_path}: {exc}"]
    if not isinstance(contract, dict):
        return ["contract is not a JSON object"]
    errs = [f"missing key: {k}" for k in REQUIRED_CONTRACT_KEYS if k not in contract]
    if len(str(contract.get("nl_spec", "")).strip()) < 30:
        errs.append("nl_spec too short (< 30 chars)")
    formal = contract.get("formal", {})
    if not isinstance(formal, dict):
        errs.append("formal is not an object")
        return errs
    stmt = str(formal.get("statement", ""))
    thm = str(formal.get("theorem", ""))
    if thm and thm not in stmt:
        errs.append(f"formal.theorem '{thm}' not found in formal.statement")
    for pat in FORBIDDEN_STMT_PATTERNS:
        if re.search(pat, stmt):
            errs.append(f"forbidden vacuous pattern in statement: {pat}")
    return errs


# ---------------------------------------------------------------------------
# 4. Axiom / decide scan
# ---------------------------------------------------------------------------

def strip_lean_comments(text: str) -> str:
    """Remove Lean line and (nested) block comments, preserving newlines.

    String literals are copied verbatim so a ``--`` inside a string cannot
    hide the rest of the line.  The generated model's header mentions
    ``native_decide``/``bv_decide`` in a comment, which must not be counted.
    """
    out: list[str] = []
    i, n = 0, len(text)
    block = 0
    in_string = False
    while i < n:
        ch = text[i]
        if in_string:
            out.append(ch)
            i += 1
            if ch == "\\" and i < n:
                out.append(text[i])
                i += 1
            elif ch == '"':
                in_string = False
            continue
        if block:
            if text.startswith("/-", i):
                block += 1
                out.append("  ")
                i += 2
            elif text.startswith("-/", i):
                block -= 1
                out.append("  ")
                i += 2
            else:
                out.append("\n" if ch == "\n" else " ")
                i += 1
            continue
        if text.startswith("/-", i):
            block = 1
            out.append("  ")
            i += 2
        elif text.startswith("--", i):
            j = text.find("\n", i)
            if j < 0:
                break
            out.append("\n")
            i = j + 1
        else:
            out.append(ch)
            if ch == '"':
                in_string = True
            i += 1
    return "".join(out)


def allowed_axioms(cfg: dict) -> list[str]:
    """cfg override, else the design.toml ``[lean]`` table, else the pin."""
    value = cfg.get("allowed_axioms")
    if value:
        return [str(v) for v in value]
    design = Path(cfg.get("design") or (Path(cfg.get("example_dir") or DEFAULT_EXAMPLE_DIR)
                                        / "design.toml"))
    if design.is_file():
        try:
            data = tomllib.loads(design.read_text(encoding="utf-8"))
            value = data.get("lean", {}).get("allowed_axioms")
            if value:
                return [str(v) for v in value]
        except (OSError, UnicodeDecodeError, tomllib.TOMLDecodeError):
            pass
    return list(DEFAULT_ALLOWED_AXIOMS)


def scan_axioms(cfg: dict) -> dict[str, Any]:
    """Scan the generated model and the link file for axioms and decide tactics."""
    model = Path(cfg.get("model") or DEFAULT_MODEL)
    link = Path(cfg.get("link") or model.parent.parent / "PrimFifoLink.lean")
    allowed = allowed_axioms(cfg)
    # M3: when the design selects the bv_decide backend, the generated LRAT
    # verification axioms are part of that backend's trust story, not custom
    # axioms introduced by rtllink.  Report them, but do not fail the audit.
    bv_allowed = cfg.get("backend") == "bv_decide"
    paths = [model, link]
    declared: set[str] = set()
    native = False
    bv = False
    missing: list[str] = []
    for path in paths:
        if not path.is_file():
            missing.append(str(path))
            continue
        try:
            code = strip_lean_comments(path.read_text(encoding="utf-8"))
        except (OSError, UnicodeDecodeError):
            missing.append(str(path))
            continue
        declared.update(m.group(1) for m in re.finditer(
            r"\baxiom\s+([A-Za-z_][A-Za-z0-9_'.]*)", code))
        native |= bool(re.search(r"\bnative_decide\b", code))
        bv |= bool(re.search(r"\bbv_decide\b", code))
    custom = sorted(name for name in declared if name not in allowed)
    # A bare `axiom` without a parsable name is still a custom axiom.
    if any(path.is_file() for path in paths) and not declared and re.search(
            r"\baxiom\b", "".join(
                strip_lean_comments(p.read_text(encoding="utf-8"))
                for p in paths if p.is_file())):
        custom.append("axiom (unnamed)")
    return {
        "ok": not custom and not native and not (bv and not bv_allowed) and not missing,
        "custom_axioms": custom,
        "native_decide": native,
        "bv_decide": bv,
        "bv_decide_allowed": bv_allowed,
        "allowed_axioms": allowed,
        "axioms_seen": sorted(declared),
        "files": [str(p) for p in paths],
        "missing_files": missing,
    }


# ---------------------------------------------------------------------------
# 5. Audit run
# ---------------------------------------------------------------------------

def run(cfg: dict, *, crosscheck_result: dict | None = None) -> dict[str, Any]:
    """Run all audit stages and return a JSON-serialisable report.

    An unresolved Lean result (timeout, signal death, tool failure) is kept
    distinct from a proof failure.  The aggregate ``status`` follows
    FAIL > TIMEOUT > UNKNOWN > PASS, so a real counterexample is never hidden
    behind an unrelated timeout.
    """
    repo_root = Path(cfg.get("repo_root") or ROOT)
    example_dir = Path(cfg.get("example_dir") or DEFAULT_EXAMPLE_DIR)
    contract_path = Path(cfg.get("contract") or example_dir / "contract.json")
    vacuity_path = Path(cfg.get("vacuity") or example_dir / "audit" / "vacuity.lean")
    mutants_dir = Path(cfg.get("mutants_dir") or example_dir / "audit" / "mutants")
    timeout_s = cfg.get("lean_timeout_s", DEFAULT_LEAN_TIMEOUT)
    timeout_source = cfg.get("lean_timeout_source", "default")

    # 1. Contract lint
    contract_errors = lint_contract(contract_path)

    # 2+3. Vacuity witness + mutants.  The lean-meta backend invokes a single
    # ``lake exe rtllink-audit`` that loads the Environment once.  The default
    # process backend resolves ``lake env`` once, then typechecks every file
    # directly and in parallel (issue #4).  Only the *retrieval* changes here:
    # the tri-state / denominator / status-priority aggregation below is #15
    # and is deliberately untouched.  A bad backend or jobs setting raises
    # ConfigError here and reaches the CLI's config error handler (exit 2).
    backend = audit_backend(cfg)
    limit = cfg.get("max_mutants", 64)
    if isinstance(limit, bool) or not isinstance(limit, int) or limit <= 0:
        raise ConfigError("max_mutants must be a positive integer")
    on_disk = sorted(mutants_dir.glob("*.lean")) if mutants_dir.is_dir() else []
    mutants_total_on_disk = len(on_disk)
    mutants_capped = mutants_total_on_disk > limit
    if mutants_capped:
        # Round-robin by author so a lexicographic run of `indep_*` mutants
        # cannot crowd out every implementer mutant.  Non-capped designs keep
        # the historical sorted() order byte-for-byte.
        implementer = [p for p in on_disk if not p.name.startswith("indep_")]
        independent = [p for p in on_disk if p.name.startswith("indep_")]
        interleaved: list[Path] = []
        for pair in zip(implementer, independent):
            interleaved.extend(pair)
        interleaved.extend(implementer[len(independent):])
        interleaved.extend(independent[len(implementer):])
        mutant_paths = interleaved[:limit]
    else:
        mutant_paths = on_disk
    backend_result = None
    jobs: int | None = None
    jobs_source: str | None = None
    if backend == "lean-meta":
        backend_result = run_lean_batch(cfg, vacuity_path, mutant_paths, repo_root)
    else:
        has_vacuity = vacuity_path.is_file()
        jobs, jobs_source = audit_jobs_with_source(
            cfg, len(mutant_paths) + int(has_vacuity))
        ctx = resolve_lean_env(repo_root, timeout_s)
        if ctx.error:
            # An unresolved tool is not a proof result: every file is UNKNOWN,
            # killed=None, denominator zero -> exit 3 (issue #15).  No silent
            # per-file ``lake env lean`` fallback.
            backend_result = _batch_error(ctx.error, mutant_paths, ctx.wall_s)
        else:
            paths = ([vacuity_path] if has_vacuity else []) + mutant_paths
            results = run_lean_many(paths, repo_root, ctx, timeout_s, jobs)
            backend_result = _process_result(paths, results, vacuity_path, mutant_paths)

    if backend_result is not None:
        vacuity_status = backend_result["vacuity_status"]
        vacuity_ok = backend_result["vacuity_ok"]
        vacuity_wall_s = backend_result["vacuity_wall_s"]
        vacuity_reason = backend_result["vacuity_reason"]
        mutants = backend_result["mutants"]
    mutants_total = len(mutants)
    mutants_killed = sum(1 for m in mutants if m["killed"] is True)
    mutants_survived = sum(1 for m in mutants if m["killed"] is False)
    mutants_unknown = sum(1 for m in mutants if m["status"] in ("timeout", "unknown"))
    mutants_evaluated = mutants_killed + mutants_survived  # kill-rate denominator
    mutants_kill_rate = (round(mutants_killed / mutants_evaluated, 4)
                         if mutants_evaluated else None)
    # null when anything was undecided: "not proven bad" is not "good".
    mutants_ok = None if mutants_unknown else (
        mutants_total > 0 and mutants_evaluated == mutants_total
        and mutants_killed == mutants_total)

    # 4. Axioms / decide scan
    axioms = scan_axioms(cfg)

    # 5. Independent cross-check.  An explicit SKIP marker (status == "SKIP"
    #    or skipped is True) means the caller skipped crosscheck entirely:
    #    never re-run it here.  Only the legacy "pass is None" shape without a
    #    SKIP marker still counts as "not run" and is re-run for compatibility.
    cc = crosscheck_result
    if cc is None:
        cc = crosscheck_mod.run(cfg)  # standalone audit: unchanged
    elif cc.get("status") == "SKIP" or cc.get("skipped") is True:
        pass
    elif cc.get("pass") is None:
        cc = crosscheck_mod.run(cfg)
    cc = dict(cc)
    crosscheck_skipped = cc.get("status") == "SKIP" or cc.get("skipped") is True
    if not crosscheck_skipped:
        cc.setdefault("ran", True)
        cc.setdefault("excluded_from_pass", False)
    else:
        cc["ran"] = False
        cc["excluded_from_pass"] = True
    # Issue #91: an unresolved crosscheck (signal death / timeout in the Lean
    # probe) is not a false proof.  Keep FAIL for real mismatches and propagate
    # the shared TIMEOUT / UNKNOWN vocabulary instead of masking it as FAIL.
    crosscheck_status = cc.get("status")
    crosscheck_unresolved = crosscheck_status in report_mod.UNRESOLVED
    crosscheck_ok = cc.get("pass") is True and not crosscheck_unresolved

    timeout_count = sum(1 for m in mutants if m["status"] == "timeout")
    if (contract_errors or vacuity_status == "FAIL" or mutants_ok is False
            or mutants_survived
            or (not crosscheck_skipped and not crosscheck_ok
                and not crosscheck_unresolved)
            or not axioms["ok"]):
        status = report_mod.FAIL
    elif (crosscheck_status == report_mod.TIMEOUT
          or vacuity_status == "TIMEOUT" or timeout_count):
        status = report_mod.TIMEOUT
    elif (crosscheck_unresolved or vacuity_status == "UNKNOWN"
          or mutants_unknown):
        status = report_mod.UNKNOWN
    else:
        status = report_mod.PASS

    if mutants_unknown:
        label = "TIMEOUT" if timeout_count else "UNKNOWN"
        unresolved = f" (+{mutants_unknown} {label}; limit={timeout_s}s)"
    else:
        unresolved = ""
    message = (f"audit {status}: vacuity={vacuity_status}, "
               f"mutants={mutants_killed}/{mutants_evaluated} killed{unresolved}")
    if crosscheck_skipped:
        message += (f"; crosscheck=SKIP ({cc.get('message', 'skipped')}; "
                    "excluded from PASS)")
    elif crosscheck_unresolved:
        message += f"; crosscheck={crosscheck_status}"
    if mutants_capped:
        # The kill-rate denominator is no longer every mutant on disk: make
        # the scope reduction explicit so a cap cannot be a sign-off shortcut.
        message += (f"; mutants capped {limit}/{mutants_total_on_disk} "
                    "(scope-reduced)")
    if status == report_mod.TIMEOUT:
        reason = f"lean timeout (limit={timeout_s}s, source={timeout_source})"
    elif status == report_mod.UNKNOWN:
        reason = f"unresolved lean result (source={timeout_source})"
    else:
        reason = ""

    # Issue #99: a failed vacuity proof that carries a bv_decide SAT
    # assignment gets a reviewable waveform.  A FAIL without an assignment
    # (or an UNKNOWN/TIMEOUT result) keeps its status and leaves no VCD.
    bv_vcd_keys = ("counterexample_vcd", "vcd", "vcd_sha256", "sat_model",
                   "counterexample_extraction", "sources")
    vacuity_output = ""
    if backend_result is not None:
        vacuity_output = backend_result.get("vacuity_output") or ""
    if (vacuity_status == report_mod.FAIL
            and bvcex_mod.has_failure(vacuity_output)):
        witness: dict[str, Any] = {"status": report_mod.FAIL, "failures": []}
        bvcex_mod.attach(cfg, witness, lean_output=vacuity_output,
                         step="audit", theorem=str(vacuity_path))
    else:
        witness = {}
    result: dict[str, Any] = {
        "pass": status == report_mod.PASS,
        "status": status,
        "message": message,
        "reason": reason,
        "timeout_s": timeout_s,
        "timeout_source": timeout_source,
        "contract_errors": contract_errors,
        "vacuity_status": vacuity_status,
        "vacuity_ok": vacuity_ok,
        "vacuity_wall_s": vacuity_wall_s,
        "vacuity_reason": vacuity_reason,
        "mutants": mutants,
        "mutants_killed": mutants_killed,
        "mutants_survived": mutants_survived,
        "mutants_total": mutants_total,
        "mutants_evaluated": mutants_evaluated,
        "mutants_unknown": mutants_unknown,
        "mutants_kill_rate": mutants_kill_rate,
        "mutants_ok": mutants_ok,
        "crosscheck": cc,
        "crosscheck_status": crosscheck_status,
        "axioms": axioms,
        "timestamp": dt.datetime.now().astimezone().isoformat(timespec="seconds"),
    }
    for key in bv_vcd_keys:  # additive, only when a witness was extracted
        if key in witness:
            result[key] = witness[key]
    # Record only the backend that was actually used.  Invalid values never
    # reach a report: audit_backend() raises ConfigError (CLI exit 2).
    if mutants_capped:
        # Only a cap adds these keys: default runs stay byte-identical.
        result["mutants_total_on_disk"] = mutants_total_on_disk
        result["mutants_limit"] = limit
        result["mutants_capped"] = True
    result["backend"] = backend
    if backend == "lean-meta":
        for key in ("backend_error", "backend_wall_s", "env_load_wall_s", "total_wall_s"):
            if key in backend_result:
                result[key] = backend_result[key]
    else:
        # Additive-only: record the parallelism actually used, with the same
        # source vocabulary as timeout_source.  lean-meta has no workers.
        result["audit_jobs"] = jobs
        result["audit_jobs_source"] = jobs_source
    return result


def main(cfg_path: Path) -> int:
    """Standalone entry point: load a simple JSON cfg file and print the report."""
    cfg_path = Path(cfg_path).resolve()
    raw = json.loads(cfg_path.read_text(encoding="utf-8"))
    cfg: dict[str, Any] = {}
    for key, value in raw.items():
        if key in _PATH_KEYS and isinstance(value, str):
            p = Path(value)
            if not p.is_absolute() and (cfg_path.parent / p).exists():
                p = cfg_path.parent / p
            cfg[key] = p
        else:
            cfg[key] = value
    cfg.setdefault("repo_root", ROOT)
    cfg.setdefault("example_dir", cfg_path.parent)
    try:
        result = run(cfg)
    except ConfigError as exc:
        print(f"config error: {exc}", file=sys.stderr)
        return 2
    print(json.dumps(result, indent=2, ensure_ascii=False))
    if result["status"] in (report_mod.TIMEOUT, report_mod.UNKNOWN):
        return 3  # unresolved: never report success as "all proofs completed"
    return 0 if result["pass"] else 1


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description="Run the prim_fifo_sync adversarial audit")
    ap.add_argument("cfg", nargs="?", type=Path, help="simple JSON config file")
    args = ap.parse_args()
    if args.cfg is None:
        ap.error("a JSON config file is required")
    sys.exit(main(args.cfg))
