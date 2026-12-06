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
import subprocess
import sys
import time
try:
    import tomllib
except ModuleNotFoundError:  # Python < 3.11
    from . import _toml as tomllib
from pathlib import Path
from typing import Any

from . import crosscheck as crosscheck_mod
from . import report as report_mod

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

    # 2. Vacuity witness (must typecheck)
    if vacuity_path.is_file():
        vacuity_rc, vacuity_wall_s, vacuity_output = run_lean(
            vacuity_path, repo_root, timeout_s)
        lean_status, vacuity_reason = classify_lean(vacuity_rc, vacuity_output)
        vacuity_status = _VACUITY_STATUS[lean_status]
        # tri-state: None means "we could not decide", not "false".
        vacuity_ok = None if lean_status in ("timeout", "unknown") else lean_status == "ok"
    else:
        vacuity_rc, vacuity_wall_s = None, 0.0
        vacuity_status, vacuity_reason, vacuity_ok = "FAIL", "missing vacuity file", False

    # 3. Mutants (each MUST FAIL typecheck)
    mutants: list[dict[str, Any]] = []
    if mutants_dir.is_dir():
        for mpath in sorted(mutants_dir.glob("*.lean")):
            rc, wall_s, output = run_lean(mpath, repo_root, timeout_s)
            status, reason = classify_lean(rc, output)
            killed = None if status in ("timeout", "unknown") else status == "fail"
            mutants.append({
                "file": mpath.name,
                "status": status,
                "killed": killed,
                "exit_code": rc,
                "wall_s": wall_s,
                "reason": reason,
                "snippet": output.splitlines()[0] if output else "",
                "author": "independent" if mpath.name.startswith("indep_") else "implementer",
            })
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

    # 5. Independent cross-check (passed in, or run here).  A result with
    #    pass=None (e.g. --skip-crosscheck upstream) counts as not run.
    cc = crosscheck_result
    if cc is None or cc.get("pass") is None:
        cc = crosscheck_mod.run(cfg)
    cc = dict(cc)
    cc.setdefault("ran", True)
    crosscheck_ok = cc.get("pass") is True

    timeout_count = sum(1 for m in mutants if m["status"] == "timeout")
    if (contract_errors or vacuity_status == "FAIL" or mutants_ok is False
            or mutants_survived or not crosscheck_ok or not axioms["ok"]):
        status = report_mod.FAIL
    elif vacuity_status == "TIMEOUT" or timeout_count:
        status = report_mod.TIMEOUT
    elif vacuity_status == "UNKNOWN" or mutants_unknown:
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
    if status == report_mod.TIMEOUT:
        reason = f"lean timeout (limit={timeout_s}s, source={timeout_source})"
    elif status == report_mod.UNKNOWN:
        reason = f"unresolved lean result (source={timeout_source})"
    else:
        reason = ""

    return {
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
        "axioms": axioms,
        "timestamp": dt.datetime.now().astimezone().isoformat(timespec="seconds"),
    }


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
    result = run(cfg)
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
