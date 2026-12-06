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

ROOT = Path(__file__).resolve().parents[2]
DEFAULT_EXAMPLE_DIR = ROOT / "examples" / "prim_fifo_sync"
DEFAULT_MODEL = ROOT / "lean" / "RTLLink" / "Spec" / "Gen" / "PrimFifoD2.lean"
DEFAULT_LINK = ROOT / "lean" / "RTLLink" / "Spec" / "PrimFifoLink.lean"

REQUIRED_CONTRACT_KEYS = ["task_id", "title", "nl_spec", "formal", "acceptance", "budget"]
FORBIDDEN_STMT_PATTERNS = [
    r"\bTrue\b", r"\bFalse\b", r"\bsorry\b", r"\badmit\b", r"\bby\s+trivial\b",
]
DEFAULT_ALLOWED_AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
LEAN_TIMEOUT = 300  # seconds per invocation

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


def run_lean(path: Path, repo_root: Path) -> tuple[int | None, float, str]:
    """Typecheck *path*; return (returncode or None, wall seconds, output).

    A missing ``lake`` or a timeout is reported as ``None`` so it cannot be
    mistaken for a successfully killed mutant.
    """
    t0 = time.monotonic()
    try:
        proc = subprocess.run(
            ["lake", "env", "lean", str(path)],
            cwd=str(repo_root),
            env=lean_env(),
            capture_output=True,
            text=True,
            timeout=LEAN_TIMEOUT,
        )
    except subprocess.TimeoutExpired:
        return None, round(time.monotonic() - t0, 2), f"timed out after {LEAN_TIMEOUT} s"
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
    """Run all audit stages and return a JSON-serialisable report."""
    repo_root = Path(cfg.get("repo_root") or ROOT)
    example_dir = Path(cfg.get("example_dir") or DEFAULT_EXAMPLE_DIR)
    contract_path = Path(cfg.get("contract") or example_dir / "contract.json")
    vacuity_path = Path(cfg.get("vacuity") or example_dir / "audit" / "vacuity.lean")
    mutants_dir = Path(cfg.get("mutants_dir") or example_dir / "audit" / "mutants")

    # 1. Contract lint
    contract_errors = lint_contract(contract_path)

    # 2. Vacuity witness (must typecheck)
    if vacuity_path.is_file():
        vacuity_rc, vacuity_wall_s, _ = run_lean(vacuity_path, repo_root)
        vacuity_ok = vacuity_rc == 0
    else:
        vacuity_rc, vacuity_wall_s, vacuity_ok = None, 0.0, False

    # 3. Mutants (each MUST FAIL typecheck)
    mutants: list[dict[str, Any]] = []
    if mutants_dir.is_dir():
        for mpath in sorted(mutants_dir.glob("*.lean")):
            rc, wall_s, output = run_lean(mpath, repo_root)
            killed = rc is not None and rc != 0
            mutants.append({
                "file": mpath.name,
                "killed": killed,
                "exit_code": rc,
                "wall_s": wall_s,
                "snippet": output.splitlines()[0] if output else "",
                "author": "independent" if mpath.name.startswith("indep_") else "implementer",
            })
    mutants_total = len(mutants)
    mutants_killed = sum(1 for m in mutants if m["killed"])
    mutants_ok = mutants_total > 0 and mutants_killed == mutants_total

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

    overall = (not contract_errors and vacuity_ok and mutants_ok
               and crosscheck_ok and axioms["ok"])
    return {
        "pass": bool(overall),
        "contract_errors": contract_errors,
        "vacuity_ok": vacuity_ok,
        "vacuity_wall_s": vacuity_wall_s,
        "mutants": mutants,
        "mutants_killed": mutants_killed,
        "mutants_total": mutants_total,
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
    return 0 if result["pass"] else 1


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description="Run the prim_fifo_sync adversarial audit")
    ap.add_argument("cfg", nargs="?", type=Path, help="simple JSON config file")
    args = ap.parse_args()
    if args.cfg is None:
        ap.error("a JSON config file is required")
    sys.exit(main(args.cfg))
