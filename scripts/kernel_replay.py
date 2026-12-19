#!/usr/bin/env python3
"""Standalone Lean proof replay transcript generator (issue #187).

Runs one checked-in standalone proof file with the pinned Lean executable and
records a deterministic JSON transcript: toolchain, Lean version, resolved
binary path/SHA-256, honest kernel-variant label, repo-relative proof path and
SHA-256, argv, exit code, normalized stdout/stderr (text + SHA-256 + bytes)
and explicit non-claims.

The transcript is a *recorded measurement* of a checker run.  It does not
claim that the Lean kernel or the logic is correct, does not integrate an
external verified kernel, and does not replace ``#print axioms`` whitelist
checks or manifest verification (stage 2 does not re-execute this tool).

Usage:
    python3 scripts/kernel_replay.py PROOF [--root PATH] [--lean BIN]
        [--output PATH] [--timeout SECONDS] [--json]
"""
from __future__ import annotations

import argparse
import json
import sys
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import checker as checker_mod  # noqa: E402


def _toolchain(root: Path) -> str:
    try:
        text = (root / "lean-toolchain").read_text(encoding="utf-8").strip()
    except (OSError, UnicodeDecodeError):
        text = ""
    return text or "unknown"


def _resolve_proof(proof: str | Path, root: Path) -> tuple[Path, str]:
    raw = Path(proof)
    if raw.is_absolute():
        resolved = raw.resolve()
    else:
        resolved = (root / raw).resolve()
        if not resolved.is_file() and (Path.cwd() / raw).is_file():
            resolved = (Path.cwd() / raw).resolve()
    try:
        relative = resolved.relative_to(root).as_posix()
    except ValueError as exc:
        raise ValueError(
            f"proof must be inside the repository root {root}: {proof}") from exc
    if not resolved.is_file():
        raise ValueError(f"proof file not found: {proof}")
    return resolved, relative


def build_transcript(proof: str | Path, *, root: str | Path = ROOT,
                     lean_executable: str | None = None,
                     timeout: float = 300.0) -> dict[str, Any]:
    """Replay *proof* with Lean and return the transcript document."""
    root_path = Path(root).resolve()
    proof_path, proof_rel = _resolve_proof(proof, root_path)
    proof_sha = checker_mod.file_sha256(proof_path)
    if proof_sha is None:
        raise OSError(f"cannot read proof file: {proof_path}")
    identity = checker_mod.lean_identity(root_path,
                                         lean_executable=lean_executable)
    command = [str(lean_executable) if lean_executable else "lean", proof_rel]
    transcript: dict[str, Any] = {
        "schema_version": checker_mod.REPLAY_SCHEMA_VERSION,
        "kind": checker_mod.REPLAY_KIND,
        "toolchain": _toolchain(root_path),
        "lean_version": identity["version"],
        "binary_path": identity["binary_path"],
        "binary_sha256": identity["binary_sha256"],
        "kernel_variant": identity["kernel_variant"],
        "proof": {"path": proof_rel, "sha256": proof_sha},
        "command": command,
        "exit_code": None,
        "stdout": checker_mod.output_record(b""),
        "stderr": checker_mod.output_record(b""),
        "non_claims": list(checker_mod.REPLAY_NON_CLAIMS),
    }
    try:
        proc = checker_mod.subprocess.run(
            command, cwd=str(root_path), capture_output=True, timeout=timeout)
    except (OSError, checker_mod.subprocess.SubprocessError) as exc:
        transcript["error"] = f"lean execution failed: {type(exc).__name__}: {exc}"
        transcript["kernel_variant"] = (
            checker_mod.LEAN_UNKNOWN_VARIANT
            if identity["kernel_variant"] == checker_mod.LEAN_UNKNOWN_VARIANT
            else identity["kernel_variant"])
        return transcript
    code = getattr(proc, "returncode", None)
    transcript["exit_code"] = code if isinstance(code, int) else None
    transcript["stdout"] = checker_mod.output_record(getattr(proc, "stdout", b""))
    transcript["stderr"] = checker_mod.output_record(getattr(proc, "stderr", b""))
    return transcript


def _write_output(path: str | Path, document: dict[str, Any]) -> None:
    target = Path(path)
    target.parent.mkdir(parents=True, exist_ok=True)
    target.write_text(
        json.dumps(document, indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Replay a standalone Lean proof and emit a JSON transcript")
    parser.add_argument("proof", help="repo-relative standalone .lean proof")
    parser.add_argument("--root", default=str(ROOT),
                        help="repository root (default: this checkout)")
    parser.add_argument("--lean", dest="lean", default=None,
                        help="Lean executable (default: resolved 'lean' on PATH)")
    parser.add_argument("--output", default=None,
                        help="write transcript JSON to this path")
    parser.add_argument("--timeout", type=float, default=300.0,
                        help="Lean replay timeout in seconds (default: 300)")
    parser.add_argument("--json", action="store_true",
                        help="print transcript JSON even when --output is given")
    args = parser.parse_args(argv)
    try:
        transcript = build_transcript(
            args.proof, root=args.root, lean_executable=args.lean,
            timeout=args.timeout)
    except (OSError, ValueError) as exc:
        print(f"error: {exc}", file=sys.stderr)
        return 2
    text = json.dumps(transcript, indent=2, ensure_ascii=False)
    if args.output:
        try:
            _write_output(args.output, transcript)
        except OSError as exc:
            print(f"error: cannot write transcript: {exc}", file=sys.stderr)
            return 2
        if args.json:
            print(text)
        else:
            print(f"wrote {args.output}")
    else:
        print(text)
    exit_code = transcript.get("exit_code")
    if exit_code is None:
        return 2
    if exit_code == 0:
        return 0
    return exit_code if 0 < exit_code <= 255 else 1


if __name__ == "__main__":
    raise SystemExit(main())
