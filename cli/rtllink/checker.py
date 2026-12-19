"""Checker identity and standalone replay-transcript helpers (issue #187).

This module records *who* checked a proof and *what* a standalone replay run
emitted.  Nothing here proves that a Lean kernel, a compiler/runtime or the
Lean logic is correct: ``kernel_variant`` is a descriptive execution label
(``"lean-standard"`` or ``"unknown"``), never a verified-kernel claim.

All subprocess calls fail closed to honest ``None`` / ``"unknown"`` values on
missing binaries, timeouts or OS errors so manifest generation and unit tests
are deterministic even when Lean is not installed.
"""

from __future__ import annotations

import hashlib
import os
import shutil
import subprocess
from pathlib import Path
from typing import Any

LEAN_STANDARD_VARIANT = "lean-standard"
LEAN_UNKNOWN_VARIANT = "unknown"
REPLAY_SCHEMA_VERSION = 1
REPLAY_KIND = "rtllink.kernel-replay"
REPLAY_TOOL = "scripts/kernel_replay.py"
IDENTITY_COMMAND = "lean --version"

REPLAY_NON_CLAIMS = [
    (
        "The transcript records that the pinned toolchain's Lean checker "
        "accepted the proof file; it is not a proof of the Lean kernel's "
        "correctness or of the logical system's consistency or soundness."
    ),
    (
        "#print axioms output is a dependency record, not a consistency "
        "proof; this tool does not replace the axiom whitelist gate and does "
        "not establish a new theorem beyond the recorded proof file."
    ),
    (
        "kernel_variant labels standard Lean execution descriptively and is "
        "not a verified or independent kernel claim; external verified "
        "kernels (e.g. Rocq4All) are not integrated and no TCB reduction is "
        "claimed."
    ),
    (
        "Proof bytes, generated models, emitters and the toolchain remain "
        "trusted inputs; the replay is a recorded measurement that "
        "verify-signoff stage 2 does not re-execute or re-derive."
    ),
]


def bytes_sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def _to_text(value: bytes | str | None) -> str:
    if value is None:
        return ""
    if isinstance(value, bytes):
        return value.decode("utf-8", errors="replace")
    return str(value)


def normalize_output(raw: bytes | str | None) -> str:
    """Canonical text form: LF newlines, no trailing spaces, no final blank lines."""
    text = _to_text(raw).replace("\r\n", "\n").replace("\r", "\n")
    lines = [line.rstrip(" \t") for line in text.split("\n")]
    while lines and not lines[-1]:
        lines.pop()
    return "\n".join(lines)


def output_record(raw: bytes | str | None) -> dict[str, Any]:
    normalized = normalize_output(raw)
    encoded = normalized.encode("utf-8")
    return {
        "normalized": normalized,
        "sha256": bytes_sha256(encoded),
        "bytes": len(encoded),
    }


def _first_line(raw: bytes | str | None) -> str:
    text = _to_text(raw).strip()
    if not text:
        return ""
    return " ".join(text.splitlines()[0].split())


def file_sha256(path: str | Path) -> str | None:
    try:
        return bytes_sha256(Path(path).read_bytes())
    except OSError:
        return None


def _file_sha256(path: str | Path) -> str | None:
    return file_sha256(path)


def _run(command: list[str], root: Path, *, timeout: float = 5) -> Any:
    try:
        return subprocess.run(command, cwd=str(root), capture_output=True,
                              timeout=timeout)
    except (OSError, subprocess.SubprocessError):
        return None


def _find_lean(lean_executable: str | None) -> str | None:
    if lean_executable:
        candidate = str(lean_executable)
        if os.sep in candidate or (os.altsep and os.altsep in candidate):
            return candidate if Path(candidate).is_file() else None
        return shutil.which(candidate)
    return shutil.which("lean")


def lean_identity(root: Path, *, lean_executable: str | None = None,
                  version: str | None = None,
                  timeout: float = 5) -> dict[str, Any]:
    """Resolve the Lean executable path and record its SHA-256 honestly.

    Resolution starts from the PATH lookup (or an explicit executable) and
    asks the Lean driver for its installation prefix via ``lean --print-prefix``
    so an elan proxy resolves to the toolchain's real ``bin/lean``.  If any
    step fails, fields are ``None`` / ``"unknown"`` -- never fabricated.
    """
    base = _find_lean(lean_executable)
    if base is None:
        return {
            "binary_path": None,
            "binary_sha256": None,
            "resolution": "unresolved",
            "version": version if version is not None else "unknown",
            "kernel_variant": LEAN_UNKNOWN_VARIANT,
            "identity_command": IDENTITY_COMMAND,
        }
    resolved = base
    resolution = "which"
    prefix_proc = _run([base, "--print-prefix"], root, timeout=timeout)
    if prefix_proc is not None and getattr(prefix_proc, "returncode", 1) == 0:
        prefix = _first_line(getattr(prefix_proc, "stdout", b""))
        if prefix:
            candidate = Path(prefix) / "bin" / "lean"
            try:
                if candidate.is_file():
                    resolved = str(candidate)
                    resolution = "lean --print-prefix"
            except OSError:
                pass
    resolved_version = version
    if resolved_version is None:
        version_proc = _run([base, "--version"], root, timeout=timeout)
        if version_proc is not None and getattr(version_proc, "returncode", 1) == 0:
            resolved_version = _first_line(getattr(version_proc, "stdout", b""))
        if not resolved_version:
            resolved_version = "unknown"
    binary_sha = _file_sha256(resolved)
    variant = (LEAN_STANDARD_VARIANT if resolved_version != "unknown"
               else LEAN_UNKNOWN_VARIANT)
    return {
        "binary_path": resolved,
        "binary_sha256": binary_sha,
        "resolution": resolution,
        "version": resolved_version,
        "kernel_variant": variant,
        "identity_command": IDENTITY_COMMAND,
    }


def replay_manifest_fields() -> dict[str, Any]:
    """Additive stage-2-non-reverified replay pointer for body.tools.lean."""
    return {
        "tool": REPLAY_TOOL,
        "schema_version": REPLAY_SCHEMA_VERSION,
        "kind": REPLAY_KIND,
        "command": (
            f"python3 {REPLAY_TOOL} <proof-path> "
            "--output <transcript.json>"
        ),
        "scope": (
            "recorded measurement; verify-signoff stage 2 does not "
            "re-execute or re-derive this field"
        ),
    }
