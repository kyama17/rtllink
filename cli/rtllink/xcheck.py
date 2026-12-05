"""Stateful X-Optimism check (M2 placeholder).

M0 ships the 4-value / Stateful X definitions as ``RTLLink.XVal`` stubs and
keeps ``xcheck.enabled = false`` in every design.toml.  The CLI reports SKIP
for this step; enabling it in M0 is a configuration error rather than a
silent pass.
"""

from __future__ import annotations

from typing import Any


def run(cfg: dict[str, Any]) -> dict[str, Any]:
    """Return a SKIP result; M2 replaces this with the real checker + VCD."""
    return {
        "ok": True,
        "pass": None,
        "enabled": bool(cfg.get("xcheck_enabled", False)),
        "status": "SKIP",
        "checks": 0,
        "vcd": None,
        "message": "Stateful X backend is planned for M2",
    }
