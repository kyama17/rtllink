"""Environment checks and the (M1) Yosys driver.

M0 never invokes Yosys: it consumes a pinned JSON image whose SHA-256 and
cell census are validated by ``emit_lean``.  ``doctor`` therefore treats
yosys / yosys-slang / iverilog / verilator as optional and reports them as
SKIP when the pinned image is available.
"""

from __future__ import annotations

import os
import shutil
import subprocess
from dataclasses import dataclass
from pathlib import Path
from typing import Any

CORE_TOOLS = ("python3", "lake")
OPTIONAL_TOOLS = ("yosys", "yosys-slang", "iverilog", "verilator")


@dataclass
class Tool:
    name: str
    found: bool
    version: str
    required: bool

    def as_dict(self) -> dict[str, Any]:
        return {"name": self.name, "found": self.found, "version": self.version,
                "required": self.required}


def _probe(name: str) -> tuple[bool, str]:
    executable = shutil.which(name)
    if executable is None:
        return False, ""
    try:
        proc = subprocess.run(
            [executable, "--version"] if name != "python3" else [executable, "--version"],
            capture_output=True, text=True, timeout=20,
        )
        version = (proc.stdout or proc.stderr).strip().splitlines()[0] if (
            proc.stdout or proc.stderr
        ) else ""
    except (OSError, subprocess.SubprocessError):
        version = ""
    return True, version[:160]


def lean_available() -> bool:
    """Lean is reached through ``lake env lean``; check that it responds."""
    env = os.environ.copy()
    elan_bin = str(Path.home() / ".elan" / "bin")
    if elan_bin not in env.get("PATH", ""):
        env["PATH"] = f"{elan_bin}:{env.get('PATH', '')}"
    try:
        proc = subprocess.run(
            ["lake", "env", "lean", "--version"],
            capture_output=True, text=True, timeout=60, env=env,
        )
        return proc.returncode == 0
    except (OSError, subprocess.SubprocessError):
        return False


def doctor(cfg: Any | None = None) -> dict[str, Any]:
    """Check the toolchain and report whether the M0 pipeline can run."""
    tools: list[Tool] = []
    for name in CORE_TOOLS:
        found, version = _probe(name)
        tools.append(Tool(name, found, version, required=True))
    tools.append(Tool("lean (via lake env)", lean_available(), "4.36", required=True))
    for name in OPTIONAL_TOOLS:
        found, version = _probe(name)
        tools.append(Tool(name, found, version, required=False))

    pinned = bool(cfg is not None and getattr(cfg, "netlist_image", None)
                  and Path(cfg.netlist_image).is_file())
    missing_core = [t.name for t in tools if t.required and not t.found]
    missing_optional = [t.name for t in tools if not t.required and not t.found]
    notes = [
        "M0 consumes the pinned JSON image; yosys/iverilog are not required.",
        f"pinned netlist image: {'present' if pinned else 'MISSING'}",
    ]
    if missing_optional:
        notes.append("unavailable optional tools (SKIP): " + ", ".join(missing_optional))
    if "yosys" in missing_optional and not pinned:
        notes.append("without yosys and without a pinned image, `gen` cannot run")
    return {
        "ok": not missing_core and pinned if cfg is not None else not missing_core,
        "tools": [t.as_dict() for t in tools],
        "missing_core": missing_core,
        "missing_optional": missing_optional,
        "notes": notes,
    }


def synthesize(cfg: Any, out_path: Path) -> dict[str, Any]:
    """M1 only: run Yosys with the design's elaboration parameters.

    Not used by M0 (there is no Yosys in the CI environment).  The command is
    assembled from ``design.params`` and ``netlist.pipeline`` so that the JSON
    image can be regenerated later with a pinned Yosys version.
    """
    yosys = shutil.which("yosys")
    if yosys is None:
        raise RuntimeError("yosys is not installed; use the pinned netlist image instead")
    params = " ".join(f"-set {k} {v}" for k, v in sorted(cfg.params.items()))
    script = (
        f"read_verilog -sv "
        + " ".join(f"-I {d}" for d in cfg.include_dirs)
        + " " + " ".join(cfg.shims + cfg.sources) + "; "
        + f"chparam {params} {cfg.top}; hierarchy -top {cfg.top}; "
        + f"proc; opt_clean; flatten; write_json {out_path}"
    )
    out_path.parent.mkdir(parents=True, exist_ok=True)
    proc = subprocess.run([yosys, "-q", "-p", script], capture_output=True, text=True)
    if proc.returncode != 0:
        raise RuntimeError(f"yosys failed: {(proc.stderr or proc.stdout).strip()[:500]}")
    return {"ok": True, "out": str(out_path), "pipeline": script}
