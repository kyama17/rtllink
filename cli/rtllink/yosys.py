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
        "Pinned JSON images are consumed; yosys/iverilog are optional.",
        f"pinned netlist image: {'present' if pinned else 'MISSING'}",
    ]
    if missing_optional:
        notes.append("unavailable optional tools (SKIP): " + ", ".join(missing_optional))
    if "yosys" in missing_optional and not pinned:
        notes.append("without yosys and without a pinned image, `gen` cannot run")
    if cfg is not None and getattr(cfg, "frontend", "yosys") == "slang":
        plugin = find_slang_plugin()
        notes.append(
            "slang frontend: plugin " + ("found at " + plugin if plugin else "NOT found")
        )
    return {
        "ok": not missing_core and pinned if cfg is not None else not missing_core,
        "tools": [t.as_dict() for t in tools],
        "missing_core": missing_core,
        "missing_optional": missing_optional,
        "notes": notes,
    }


def find_slang_plugin() -> str | None:
    """Locate ``slang.so`` from an oss-cad-suite Yosys installation.

    Override with ``YOSYS_SLANG_PLUGIN=/path/to/slang.so`` when the plugin is
    installed elsewhere.
    """
    override = os.environ.get("YOSYS_SLANG_PLUGIN")
    if override:
        return override if Path(override).is_file() else None
    yosys = shutil.which("yosys")
    if yosys is None:
        return None
    base = Path(yosys).resolve().parent.parent
    for candidate in (
        base / "share/yosys/plugins/slang.so",
        base / "lib/yosys/plugins/slang.so",
        Path("/usr/lib/yosys/plugins/slang.so"),
    ):
        if candidate.is_file():
            return str(candidate)
    return None


def yosys_script(cfg: Any, out_path: Path | str, *,
                 setundef: str | None = None) -> str:
    """The exact Yosys script run by :func:`synthesize` and recorded as a pin.

    ``setundef=None`` means the design's ``[design] setundef`` (``"none"`` by
    default).  Only ``"zero"`` adds ``setundef -zero; opt_clean`` between
    ``flatten`` and ``write_json``, so the default script stays byte-identical
    and the five bundled examples keep their SHA-256 pins (issue #115).
    """
    mode = setundef if setundef is not None else getattr(cfg, "setundef", "none")
    if mode not in ("none", "zero"):
        raise RuntimeError(f"setundef must be 'none' or 'zero', got {mode!r}")
    normalise = "setundef -zero; opt_clean; " if mode == "zero" else ""
    params = " ".join(f"-set {k} {v}" for k, v in sorted(cfg.params.items()))
    chparam = f"chparam {params} {cfg.top}; " if params else ""
    # Issue #75: defines from `design.defines` and `+define+` in a file list
    # are now actually passed to the frontend instead of being parsed only.
    defines = " ".join(f"-D {k}={v}" for k, v in sorted(
        getattr(cfg, "defines", {}).items()))

    if cfg.frontend == "slang":
        incs = " ".join(f"-y {d}" for d in cfg.include_dirs)
        sources = " ".join(cfg.sources)
        return (
            f"read_slang --std 1800-2017 {incs} {defines} {sources}; "
            + chparam
            + f"hierarchy -check -top {cfg.top}; proc; opt_clean; flatten; "
            + f"{normalise}write_json {out_path}"
        )
    incs = " ".join(f"-I {d}" for d in cfg.include_dirs)
    sources = " ".join(cfg.shims + cfg.sources)
    return (
        f"read_verilog -sv {incs} {defines} {sources}; " + chparam
        + f"hierarchy -top {cfg.top}; proc; opt_clean; flatten; "
        + f"{normalise}write_json {out_path}"
    )


def synthesize(cfg: Any, out_path: Path, *, pipeline_path: str | None = None,
               setundef: str | None = None) -> dict[str, Any]:
    """Run Yosys and regenerate the design's JSON image (M1).

    ``frontend = "slang"`` loads the yosys-slang plugin and uses
    ``read_slang --std 1800-2017 -y <dir>`` (note: ``-y``, not ``-I``).  This
    path parses unmodified SystemVerilog and therefore minimises the
    hand-written shims; a slang-generated netlist differs from the pinned
    shim-flow image, so its SHA-256 and census must be re-pinned before the
    image is used as a reference.

    ``frontend = "yosys"`` keeps the documented ``read_verilog -sv`` flow.
    Neither path is used by M0/M1 CI: the checked-in images are consumed as
    pinned trusted inputs.

    Issue #115: ``[design] setundef = "zero"`` (or ``setundef="zero"`` here,
    from ``synth --setundef-zero``) inserts ``setundef -zero; opt_clean`` after
    ``flatten``.  The recorded ``pipeline`` is the script that actually ran,
    and ``cmd_synth`` pins the SHA-256 of the resulting image, so both reflect
    the normalisation.  With the default ``"none"`` the script is unchanged.
    A user-supplied ``[netlist] pipeline`` is *not* executed: it is a recorded
    recipe, and running arbitrary text would break the atomic image / pin
    contract (documented in DESIGN.md §17.5).

    ``out_path`` is the (temporary) file Yosys writes; ``pipeline_path`` is
    the final project-relative expression recorded in design.toml.  The two
    differ only while issue #6's ``synth`` is atomically replacing the image.
    The returned ``yosys_version`` is the first line of ``yosys --version``.
    """
    yosys = shutil.which("yosys")
    if yosys is None:
        raise RuntimeError("yosys is not installed; use the pinned netlist image instead")
    found, version = _probe("yosys")
    if not found or not version:
        raise RuntimeError("yosys --version returned no version")
    if cfg.frontend == "slang":
        plugin = find_slang_plugin()
        if plugin is None:
            raise RuntimeError(
                "yosys-slang plugin (slang.so) not found; set YOSYS_SLANG_PLUGIN "
                "or use frontend = \"yosys\" with the pinned image"
            )
        command_prefix = [yosys, "-m", plugin]
    else:
        command_prefix = [yosys]
    script = yosys_script(cfg, out_path, setundef=setundef)
    command = [*command_prefix, "-p", script]

    token = f"write_json {out_path}"
    pipeline = script if pipeline_path is None else script.replace(
        token, f"write_json {pipeline_path}", 1)
    out_path = Path(out_path)
    if not out_path.is_absolute():
        out_path = (Path(cfg.example_dir) / out_path).resolve()
    out_path.parent.mkdir(parents=True, exist_ok=True)
    # Sources / include dirs are design-relative, or inputs-root-relative when
    # [signoff] inputs_root is explicit (#85); run from that base so a
    # file-list-driven `synth` works no matter where the CLI was invoked.
    proc = subprocess.run(command, capture_output=True, text=True,
                          cwd=str(getattr(cfg, "source_base", cfg.example_dir)))
    if proc.returncode != 0:
        raise RuntimeError(f"yosys failed: {(proc.stderr or proc.stdout).strip()[:500]}")
    return {
        "ok": True,
        "out": str(out_path),
        "frontend": cfg.frontend,
        "yosys_version": version,
        "pipeline": pipeline,
        "note": (
            "a slang-generated image differs from the pinned shim-flow image; "
            "re-pin sha256 and census before replacing the reference"
            if cfg.frontend == "slang" else ""
        ),
    }
