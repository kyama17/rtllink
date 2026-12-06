"""``design.toml`` parsing and validation for rtllink (v0.1 MVP).

The schema is documented in ``docs/DESIGN.md``.  Every path in the file is
relative to the directory that contains ``design.toml``; the repository root
is discovered by walking upwards for ``lean-toolchain``.  Configuration and
argument errors raise :class:`ConfigError`, which the CLI maps to exit code 2.
"""

from __future__ import annotations

import os
try:
    import tomllib
except ModuleNotFoundError:  # Python < 3.11
    from . import _toml as tomllib

from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

DEFAULT_LEAN_TIMEOUT = 300  # seconds; rationale in docs/DESIGN.md
MAX_LEAN_TIMEOUT = 3600
LEAN_TIMEOUT_ENV = "RTLLINK_LEAN_TIMEOUT"

# The pinned image is part of the trusted base for the M0 example.  A design
# that does not pin it can still be parsed, but ``gen``/``crosscheck`` will
# refuse it.
PRIM_JSON_SHA256 = "7be1fd1f3ab16d52ac13b35cd8a83d20008d99c84f945019eda8b2f3e3da74b6"


class ConfigError(Exception):
    """Bad configuration or arguments (CLI exit code 2)."""


def find_repo_root(start: Path) -> Path:
    """Walk up from *start* until the rtllink root markers are found."""
    for candidate in (start, *start.parents):
        if (candidate / "lean-toolchain").is_file() and (candidate / "pyproject.toml").is_file():
            return candidate
    # A generated skeleton may live outside the repository (e.g. a scratch
    # directory).  Fall back to the repository of the running CLI so the
    # skeleton can still be parsed and edited in place.
    return Path(__file__).resolve().parents[2]


@dataclass
class DesignConfig:
    """Validated contents of a ``design.toml``."""

    path: Path
    root: Path
    example_dir: Path

    name: str
    top: str
    sources: list[str]
    include_dirs: list[str]
    defines: dict[str, str]
    params: dict[str, int]
    frontend: str
    shims: list[str]

    clock_ports: list[str]
    reset_port: str
    reset_active_low: bool

    spec: Path
    model: Path
    backend: str
    allowed_axioms: list[str]

    netlist_image: Path
    netlist_sha256: str
    yosys_version: str
    pipeline: str

    simulator: str
    vectors: int
    seed: int

    audit_enabled: bool
    max_mutants: int
    vacuity_traces: int
    emit_templates: bool
    contract: Path
    vacuity: Path
    mutants_dir: Path
    lean_timeout_s: int
    lean_timeout_source: str

    xcheck_enabled: bool
    emit_vcd: bool

    raw: dict[str, Any] = field(default_factory=dict, repr=False)

    def _local(self, value: str | Path) -> Path:
        return (self.example_dir / Path(value)).resolve()

    def module_dict(self) -> dict[str, Any]:
        """The flat cfg dict consumed by ``crosscheck.run`` and ``audit.run``."""
        return {
            "repo_root": self.root,
            "example_dir": self.example_dir,
            "netlist": self.netlist_image,
            "contract": self.contract,
            "vacuity": self.vacuity,
            "mutants_dir": self.mutants_dir,
            "spec": self.spec,
            "model": self.model,
            "link": self.spec,
            "backend": self.backend,
            "xcheck_enabled": self.xcheck_enabled,
            "emit_vcd": self.emit_vcd,
            "vcd": self.example_dir / "xcheck_counterexample.vcd",
            "sha256": self.netlist_sha256,
            "params": dict(self.params),
            "top": self.top,
            "name": self.name,
            "allowed_axioms": list(self.allowed_axioms),
            "lean_timeout_s": self.lean_timeout_s,
            "lean_timeout_source": self.lean_timeout_source,
        }


def _table(data: dict[str, Any], key: str, *, required: bool = True) -> dict[str, Any]:
    value = data.get(key)
    if value is None:
        if required:
            raise ConfigError(f"missing table [{key}]")
        return {}
    if not isinstance(value, dict):
        raise ConfigError(f"[{key}] must be a table")
    return value


def _str(value: Any, what: str) -> str:
    if not isinstance(value, str) or not value.strip():
        raise ConfigError(f"{what} must be a non-empty string")
    return value.strip()


def _int(value: Any, what: str) -> int:
    if isinstance(value, bool) or not isinstance(value, int):
        raise ConfigError(f"{what} must be an integer")
    return value


def _lean_timeout(value: Any, what: str) -> int:
    """One Lean invocation limit: a positive integer of at most one hour."""
    seconds = _int(value, what)
    if not 1 <= seconds <= MAX_LEAN_TIMEOUT:
        raise ConfigError(f"{what} must be between 1 and {MAX_LEAN_TIMEOUT} seconds")
    return seconds


def _bool(value: Any, what: str) -> bool:
    if not isinstance(value, bool):
        raise ConfigError(f"{what} must be true or false")
    return value


def _str_list(value: Any, what: str) -> list[str]:
    if not isinstance(value, list) or not all(isinstance(v, str) for v in value):
        raise ConfigError(f"{what} must be a list of strings")
    return list(value)


def load_config(path: str | Path) -> DesignConfig:
    """Read and validate *path*, returning a :class:`DesignConfig`."""
    cfg_path = Path(path).resolve()
    if not cfg_path.is_file():
        raise ConfigError(f"no such configuration file: {cfg_path}")
    try:
        raw = tomllib.loads(cfg_path.read_text(encoding="utf-8"))
    except (UnicodeDecodeError, tomllib.TOMLDecodeError) as exc:
        raise ConfigError(f"{cfg_path}: invalid TOML: {exc}") from exc

    design = _table(raw, "design")
    clock = _table(raw, "clock")
    reset = _table(raw, "reset")
    lean = _table(raw, "lean")
    netlist = _table(raw, "netlist", required=False)
    crosscheck = _table(raw, "crosscheck", required=False)
    audit = _table(raw, "audit", required=False)
    xcheck = _table(raw, "xcheck", required=False)

    name = _str(design.get("name"), "design.name")
    top = _str(design.get("top"), "design.top")
    sources = _str_list(design.get("sources", []), "design.sources")
    include_dirs = _str_list(design.get("include_dirs", []), "design.include_dirs")
    shims = _str_list(design.get("shims", []), "design.shims")
    defines = design.get("defines", {})
    if not isinstance(defines, dict):
        raise ConfigError("design.defines must be a table")
    params = design.get("params", {})
    if not isinstance(params, dict):
        raise ConfigError("design.params must be a table")
    params = {k: _int(v, f"design.params.{k}") for k, v in params.items()}
    frontend = _str(design.get("frontend", "yosys"), "design.frontend")
    if frontend not in ("yosys", "slang"):
        raise ConfigError(f"design.frontend must be 'yosys' or 'slang', got {frontend!r}")

    clock_ports = _str_list(clock.get("ports"), "clock.ports")
    if not clock_ports:
        raise ConfigError("clock.ports must not be empty")
    reset_port = _str(reset.get("port"), "reset.port")
    reset_active_low = _bool(reset.get("active_low", True), "reset.active_low")

    backend = _str(lean.get("backend", "decide"), "lean.backend")
    if backend not in ("decide", "bv_decide"):
        raise ConfigError(f"lean.backend must be 'decide' or 'bv_decide', got {backend!r}")
    allowed_axioms = _str_list(
        lean.get("allowed_axioms", ["propext", "Classical.choice", "Quot.sound"]),
        "lean.allowed_axioms",
    )

    sim = _str(crosscheck.get("simulator", "iverilog"), "crosscheck.simulator")
    if sim not in ("iverilog", "verilator", "python"):
        raise ConfigError(f"crosscheck.simulator must be iverilog/verilator/python, got {sim!r}")
    vectors = _int(crosscheck.get("vectors", 2000), "crosscheck.vectors")
    seed = _int(crosscheck.get("seed", 1), "crosscheck.seed")

    # Precedence: env > design.toml > built-in default.  The CLI applies its
    # own --lean-timeout on top of module_dict(); the source is recorded so a
    # reviewer can tell a raised limit from the historical default.
    env_timeout = os.environ.get(LEAN_TIMEOUT_ENV)
    if env_timeout is not None:
        try:
            lean_timeout_s = _lean_timeout(int(env_timeout), LEAN_TIMEOUT_ENV)
        except ValueError as exc:
            raise ConfigError(f"{LEAN_TIMEOUT_ENV} must be an integer") from exc
        lean_timeout_source = "env"
    elif "lean_timeout_s" in audit:
        lean_timeout_s = _lean_timeout(audit["lean_timeout_s"], "audit.lean_timeout_s")
        lean_timeout_source = "design.toml"
    else:
        lean_timeout_s = DEFAULT_LEAN_TIMEOUT
        lean_timeout_source = "default"

    example_dir = cfg_path.parent
    root = find_repo_root(example_dir)

    def local(table: dict[str, Any], key: str, default: str, what: str) -> Path:
        return (example_dir / Path(_str(table.get(key, default), what))).resolve()

    cfg = DesignConfig(
        path=cfg_path,
        root=root,
        example_dir=example_dir,
        name=name,
        top=top,
        sources=sources,
        include_dirs=include_dirs,
        defines={k: str(v) for k, v in defines.items()},
        params=params,
        frontend=frontend,
        shims=shims,
        clock_ports=clock_ports,
        reset_port=reset_port,
        reset_active_low=reset_active_low,
        spec=local(lean, "spec", "Spec.lean", "lean.spec"),
        model=local(lean, "model", str(root / "lean/RTLLink/Spec/Gen/PrimFifoD2.lean"), "lean.model"),
        backend=backend,
        allowed_axioms=allowed_axioms,
        netlist_image=local(netlist, "image", "data/prim_fifo_d2_w8.json", "netlist.image"),
        netlist_sha256=_str(netlist.get("sha256", PRIM_JSON_SHA256), "netlist.sha256"),
        yosys_version=_str(netlist.get("yosys", "0.71+164"), "netlist.yosys"),
        pipeline=_str(netlist.get("pipeline", ""), "netlist.pipeline"),
        simulator=sim,
        vectors=vectors,
        seed=seed,
        audit_enabled=_bool(audit.get("enabled", True), "audit.enabled"),
        max_mutants=_int(audit.get("max_mutants", 64), "audit.max_mutants"),
        vacuity_traces=_int(audit.get("vacuity_traces", 3), "audit.vacuity_traces"),
        emit_templates=_bool(audit.get("emit_templates", True), "audit.emit_templates"),
        contract=local(audit, "contract", "contract.json", "audit.contract"),
        vacuity=local(audit, "vacuity", "audit/vacuity.lean", "audit.vacuity"),
        mutants_dir=local(audit, "mutants_dir", "audit/mutants", "audit.mutants_dir"),
        lean_timeout_s=lean_timeout_s,
        lean_timeout_source=lean_timeout_source,
        xcheck_enabled=_bool(xcheck.get("enabled", False), "xcheck.enabled"),
        emit_vcd=_bool(xcheck.get("emit_vcd", True), "xcheck.emit_vcd"),
        raw=raw,
    )

    if not cfg.netlist_image.is_file():
        raise ConfigError(f"netlist image not found: {cfg.netlist_image}")
    return cfg
