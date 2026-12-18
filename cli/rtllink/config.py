"""``design.toml`` parsing and validation for rtllink (v0.1 MVP).

The schema is documented in ``docs/DESIGN.md``.  Every path in the file is
relative to the directory that contains ``design.toml``; the repository root
is discovered by walking upwards for ``lean-toolchain``.  Configuration and
argument errors raise :class:`ConfigError`, which the CLI maps to exit code 2.
"""

from __future__ import annotations

import hashlib
import json
import os
import re
try:
    import tomllib
except ModuleNotFoundError:  # Python < 3.11
    from . import _toml as tomllib

from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from . import cell_semantics, emit_generic, emit_lean, filelist as filelist_mod

DEFAULT_LEAN_TIMEOUT = 300  # seconds; rationale in docs/DESIGN.md
MAX_LEAN_TIMEOUT = 3600
LEAN_TIMEOUT_ENV = "RTLLINK_LEAN_TIMEOUT"
# Process-backend parallelism (issue #4 PR2): 32 workers is a hard memory cap.
MAX_AUDIT_JOBS = 32

# Defaults of the keys surfaced by issue #11.  A value different from these
# is visible in ``DesignConfig.warnings`` instead of being silently ignored.
DEFAULT_VECTORS = 2000
DEFAULT_SEED = 1
DEFAULT_MAX_MUTANTS = 64
DEFAULT_VACUITY_TRACES = 3

# The pinned image is part of the trusted base for the M0 example.  A design
# that does not pin it can still be parsed, but ``gen``/``crosscheck`` will
# refuse it.
PRIM_JSON_SHA256 = "7be1fd1f3ab16d52ac13b35cd8a83d20008d99c84f945019eda8b2f3e3da74b6"

# ``unpinned`` is a legal *schema* value (written by `rtllink init`, filled by
# `rtllink synth`).  It only satisfies `doctor`; all commands that consume the
# image must call ``require_pinned``.
PIN_SENTINEL = "unpinned"
_HEX64 = re.compile(r"[0-9a-fA-F]{64}\Z")
_IDENTIFIER = re.compile(r"[A-Za-z_][A-Za-z0-9_]*\Z")


@dataclass(frozen=True)
class EmitterSpec:
    """One accepted ``design.emitter`` value.

    ``modules`` are the netlist module names this emitter may analyse; an
    empty tuple means any valid identifier (``emitter = "none"``).  ``emit``
    is the low-level emitter, or ``None`` when there is nothing to generate.
    This registry is the *only* behavioural selector: ``design.name`` is a
    display label and is never consulted here.
    """

    modules: tuple[str, ...]
    emit: Any | None


EMITTERS: dict[str, EmitterSpec] = {
    "fifo_d2": EmitterSpec((emit_lean.PRIM_MODULE,), emit_lean.emit),
    "arbiter_ppc_n4": EmitterSpec((emit_lean.PPC_MODULE,), emit_lean.emit_arbiter),
    "fifo_async_d4_w8": EmitterSpec((emit_lean.ASYNC_MODULE,), emit_lean.emit_async),
    "arbiter_wide": EmitterSpec((emit_lean.PPC_MODULE,), emit_lean.emit_ppc_wide),
    "skid_x": EmitterSpec(("skid_buffer", "skid_buffer_x"), emit_lean.emit_skid),
    # Issue #73: mechanical, law-free emitter for an arbitrary single-clock
    # two-valued netlist built from standard cells.  `modules=()` accepts any
    # valid identifier, like `none`; unlike `none` it actually writes Lean.
    "generic": EmitterSpec((), emit_generic.emit),
    "none": EmitterSpec((), None),
}


class ConfigError(Exception):
    """Bad configuration or arguments (CLI exit code 2)."""


def find_repo_root_or_none(start: Path) -> Path | None:
    """Walk up from *start* until the rtllink root markers are found."""
    for candidate in (start, *start.parents):
        if (candidate / "lean-toolchain").is_file() and (candidate / "pyproject.toml").is_file():
            return candidate
    return None


def find_repo_root(start: Path) -> Path:
    """Walk up from *start*, falling back to the installed CLI's checkout."""
    found = find_repo_root_or_none(start)
    if found is not None:
        return found
    # A generated skeleton may live outside the repository (e.g. a scratch
    # directory).  Fall back to the repository of the running CLI so the
    # skeleton can still be parsed and edited in place.
    return Path(__file__).resolve().parents[2]


def _inputs_root(signoff: dict[str, Any], example_dir: Path) -> Path:
    """Issue #85: root whose files are hashed as signoff inputs.

    This is deliberately distinct from ``cfg.root``: the latter stays bound to
    the tool checkout for ``.lake`` / ``lean`` / tool pins, while local RTL is
    hashed relative to the design directory of a standalone project.  A design
    that really lives inside a rtllink checkout keeps the historical root, so
    every bundled manifest stays byte-identical.
    """
    design_dir = example_dir.resolve()
    found = find_repo_root_or_none(example_dir)
    default = found if found is not None and design_dir.is_relative_to(found) \
        else design_dir
    if "inputs_root" not in signoff:
        return default
    raw = _str(signoff["inputs_root"], "[signoff] inputs_root")
    relative = Path(raw)
    if relative.is_absolute():
        raise ConfigError(
            "[signoff] inputs_root must be relative to the design directory")
    resolved = (design_dir / relative).resolve()
    if not resolved.is_relative_to(design_dir):
        raise ConfigError(
            f"[signoff] inputs_root must stay inside {design_dir}: {resolved}")
    if not resolved.is_dir():
        raise ConfigError(f"[signoff] inputs_root must name a directory: {resolved}")
    return resolved


@dataclass
class DesignConfig:
    """Validated contents of a ``design.toml``."""

    path: Path
    root: Path
    example_dir: Path
    # Issue #85: signoff hashes local RTL relative to this root, not to the
    # tool checkout (which remains cfg.root for .lake / lean / tool pins).
    inputs_root: Path
    # Design.source paths are normally design-relative; with an explicit
    # [signoff] inputs_root they are relative to that root instead.
    source_base: Path

    name: str          # display label only; never selects behaviour
    emitter: str       # the sole generator selector (EMITTERS key)
    top: str
    sources: list[str]
    include_dirs: list[str]
    defines: dict[str, str]
    params: dict[str, int]
    frontend: str
    # Issue #115: don't-care normalisation for `synth`.  "none" keeps the
    # historical Yosys script byte-identical; "zero" inserts
    # `setundef -zero; opt_clean` before write_json.
    setundef: str
    shims: list[str]
    # Issue #75: non-`$` cell types the generic emitter may abstract, plus the
    # file lists that contributed sources / include dirs / defines above.
    blackbox: tuple[str, ...]
    # Issue #130: Yosys memory cell types / families declared as abstract
    # port bundles.  Empty means memory stays fail-closed and is refused.
    memory_blackbox: tuple[str, ...]
    filelists: tuple[str, ...]
    filelist_ignored: tuple[str, ...]

    clock_ports: list[str]
    reset_port: str
    reset_active_low: bool

    spec: Path
    model: Path
    backend: str
    allowed_axioms: list[str]

    netlist_image: Path
    netlist_image_raw: str  # original expression, re-guarded by assert_image_out_safe
    netlist_module: str
    netlist_sha256: str
    yosys_version: str
    pipeline: str
    gen_out: Path      # resolved, writeable path under example_dir
    gen_out_raw: str   # original expression, re-guarded by assert_gen_out_safe

    simulator: str
    vectors: int
    seed: int

    audit_enabled: bool
    max_mutants: int
    vacuity_traces: int
    # Legacy key from early designs: still accepted so bundled configs parse,
    # but never read.  audit writes no files (issue #10 / #11).
    emit_templates: bool
    contract: Path
    vacuity: Path
    mutants_dir: Path
    lean_timeout_s: int
    lean_timeout_source: str
    # [audit] jobs: None means "unset" so the env var / built-in default in
    # audit.py keeps its PR1 precedence.  The flat cfg carries this as
    # ``audit_jobs_design``, distinct from the CLI's ``audit_jobs`` slot.
    audit_jobs: int | None

    crosscheck_target: str  # [crosscheck] target, default = design.name
    # issue #2 §4: None keeps the exhaustive path byte-identical.  A positive
    # threshold opts into the hybrid search (boundary + pinned LCG vectors).
    exhaustive_limit: int | None
    # issue #91: generic probe chunking.  0 = one subprocess per vector;
    # N > 0 = at most N `#eval` output words per subprocess.
    words_per_probe: int
    # issue #93: optional `set_option maxHeartbeats N` in generic probes.
    # None = unset, so the probe is byte-identical and Lean keeps 200000.
    # The flat cfg uses the namespaced key `crosscheck_max_heartbeats` so the
    # audit backend never mistakes it for its own `max_heartbeats` option.
    max_heartbeats: int | None
    xcheck_enabled: bool
    emit_vcd: bool
    # Issue #165 item 3: optional reusable assume-template declarations for
    # `spec --sva` (each item is "NAME(ARGS)").  Empty keeps existing specs
    # and generated artifacts byte-identical.
    assume_templates: tuple[str, ...] = ()

    raw: dict[str, Any] = field(default_factory=dict, repr=False)
    warnings: tuple[str, ...] = field(default_factory=tuple, repr=False)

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
            # Issue #11 / issue #2 §4 / issue #83: these reach crosscheck.run()
            # additively.  On the generic path vectors/seed are the probe count
            # and LCG seed (§17.3); elsewhere they feed the hybrid search, which
            # needs an explicit exhaustive_limit.  The exhaustive path stays
            # byte-identical.  audit consumes max_mutants as a safety cap.
            "vectors": self.vectors,
            "seed": self.seed,
            "exhaustive_limit": self.exhaustive_limit,
            "words_per_probe": self.words_per_probe,
            # Issue #93 review: keep this crosscheck-only.  `audit.run_lean_batch`
            # reads the *unnamespaced* `max_heartbeats` key for its manifest;
            # sharing the slot would silently raise the vacuity/mutant budget.
            "crosscheck_max_heartbeats": self.max_heartbeats,
            "max_mutants": self.max_mutants,
            "xcheck_enabled": self.xcheck_enabled,
            "emit_vcd": self.emit_vcd,
            "vcd": self.example_dir / "xcheck_counterexample.vcd",
            "sha256": self.netlist_sha256,
            "params": dict(self.params),
            "top": self.top,
            # Issue #73: only the generic crosscheck path consumes this.
            "emitter": self.emitter,
            # Issue #130: the generic crosscheck applies the same memory
            # declaration as the emitter / inventory (single source contract).
            "memory_blackbox": list(self.memory_blackbox),
            # crosscheck dispatch target, deliberately distinct from the
            # display label used by build_report()["design"].
            "name": self.crosscheck_target,
            "target": self.crosscheck_target,
            "module": self.netlist_module,
            "allowed_axioms": list(self.allowed_axioms),
            "lean_timeout_s": self.lean_timeout_s,
            "lean_timeout_source": self.lean_timeout_source,
            # Issue #4 PR2: only an explicit [audit] jobs is surfaced here.
            # CLI --audit-jobs overrides this via audit.audit_jobs_with_source()'s
            # highest-priority slot; RTLLINK_AUDIT_JOBS is still read there.
            "audit_jobs_design": self.audit_jobs,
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


def _pin(value: Any, what: str, *, hex64: bool = False) -> str:
    """A pin value: 64-hex, or the ``unpinned`` sentinel from `rtllink init`."""
    text = _str(value, what)
    if text == PIN_SENTINEL:
        return text
    if hex64 and not _HEX64.fullmatch(text):
        raise ConfigError(f"{what} must be 64 hex digits or 'unpinned', got {text!r}")
    return text


def _module_name(value: Any, what: str) -> str:
    text = _str(value, what)
    if not _IDENTIFIER.fullmatch(text):
        raise ConfigError(f"{what} must be an identifier, got {text!r}")
    return text


def _project_path(raw: Any, example_dir: Path, root: Path, what: str) -> Path:
    """Resolve a CLI output under the design's directory, fail-closed.

    Shared by ``[gen] out`` and ``[netlist] image`` (issue #6 / §12.2):
    ``Path.resolve()`` collapses ``..`` and symlinks before the containment
    checks, so a symlinked ``gen/`` cannot escape either.  The repo's bundled
    ``lean/`` tree is read-only for the CLI: regenerate it only through the
    low-level ``python3 -m rtllink.emit_lean`` entry point.
    """
    text = _str(raw, what)
    relative = Path(text)
    if relative.is_absolute():
        raise ConfigError(f"{what} must be relative to the design directory: {text}")
    base = example_dir.resolve()
    out = (base / relative).resolve()
    if not out.is_relative_to(base):
        raise ConfigError(f"{what} must be inside {base}: {out}")
    repo_lean = (root / "lean").resolve()
    if base.is_relative_to(repo_lean) or out.is_relative_to(repo_lean):
        raise ConfigError(
            f"{what} must not write into the repository's bundled lean/RTLLink tree"
        )
    if out == base:
        raise ConfigError(f"{what} must name a file, not the design directory: {base}")
    if out.is_dir():
        raise ConfigError(f"{what} must name a file, not a directory: {out}")
    return out


def assert_gen_out_safe(cfg: Any) -> Path:
    """Re-apply the output guard immediately before a CLI writes or checks."""
    return _project_path(cfg.gen_out_raw, cfg.example_dir, cfg.root, "[gen] out")


def assert_image_out_safe(cfg: Any) -> Path:
    """Re-apply the image guard before ``synth`` writes a netlist JSON."""
    return _project_path(cfg.netlist_image_raw, cfg.example_dir, cfg.root,
                         "[netlist] image")


def is_unpinned(cfg: Any) -> bool:
    """True when any image pin still carries the ``unpinned`` sentinel."""
    return any(getattr(cfg, key, None) == PIN_SENTINEL
               for key in ("netlist_sha256", "yosys_version", "pipeline"))


def require_pinned(cfg: Any) -> None:
    """Fail with exit 2 unless the netlist is ready for consumption."""
    if is_unpinned(cfg):
        unpinned = [key for key in ("netlist_sha256", "yosys_version", "pipeline")
                    if getattr(cfg, key, None) == PIN_SENTINEL]
        raise ConfigError(
            f"{', '.join(unpinned)} is 'unpinned'; run `rtllink synth` first "
            "(only `rtllink doctor` accepts unpinned designs)"
        )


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


def _audit_jobs(value: Any, what: str) -> int:
    """Process-backend worker count: 1..32 inclusive."""
    jobs = _int(value, what)
    if not 1 <= jobs <= MAX_AUDIT_JOBS:
        raise ConfigError(f"{what} must be between 1 and {MAX_AUDIT_JOBS}")
    return jobs


def _bool(value: Any, what: str) -> bool:
    if not isinstance(value, bool):
        raise ConfigError(f"{what} must be true or false")
    return value


def _str_list(value: Any, what: str) -> list[str]:
    if not isinstance(value, list) or not all(isinstance(v, str) for v in value):
        raise ConfigError(f"{what} must be a list of strings")
    return list(value)


def _filelist_refs(value: Any, what: str) -> list[str]:
    """``design.filelist`` accepts one path or a list of paths."""
    if value is None:
        return []
    if isinstance(value, str):
        if not value.strip():
            raise ConfigError(f"{what} must be a non-empty string")
        return [value]
    return _str_list(value, what)


# Known schema of design.toml (issue #11).  ``emit_templates`` stays listed as
# a legacy key: bundled designs still carry it, so it is parsed and ignored
# without a warning.  Unknown keys and tables are surfaced as warnings rather
# than throwing: parsing stays backwards compatible and exit codes don't move.
_KNOWN_KEYS: dict[str, frozenset[str]] = {
    "design": frozenset({
        "name", "emitter", "top", "sources", "include_dirs", "defines",
        "params", "frontend", "setundef", "shims", "filelist", "blackbox",
        "memory_blackbox",
    }),
    "clock": frozenset({"ports"}),
    "reset": frozenset({"port", "active_low"}),
    "lean": frozenset({"spec", "model", "backend", "allowed_axioms"}),
    "netlist": frozenset({"image", "module", "sha256", "yosys", "pipeline"}),
    "gen": frozenset({"out"}),
    "crosscheck": frozenset({
        "simulator", "vectors", "seed", "target", "exhaustive_limit",
        "words_per_probe", "max_heartbeats",
    }),
    "audit": frozenset({
        "enabled", "max_mutants", "vacuity_traces", "emit_templates",
        "contract", "vacuity", "mutants_dir", "lean_timeout_s", "jobs",
    }),
    "xcheck": frozenset({"enabled", "emit_vcd"}),
    # Issue #165 item 3: reusable boundary assumption templates for spec --sva.
    "sva": frozenset({"assume_templates"}),
    # Issue #85: explicit root of the local files pinned by signoff.
    "signoff": frozenset({"inputs_root"}),
    # Issue #57: the parameter matrix is declared next to the design it sweeps.
    # It is parsed by load_matrix(), not by load_config(), so adding the table
    # here only keeps `_config_warnings` from calling a valid declaration unknown.
    "matrix": frozenset({"configs"}),
}


def _one_line(value: Any) -> str:
    """Fold arbitrary TOML values into a single diagnostics line."""
    return " ".join(str(value).split())


def _uses_generic_crosscheck(cfg: DesignConfig) -> bool:
    """Mirror ``crosscheck._dispatch()``: this design takes the generic path.

    Issue #83: on that path ``vectors`` is the (capped) probe count and ``seed``
    seeds the probe LCG even when ``exhaustive_limit`` is unset (§17.3).  The
    emitter check also covers ``target = "none"``, which a generic emitter
    ignores because it always runs its independent crosscheck.  ``top`` is not
    a selector here: ``module_dict()`` always passes target/name, so dispatch
    never falls back to it and ``top = "generic"`` alone must not suppress.
    """
    return cfg.emitter == "generic" or cfg.crosscheck_target == "generic"


def _config_warnings(raw: dict[str, Any], cfg: DesignConfig) -> tuple[str, ...]:
    """Build diagnostics once, in TOML table/key order, without duplicates.

    Three cases are reported: a non-default ``vacuity_traces`` (not connected
    to any data), non-default ``vectors`` / ``seed`` while neither hybrid
    selection nor the generic probe path can consume them, and unknown
    keys/tables.  A default design has no warnings.
    """
    found: list[str] = []
    seen: set[str] = set()
    label = cfg.path.name
    generic_probes = _uses_generic_crosscheck(cfg)

    def add(message: str) -> None:
        message = _one_line(message)
        if message not in seen:
            seen.add(message)
            found.append(message)

    for table, body in raw.items():
        name = _one_line(table)
        if not isinstance(body, dict):
            add(f"warning: {label}: unknown key {name} ignored")
            continue
        if name not in _KNOWN_KEYS:
            add(f"warning: {label}: unknown table [{name}] ignored")
            continue
        for key, value in body.items():
            key_name = _one_line(key)
            if key_name not in _KNOWN_KEYS[name]:
                add(f"warning: {label}: [{name}] unknown key {key_name} ignored")
                continue
            if name == "audit" and key_name == "vacuity_traces" \
                    and cfg.vacuity_traces != DEFAULT_VACUITY_TRACES:
                add(f"warning: {label}: [audit] vacuity_traces = "
                    f"{cfg.vacuity_traces} is unused (vacuity traces are fixed per "
                    f"crosscheck target); use {DEFAULT_VACUITY_TRACES}")
            elif name == "crosscheck" and key_name == "vectors" \
                    and cfg.exhaustive_limit is None \
                    and cfg.vectors != DEFAULT_VECTORS \
                    and not generic_probes:
                add(f"warning: {label}: [crosscheck] vectors = {cfg.vectors} has no "
                    "effect in exhaustive mode (set [crosscheck] exhaustive_limit "
                    "to enable hybrid)")
            elif name == "crosscheck" and key_name == "seed" \
                    and cfg.exhaustive_limit is None \
                    and cfg.seed != DEFAULT_SEED \
                    and not generic_probes:
                add(f"warning: {label}: [crosscheck] seed = {cfg.seed} has no "
                    "effect in exhaustive mode (set [crosscheck] exhaustive_limit "
                    "to enable hybrid)")
    if getattr(cfg, "filelist_ignored", ()):
        add(f"warning: {label}: file list switch(es) ignored: "
            + ", ".join(cfg.filelist_ignored[:4]))
    return tuple(found)


def load_config(path: str | Path) -> DesignConfig:
    """Read and validate *path*, returning a :class:`DesignConfig`."""
    cfg_path = Path(path).resolve()
    if not cfg_path.is_file():
        raise ConfigError(f"no such configuration file: {cfg_path}")
    try:
        text = cfg_path.read_text(encoding="utf-8")
    except OSError as exc:
        raise ConfigError(f"cannot read configuration file: {cfg_path}: {exc}") from exc
    try:
        raw = tomllib.loads(text)
    except (UnicodeDecodeError, tomllib.TOMLDecodeError) as exc:
        raise ConfigError(f"{cfg_path}: invalid TOML: {exc}") from exc

    design = _table(raw, "design")
    clock = _table(raw, "clock")
    reset = _table(raw, "reset")
    lean = _table(raw, "lean")
    netlist = _table(raw, "netlist")
    gen = _table(raw, "gen")
    crosscheck = _table(raw, "crosscheck", required=False)
    audit = _table(raw, "audit", required=False)
    xcheck = _table(raw, "xcheck", required=False)
    sva = _table(raw, "sva", required=False)
    signoff = _table(raw, "signoff", required=False)
    example_dir = cfg_path.parent
    inputs_root = _inputs_root(signoff, example_dir)
    # Issue #85 review: when the inputs root is explicitly declared, the local
    # source names are written relative to it (otherwise they stay relative to
    # the design directory, preserving every bundled / standalone default).
    source_base = inputs_root if "inputs_root" in signoff else example_dir.resolve()

    max_mutants = _int(audit.get("max_mutants", DEFAULT_MAX_MUTANTS),
                       "audit.max_mutants")
    if max_mutants <= 0:
        raise ConfigError("audit.max_mutants must be a positive integer")
    # Issue #4 PR2: an explicit worker count, validated at load time.  None
    # means the key was absent; audit.py still reads RTLLINK_AUDIT_JOBS first.
    audit_jobs = (_audit_jobs(audit["jobs"], "[audit] jobs")
                  if "jobs" in audit else None)

    name = _str(design.get("name"), "design.name")  # label only, no dispatch
    emitter = _str(design.get("emitter"), "design.emitter")
    if emitter not in EMITTERS:
        raise ConfigError(
            f"design.emitter must be one of {list(EMITTERS)}, got {emitter!r} "
            "(design.name is a label and never selects an emitter)"
        )
    top = _str(design.get("top"), "design.top")
    sources = _str_list(design.get("sources", []), "design.sources")
    include_dirs = _str_list(design.get("include_dirs", []), "design.include_dirs")
    shims = _str_list(design.get("shims", []), "design.shims")
    blackbox = tuple(dict.fromkeys(
        _module_name(value, "design.blackbox[]")
        for value in _str_list(design.get("blackbox", []), "design.blackbox")))
    # Issue #130: expand once here so an invalid declaration is a config
    # error (exit 2), and every consumer receives the same concrete types.
    try:
        memory_blackbox = tuple(sorted(cell_semantics.normalize_memory_blackbox(
            _str_list(design.get("memory_blackbox", []),
                      "design.memory_blackbox"))))
    except ValueError as exc:
        raise ConfigError(f"design.memory_blackbox: {exc}") from exc
    defines = design.get("defines", {})
    if not isinstance(defines, dict):
        raise ConfigError("design.defines must be a table")

    # Issue #75: expand simulator file lists into the three existing fields.
    # Explicit TOML values come first and win on conflicting defines; file list
    # entries are checked for existence so a stale list cannot drop RTL.
    try:
        expanded = filelist_mod.expand(
            sources, source_base,
            filelists=_filelist_refs(design.get("filelist"), "design.filelist"))
    except filelist_mod.FilelistError as exc:
        raise ConfigError(str(exc)) from exc
    # A `-f filelist.f` pasted into `sources` is a directive, not a source file.
    sources = list(dict.fromkeys(
        [s for s in sources if not filelist_mod.is_directive(s)]
        + list(expanded.sources)))
    include_dirs = list(dict.fromkeys([*include_dirs, *expanded.include_dirs]))
    defines = {**expanded.defines, **{k: str(v) for k, v in defines.items()}}
    params = design.get("params", {})
    if not isinstance(params, dict):
        raise ConfigError("design.params must be a table")
    params = {k: _int(v, f"design.params.{k}") for k, v in params.items()}
    frontend = _str(design.get("frontend", "yosys"), "design.frontend")
    if frontend not in ("yosys", "slang"):
        raise ConfigError(f"design.frontend must be 'yosys' or 'slang', got {frontend!r}")
    setundef = _str(design.get("setundef", "none"), "[design] setundef")
    if setundef not in ("none", "zero"):
        raise ConfigError(
            f"design.setundef must be 'none' or 'zero', got {setundef!r}")

    clock_ports = _str_list(clock.get("ports"), "clock.ports")
    if not clock_ports:
        raise ConfigError("clock.ports must not be empty")
    if emitter == "generic" and len(clock_ports) != 1:
        raise ConfigError(
            "emitter=generic supports exactly one clock; "
            f"clock.ports has {len(clock_ports)} entries "
            "(multi-clock is out of scope: split clock domains or use "
            "external SBY + --sva-evidence; see docs/cell_coverage.md)")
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
    vectors = _int(crosscheck.get("vectors", DEFAULT_VECTORS), "crosscheck.vectors")
    seed = _int(crosscheck.get("seed", DEFAULT_SEED), "crosscheck.seed")
    # Opt-in hybrid threshold (issue #2 §4).  Absent means exhaustive; the
    # search helper in crosscheck.py compares it with the vector space size.
    if "exhaustive_limit" in crosscheck:
        exhaustive_limit = _int(crosscheck["exhaustive_limit"],
                                "crosscheck.exhaustive_limit")
        if exhaustive_limit <= 0:
            raise ConfigError("crosscheck.exhaustive_limit must be a positive integer")
    else:
        exhaustive_limit = None
    # Issue #91: opt-in word-level chunking of the generic crosscheck's #eval
    # lines.  0 keeps the vector-unit default; a positive value is the number
    # of output words evaluated by one `lake env lean` subprocess.
    words_per_probe = _int(crosscheck.get("words_per_probe", 0),
                           "crosscheck.words_per_probe")
    if words_per_probe < 0:
        raise ConfigError("crosscheck.words_per_probe must be non-negative")
    # Issue #93: opt-in heartbeat budget for the generic probe.  Unset means
    # Lean's 200000 default and no `set_option` line in the generated probe.
    max_heartbeats = (_int(crosscheck["max_heartbeats"],
                           "crosscheck.max_heartbeats")
                      if "max_heartbeats" in crosscheck else None)
    if max_heartbeats is not None and max_heartbeats <= 0:
        raise ConfigError("crosscheck.max_heartbeats must be a positive integer")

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

    root = find_repo_root(example_dir)

    netlist_module = _module_name(netlist.get("module"), "netlist.module")
    spec = EMITTERS[emitter]
    if spec.modules and netlist_module not in spec.modules:
        raise ConfigError(
            f"netlist.module {netlist_module!r} is not valid for emitter "
            f"{emitter!r}; expected one of {list(spec.modules)}"
        )
    gen_out_raw = _str(gen.get("out"), "[gen] out")
    gen_out = _project_path(gen_out_raw, example_dir, root, "[gen] out")
    image_raw = _str(netlist.get("image", "data/prim_fifo_d2_w8.json"),
                     "netlist.image")
    netlist_image = _project_path(image_raw, example_dir, root, "[netlist] image")
    crosscheck_target = _str(crosscheck.get("target", name), "crosscheck.target")

    def local(table: dict[str, Any], key: str, default: str, what: str) -> Path:
        return (example_dir / Path(_str(table.get(key, default), what))).resolve()

    cfg = DesignConfig(
        path=cfg_path,
        root=root,
        example_dir=example_dir,
        inputs_root=inputs_root,
        source_base=source_base,
        name=name,
        emitter=emitter,
        top=top,
        sources=sources,
        include_dirs=include_dirs,
        defines=dict(defines),
        params=params,
        frontend=frontend,
        setundef=setundef,
        shims=shims,
        blackbox=blackbox,
        memory_blackbox=memory_blackbox,
        filelists=expanded.files,
        filelist_ignored=expanded.ignored,
        clock_ports=clock_ports,
        reset_port=reset_port,
        reset_active_low=reset_active_low,
        spec=local(lean, "spec", "Spec.lean", "lean.spec"),
        model=local(lean, "model", str(root / "lean/RTLLink/Spec/Gen/PrimFifoD2.lean"), "lean.model"),
        backend=backend,
        allowed_axioms=allowed_axioms,
        netlist_image=netlist_image,
        netlist_image_raw=image_raw,
        netlist_module=netlist_module,
        netlist_sha256=_pin(netlist.get("sha256", PRIM_JSON_SHA256),
                            "netlist.sha256", hex64=True),
        yosys_version=_pin(netlist.get("yosys", "0.71+164"), "netlist.yosys"),
        pipeline=_pin(netlist.get("pipeline", PIN_SENTINEL), "netlist.pipeline"),
        gen_out=gen_out,
        gen_out_raw=gen_out_raw,
        simulator=sim,
        vectors=vectors,
        seed=seed,
        audit_enabled=_bool(audit.get("enabled", True), "audit.enabled"),
        max_mutants=max_mutants,
        vacuity_traces=_int(audit.get("vacuity_traces", DEFAULT_VACUITY_TRACES),
                            "audit.vacuity_traces"),
        emit_templates=_bool(audit.get("emit_templates", True), "audit.emit_templates"),
        contract=local(audit, "contract", "contract.json", "audit.contract"),
        vacuity=local(audit, "vacuity", "audit/vacuity.lean", "audit.vacuity"),
        mutants_dir=local(audit, "mutants_dir", "audit/mutants", "audit.mutants_dir"),
        lean_timeout_s=lean_timeout_s,
        lean_timeout_source=lean_timeout_source,
        audit_jobs=audit_jobs,
        crosscheck_target=crosscheck_target,
        exhaustive_limit=exhaustive_limit,
        words_per_probe=words_per_probe,
        max_heartbeats=max_heartbeats,
        xcheck_enabled=_bool(xcheck.get("enabled", False), "xcheck.enabled"),
        emit_vcd=_bool(xcheck.get("emit_vcd", True), "xcheck.emit_vcd"),
        assume_templates=tuple(
            _str(item, "[sva] assume_templates[]")
            for item in _str_list(sva.get("assume_templates", []),
                                  "[sva] assume_templates")),
        raw=raw,
    )

    # `init` may legitimately produce an unpinned design: parsing it and
    # `doctor` must work, but every image consumer calls require_pinned().
    if cfg.netlist_sha256 != PIN_SENTINEL and not cfg.netlist_image.is_file():
        raise ConfigError(f"netlist image not found: {cfg.netlist_image}")
    cfg.warnings = _config_warnings(raw, cfg)
    return cfg


# ---------------------------------------------------------------------------
# Parameter matrix (issue #57)
# ---------------------------------------------------------------------------

_MATRIX_ID = re.compile(r"[A-Za-z0-9_-]+\Z")
_MATRIX_ENTRY_KEYS = frozenset({
    "id", "params", "image", "sha256", "module", "report", "triage",
    "model", "gen_out",
})


@dataclass(frozen=True)
class MatrixConfig:
    """One swept configuration: an id plus *overrides* of the base design."""

    id: str
    params: dict[str, int]
    image: str | None = None
    sha256: str | None = None
    module: str | None = None
    report: str | None = None
    triage: str | None = None
    # Issue #156 Task 3: per-config generated Lean model and [gen] out path.
    # Kept optional so pre-existing [matrix] declarations keep the exact same
    # projection (and Matrix.sha256) byte-for-byte.
    model: str | None = None
    gen_out: str | None = None

    def projection(self) -> dict[str, Any]:
        """The digest-bound declaration of this configuration."""
        out = {
            "id": self.id,
            "params": dict(self.params),
            "image": self.image,
            "sha256": self.sha256,
            "module": self.module,
            "report": self.report,
            "triage": self.triage,
        }
        if self.model is not None:
            out["model"] = self.model
        if self.gen_out is not None:
            out["gen_out"] = self.gen_out
        return out


@dataclass(frozen=True)
class Matrix:
    """Validated ``[matrix]`` declaration read from a design.toml."""

    path: Path
    example_dir: Path
    configs: tuple[MatrixConfig, ...]
    sha256: str  # canonical hash of the declared configurations

    def projection(self) -> dict[str, Any]:
        return {"configs": [entry.projection() for entry in self.configs]}


def _matrix_relative(raw: Any, example_dir: Path, what: str) -> str:
    """A normalised path inside the design directory; no absolute escape."""
    text = _str(raw, what)
    relative = Path(text)
    if relative.is_absolute():
        raise ConfigError(f"{what} must be relative to the design directory: {text}")
    base = example_dir.resolve()
    resolved = (base / relative).resolve()
    if not resolved.is_relative_to(base) or resolved == base:
        raise ConfigError(f"{what} must name a file inside {base}: {text}")
    return resolved.relative_to(base).as_posix()


def load_matrix(path: str | Path) -> Matrix:
    """Read and validate the ``[matrix]`` table of *path* (issue #57).

    An absent or malformed declaration is a config error (CLI exit 2).  Every
    entry is an override of the base ``[design]``/``[netlist]``: only declared
    keys are honoured, unknown keys are rejected rather than silently ignored,
    and the whole declaration is bound by ``Matrix.sha256`` so a matrix gate
    cannot outlive an edited sweep without being re-run.
    """
    cfg_path = Path(path).resolve()
    if not cfg_path.is_file():
        raise ConfigError(f"no such configuration file: {cfg_path}")
    try:
        raw = tomllib.loads(cfg_path.read_text(encoding="utf-8"))
    except OSError as exc:
        raise ConfigError(f"cannot read configuration file: {cfg_path}: {exc}") from exc
    except (UnicodeDecodeError, tomllib.TOMLDecodeError) as exc:
        raise ConfigError(f"{cfg_path}: invalid TOML: {exc}") from exc
    table = _table(raw, "matrix")
    entries = table.get("configs")
    if not isinstance(entries, list) or not entries:
        raise ConfigError("[matrix].configs must be a non-empty array of tables")

    example_dir = cfg_path.parent
    configs: list[MatrixConfig] = []
    ids: set[str] = set()
    for index, item in enumerate(entries):
        where = f"[matrix].configs[{index}]"
        if not isinstance(item, dict):
            raise ConfigError(f"{where} must be a table")
        unknown = sorted(set(item) - _MATRIX_ENTRY_KEYS)
        if unknown:
            raise ConfigError(f"{where} has unknown key(s): {', '.join(unknown)}")
        cid = item.get("id")
        if not isinstance(cid, str) or not _MATRIX_ID.fullmatch(cid):
            raise ConfigError(f"{where}.id must match [A-Za-z0-9_-]+, got {cid!r}")
        if cid in ids:
            raise ConfigError(f"[matrix].configs has duplicate id {cid!r}")
        ids.add(cid)
        params = item.get("params")
        if not isinstance(params, dict) or not params:
            raise ConfigError(f"{where}.params must be a non-empty table")
        values = {key: _int(value, f"{where}.params.{key}")
                  for key, value in params.items()}
        image = (_matrix_relative(item["image"], example_dir, f"{where}.image")
                 if "image" in item else None)
        sha = item.get("sha256")
        if "sha256" in item:
            sha = _str(sha, f"{where}.sha256")
            if not _HEX64.fullmatch(sha):
                raise ConfigError(f"{where}.sha256 must be 64 hex digits, got {sha!r}")
        module = (_module_name(item["module"], f"{where}.module")
                  if "module" in item else None)
        report = (_matrix_relative(item["report"], example_dir, f"{where}.report")
                  if "report" in item else None)
        triage = (_matrix_relative(item["triage"], example_dir, f"{where}.triage")
                  if "triage" in item else None)
        model = (_matrix_relative(item["model"], example_dir, f"{where}.model")
                 if "model" in item else None)
        gen_out = (_matrix_relative(item["gen_out"], example_dir, f"{where}.gen_out")
                   if "gen_out" in item else None)
        configs.append(MatrixConfig(id=cid, params=values, image=image, sha256=sha,
                                    module=module, report=report, triage=triage,
                                    model=model, gen_out=gen_out))
    declaration = {"configs": [entry.projection() for entry in configs]}
    digest = hashlib.sha256(json.dumps(declaration, sort_keys=True,
                                       separators=(",", ":"),
                                       ensure_ascii=False).encode("utf-8")).hexdigest()
    return Matrix(path=cfg_path, example_dir=example_dir,
                  configs=tuple(configs), sha256=digest)
