"""Command-line entry point for rtllink.

Exit-code contract: ``0`` all steps resolved PASS/SKIP, ``1`` at least one
FAIL/ERROR, ``2`` configuration or argument error, ``3`` no failure but at
least one unresolved TIMEOUT/UNKNOWN step (never a PASS).
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import sys
import tempfile
import time
import traceback
from pathlib import Path
from types import SimpleNamespace
from typing import Any, Callable

from . import bv_decide_cex as bvcex_mod
from . import ci_formats as ci_formats_mod
from . import equivalence as equivalence_mod
from . import report as report_mod
from . import signoff as signoff_mod
from . import sva as sva_mod
from . import yosys as yosys_mod
from .config import (
    ConfigError,
    DEFAULT_LEAN_TIMEOUT,
    EMITTERS,
    MAX_AUDIT_JOBS,
    MAX_LEAN_TIMEOUT,
    assert_gen_out_safe,
    assert_image_out_safe,
    find_repo_root,
    find_repo_root_or_none,
    is_unpinned,
    load_config,
    load_matrix,
    require_pinned,
)
from .design_toml import patch_values
from .emit_lean import Refusal

STEP_ORDER = ("inventory", "gen", "crosscheck", "audit", "xcheck")

# Shape / decoding errors while reading a declared input are configuration
# errors, never raw tracebacks.  The input layers normalise them at the source;
# this tuple documents the shared contract for the CLI boundary as well.
_INPUT_SHAPE_ERRORS = (json.JSONDecodeError, UnicodeDecodeError,
                       KeyError, TypeError, AttributeError, IndexError)


def one_line(exc: BaseException) -> str:
    """Fold CR/LF into spaces so the canonical message is always one line."""
    return " ".join(str(exc).split()) or type(exc).__name__


def format_error(exc: BaseException) -> str:
    """Canonical message shared by single commands, check steps and reports."""
    body = one_line(exc)
    if isinstance(exc, (ConfigError, Refusal)):
        return f"error: {body}"
    return f"error: {type(exc).__name__}: {body}"


def error_kind(exc: BaseException) -> str:
    """``config`` (bad input / arguments → exit 2) or ``runtime`` (→ exit 1)."""
    return "config" if isinstance(exc, (ConfigError, Refusal)) else "runtime"


def config_warnings(cfg: Any) -> list[str]:
    """Diagnostics assembled once by load_config() (issue #11)."""
    return list(getattr(cfg, "warnings", ()))


def with_warnings(payload: dict[str, Any], cfg: Any) -> dict[str, Any]:
    """Add warnings to a single-command JSON payload, leaving stdout one JSON."""
    result = dict(payload)
    result["warnings"] = config_warnings(cfg)
    return result


def _source_hint(detail: dict[str, Any]) -> str | None:
    """RTL locations attached to a failing step, as a short canonical suffix."""
    sources = detail.get("sources") or []
    parts = [f"{item['name']}={item['src']}" for item in sources[:3]
             if isinstance(item, dict) and item.get("src")]
    return ", ".join(parts) or None


def _print_failure_sources(detail: dict[str, Any], label: str) -> None:
    """One canonical stderr line when a FAIL carries Yosys ``src`` locations.

    Steps mocked without source locations keep stderr empty (issue #8 / #10).
    """
    hint = _source_hint(detail)
    if hint:
        print(f"error: {label} [src: {hint}]", file=sys.stderr)


def print_warnings(cfg: Any) -> None:
    """Human mode: one ``warning:`` line per diagnostic on stderr, success only."""
    for warning in config_warnings(cfg):
        print(warning, file=sys.stderr)


def print_failure_summary(failures: list[str], limit: int = 5) -> None:
    """Human mode: total failure count, then at most *limit* FAIL lines.

    Only stdout is truncated; the JSON payload still carries every failure.
    """
    n = len(failures)
    if not n:
        return
    suffix = f" (showing first {limit})" if n > limit else ""
    print(f"  {n} failure{'s' if n != 1 else ''}{suffix}:")
    for failure in failures[:limit]:
        print(f"  FAIL {failure}")


def report_error(exc: BaseException) -> int:
    """Print the canonical line first; a traceback only in RTLLINK_DEBUG mode."""
    print(format_error(exc), file=sys.stderr)
    if os.environ.get("RTLLINK_DEBUG") == "1":
        traceback.print_exception(type(exc), exc, exc.__traceback__,
                                  file=sys.stderr)
    return 2 if error_kind(exc) == "config" else 1


def _missing_config_message(root: Path) -> str:
    """Issue #113: name the next action when no default design.toml resolves.

    A source checkout owns a bundled example, while a standalone PyPI wheel
    owns nothing but the CLI.  Both cases stay a ``ConfigError`` (exit 2) with
    an empty stdout; only the guidance differs.
    """
    if find_repo_root_or_none(Path(__file__).resolve()) is not None:
        example = root / "examples" / "prim_fifo_sync" / "design.toml"
        return (
            "no design.toml found; source checkout: pass the bundled example "
            f"`rtllink doctor {_display_config_path(example)}` "
            "(or `rtllink init <dir>` for a new project)"
        )
    return (
        "no design.toml found; standalone PyPI wheel: run "
        "`rtllink init <dir>`, then `rtllink doctor <dir>/design.toml`"
    )


def _default_config() -> Path:
    cwd = Path.cwd()
    for candidate in (cwd / "design.toml",
                      cwd / "examples/prim_fifo_sync/design.toml"):
        if candidate.is_file():
            return candidate
    # Last resort: the repository containing this file.
    root = Path(__file__).resolve().parents[2]
    candidate = root / "examples/prim_fifo_sync/design.toml"
    if candidate.is_file():
        return candidate
    raise ConfigError(_missing_config_message(root))


def _load(path: str | Path | None) -> Any:
    return load_config(path or _default_config())


def _display_config_path(path: Path) -> str:
    """Show a resolved config relative to cwd when possible, absolute otherwise."""
    relative = os.path.relpath(path, Path.cwd())
    if relative == ".." or relative.startswith(".." + os.sep):
        return str(path)
    return relative


_SV_IDENTIFIER = re.compile(r"[A-Za-z_][A-Za-z0-9_]*\Z")


def _sv_identifier(text: str) -> str:
    """Directory name → SystemVerilog identifier (issue #6 §2)."""
    name = re.sub(r"[^A-Za-z0-9_]", "_", text)
    name = re.sub(r"_+", "_", name)
    if name[:1].isdigit():
        name = "_" + name
    if not re.search(r"[A-Za-z0-9]", name) or not _SV_IDENTIFIER.fullmatch(name):
        raise ConfigError(f"cannot derive a SystemVerilog identifier from {text!r}")
    return name


def _explicit_top(value: str) -> str:
    """An explicit ``--top`` must already be an identifier; never rewrite it."""
    if not _SV_IDENTIFIER.fullmatch(value):
        raise ConfigError(f"--top must be a valid SystemVerilog identifier, got {value!r}")
    return value


def _module_from_top(top: str) -> str:
    return "".join(part[:1].upper() + part[1:] for part in top.split("_"))


def _atomic_write(path: Path, text: str) -> None:
    """Write *text* through a same-directory temp file + fsync + replace."""
    if path.is_symlink():
        raise ConfigError(f"refusing to write through a symlink: {path}")
    fd, raw = tempfile.mkstemp(prefix=f".{path.name}.", suffix=".tmp",
                               dir=path.parent)
    tmp = Path(raw)
    try:
        with os.fdopen(fd, "w", encoding="utf-8", newline="") as fh:
            fh.write(text)
            fh.flush()
            os.fsync(fh.fileno())
        if path.exists():
            os.chmod(tmp, path.stat().st_mode & 0o777)
        os.replace(tmp, path)
    finally:
        if tmp.exists():
            tmp.unlink()


def _synth_module(cfg: Any, modules: Any) -> str:
    """Pick one netlist module from a synthesized JSON, never guess silently."""
    if not isinstance(modules, dict) or not modules:
        raise ConfigError("synthesized netlist has no modules")
    if cfg.netlist_module in modules:
        module = cfg.netlist_module
    elif len(modules) == 1:
        module = next(iter(modules))
    else:
        raise ConfigError(
            f"ambiguous synthesized modules {sorted(modules)}; set netlist.module "
            "in design.toml"
        )
    if not _SV_IDENTIFIER.fullmatch(module):
        raise ConfigError(f"synthesized module name is not an identifier: {module!r}")
    spec = EMITTERS[cfg.emitter]
    if spec.modules and module not in spec.modules:
        # A runtime result that contradicts a known emitter is a failed synth
        # (exit 1), not a permission to rewrite that emitter's configuration.
        raise RuntimeError(
            f"synthesized module {module!r} is not valid for emitter "
            f"{cfg.emitter!r}; expected one of {list(spec.modules)}"
        )
    return module


def _timed(name: str, fn: Callable[[], dict[str, Any]]) -> report_mod.StepResult:
    started = time.monotonic()
    try:
        detail = fn()
    except Exception as exc:  # noqa: BLE001 - the CLI must not crash on a bad netlist
        return report_mod.StepResult(
            name, report_mod.ERROR, message=format_error(exc),
            error_kind=error_kind(exc), exception=exc,
            elapsed_s=time.monotonic() - started,
        )
    if detail.get("status") == "SKIP":
        return report_mod.StepResult(
            name, report_mod.SKIP, detail=detail,
            message=str(detail.get("message", "")),
            elapsed_s=time.monotonic() - started,
        )
    # An audit that ran but could not decide is neither PASS nor FAIL.
    if detail.get("status") in report_mod.UNRESOLVED:
        status = detail["status"]
    else:
        status = report_mod.PASS if detail.get("ok", detail.get("pass", True)) else report_mod.FAIL
    message = str(detail.get("message", ""))
    if not message:
        if "mutants_killed" in detail:
            vacuity = detail.get("vacuity_status") or (
                "OK" if detail.get("vacuity_ok") else "FAIL")
            evaluated = detail.get("mutants_evaluated", detail["mutants_total"])
            message = (f"vacuity={vacuity}, "
                       f"mutants={detail['mutants_killed']}/{evaluated} killed")
        elif "checks" in detail:
            message = f"{detail['checks']} checks"
    if status == report_mod.FAIL:
        failures = detail.get("failures") or detail.get("errors") or []
        if failures:
            message = (message + "; " if message else "") + "; ".join(
                str(f) for f in failures[:3]
            )
    return report_mod.StepResult(name, status, detail=detail, message=message,
                                 elapsed_s=time.monotonic() - started)


def _skip(name: str, message: str,
          detail: dict[str, Any] | None = None) -> report_mod.StepResult:
    return report_mod.StepResult(name, report_mod.SKIP,
                                 detail=detail if detail is not None else {},
                                 message=message)


# ---------------------------------------------------------------------------
# Individual commands
# ---------------------------------------------------------------------------

def _doctor_contract_state(cfg: Any) -> tuple[dict[str, Any] | None, str | None]:
    """Read contract.json for guidance only; doctor never fails on it."""
    path = Path(cfg.contract)
    if not path.is_file():
        return None, "missing"
    try:
        value = json.loads(path.read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError):
        return None, "invalid"
    if not isinstance(value, dict):
        return None, "invalid"
    return value, None


def _has_todo_placeholder(value: Any) -> bool:
    if isinstance(value, str):
        return bool(re.match(r"\s*TODO\s*:", value, re.IGNORECASE))
    if isinstance(value, dict):
        return any(_has_todo_placeholder(item) for item in value.values())
    if isinstance(value, list):
        return any(_has_todo_placeholder(item) for item in value)
    return False


def _is_bundled_example(cfg: Any) -> bool:
    """True for the repository's checked-in ``examples/`` reference designs.

    Complete bundled examples ship their checked-in evidence and are covered
    by test_doctor_default's exact human-output assertion, so their evidence
    gate guidance stays empty.  Custom designs (outside ``<root>/examples``)
    always receive the required-evidence attachment next step.
    """
    try:
        examples = (Path(cfg.root) / "examples").resolve()
        return Path(cfg.example_dir).resolve().is_relative_to(examples)
    except (OSError, AttributeError, ValueError):
        return False


def _doctor_onboarding(cfg: Any, info: dict[str, Any]) -> tuple[list[str], list[str]]:
    """Additive next-step and boundary guidance for custom-RTL onboarding.

    Display-only: it never changes doctor's exit code, notes, warnings or
    existing JSON keys.  Complete bundled designs (e.g. prim_fifo_sync) keep
    empty lists, preserving the exact human-output contract covered by
    test_doctor_default.
    """
    steps: list[str] = []
    boundaries: list[str] = []

    missing_sources: list[str] = []
    stub_sources: list[str] = []
    for source in cfg.sources:
        path = Path(source)
        if not path.is_absolute():
            path = cfg.source_base / path
        if not path.is_file():
            missing_sources.append(source)
            continue
        try:
            head = path.read_text(encoding="utf-8", errors="replace")[:4096]
        except OSError:
            head = ""
        if "Generated by `rtllink init`" in head or "TODO: describe the block" in head:
            stub_sources.append(source)
    if missing_sources:
        steps.append(
            "place RTL source(s) " + ", ".join(missing_sources)
            + " (or update [design] sources/filelist in design.toml)"
        )
    elif stub_sources:
        steps.append(
            "replace the generated RTL stub " + ", ".join(stub_sources)
            + " with your block RTL"
        )
    if cfg.emitter == "none":
        steps.append(
            'set [design] emitter = "generic" in design.toml for automatic Lean '
            'model generation (emitter="none" makes gen SKIP)'
        )
    if is_unpinned(cfg):
        steps.append(
            "run `rtllink synth design.toml`, then `rtllink inventory design.toml`, "
            "`rtllink gen design.toml`, and "
            "`rtllink check --no-report --no-write design.toml`"
        )
    if "lean (via lake env)" in info.get("missing_core", ()):
        steps.append(
            "install Lean 4 via elan (see docs/getting-started/installation.md) "
            "before gen/crosscheck/audit/signoff"
        )

    contract, contract_error = _doctor_contract_state(cfg)
    declared = contract.get("signoff") if isinstance(contract, dict) else None
    declared = declared if isinstance(declared, dict) else {}
    repair_contract = contract_error is not None or (
        contract is not None and _has_todo_placeholder(contract))
    required_steps = declared.get("required_steps", [])
    if isinstance(required_steps, list):
        if "audit" in required_steps and not cfg.audit_enabled:
            steps.append(
                "enable [audit] enabled = true and provide audit/vacuity.lean "
                "+ audit/mutants/*.lean before signoff --gate (or declare audit "
                "as SKIP in contract.signoff.skipped_steps)"
            )
        if "xcheck" in required_steps and not cfg.xcheck_enabled:
            steps.append(
                "enable [xcheck] enabled = true before signoff --gate (or declare "
                "xcheck as SKIP in contract.signoff.skipped_steps)"
            )
    if repair_contract:
        if contract_error == "missing":
            steps.append(
                "create contract.json with non_claims and signoff.required_steps/"
                "skipped_steps (audit and signoff --gate read it)"
            )
        elif contract_error == "invalid":
            steps.append("fix contract.json: it is not a valid JSON object")
        else:
            steps.append(
                "complete contract.json: replace every TODO placeholder (title, "
                "nl_spec, formal.statement, skipped_steps reason, non_claims)"
            )
        gate_flags = []
        if declared.get("lean_equivalence_required") is True:
            gate_flags.append("--lean-equiv <RESULT_JSON>")
        if declared.get("sva_evidence_required") is True:
            gate_flags.append("--sva-evidence <RESULT_JSON>")
        if declared.get("sva_lean_required") is True:
            gate_flags.append("--sva-lean <RESULT_JSON>")
        flag_text = (" " + " ".join(gate_flags)) if gate_flags else ""
        steps.append(
            f"after check passes, run `rtllink signoff design.toml --gate"
            f"{flag_text}` then `rtllink verify-signoff signoff.json`"
        )
    else:
        bundled = _is_bundled_example(cfg)
        if declared.get("lean_equivalence_required") is True:
            theorem = declared.get("lean_equivalence_theorem")
            module = declared.get("lean_equivalence_module")
            if not theorem or not module:
                steps.append(
                    "declare contract.signoff.lean_equivalence_theorem/module, "
                    "then attach kernel-checked evidence with "
                    "`rtllink signoff design.toml --gate --lean-equiv <RESULT_JSON>`"
                )
            elif not bundled:
                steps.append(
                    "contract requires kernel-checked Lean equivalence evidence "
                    f"({theorem} @ {module}): attach a reviewed "
                    "rtllink.lean-equivalence result with "
                    "`rtllink signoff design.toml --gate --lean-equiv <RESULT_JSON>` "
                    "then `rtllink verify-signoff signoff.json`"
                )
        if declared.get("sva_evidence_required") is True:
            steps.append(
                "contract requires external SVA evidence: run SBY (or another "
                "external tool) on the same RTL/params, commit a kind="
                "rtllink.sva-evidence result JSON + log, then attach "
                "`rtllink signoff design.toml --gate --sva-evidence <RESULT_JSON>` "
                "(or declare a reviewed non-goal with --sva-waiver when not required)"
            )
        if declared.get("sva_lean_required") is True:
            steps.append(
                "contract requires direct SVA->Lean fixture evidence: attach "
                "the reviewed rtllink.sva-lean-proof result with "
                "`rtllink signoff design.toml --gate --sva-lean <RESULT_JSON>` "
                "then `rtllink verify-signoff signoff.json`"
            )

    boundaries = _doctor_boundaries(cfg)
    return steps, boundaries


def _doctor_boundaries(cfg: Any) -> list[str]:
    """Read-only boundary hints from a pinned netlist image (no tools run)."""
    if is_unpinned(cfg) or not Path(cfg.netlist_image).is_file():
        return []
    try:
        payload = json.loads(Path(cfg.netlist_image).read_text(encoding="utf-8"))
    except (OSError, UnicodeDecodeError, json.JSONDecodeError):
        return []
    modules = payload.get("modules") if isinstance(payload, dict) else None
    if not isinstance(modules, dict) or not modules:
        return []
    mod = modules.get(cfg.netlist_module)
    if not isinstance(mod, dict):
        if len(modules) != 1:
            return []
        mod = next(iter(modules.values()))
    cells = mod.get("cells")
    if not isinstance(cells, dict):
        return []
    from . import cell_semantics as cs

    declared_mem = set(getattr(cfg, "memory_blackbox", ()) or ())
    declared_bb = set(getattr(cfg, "blackbox", ()) or ())
    unsupported: set[str] = set()
    undeclared_mem: set[str] = set()
    undeclared_bb: set[str] = set()
    xz_constants: set[str] = set()
    clocks: dict[tuple[str, ...], list[str]] = {}
    nonrising: set[str] = set()

    def _binary(value: Any) -> int | None:
        if isinstance(value, bool):
            return int(value)
        if isinstance(value, int):
            return value
        if isinstance(value, str) and value and set(value) <= {"0", "1"}:
            return int(value, 2)
        return None

    for name, cell in sorted(cells.items()):
        if not isinstance(cell, dict):
            continue
        ctype = cell.get("type")
        if isinstance(ctype, str):
            if cs.is_memory(ctype):
                if ctype not in declared_mem:
                    undeclared_mem.add(ctype)
            elif ctype.startswith("$"):
                if ctype not in cs.ACCEPTED_CELLS and ctype not in cs.METADATA_CELLS:
                    unsupported.add(ctype)
            elif ctype not in declared_bb:
                undeclared_bb.add(ctype)
        connections = cell.get("connections")
        if not isinstance(connections, dict):
            connections = {}
        for bits in connections.values():
            if not isinstance(bits, list):
                continue
            for bit in bits:
                if isinstance(bit, str) and bit not in ("0", "1"):
                    xz_constants.add(bit)
        if ctype in cs.SEQ_CELLS:
            clk = connections.get("CLK")
            if isinstance(clk, list) and clk:
                key = tuple(str(bit) for bit in clk)
                clocks.setdefault(key, []).append(str(name))
            parameters = cell.get("parameters")
            if isinstance(parameters, dict) and "CLK_POLARITY" in parameters:
                polarity = _binary(parameters.get("CLK_POLARITY"))
                if polarity is not None and polarity != 1:
                    nonrising.add(str(name))

    hints: list[str] = []
    if unsupported:
        names = ", ".join(sorted(unsupported)[:4])
        hints.append(
            f"unsupported cell boundary: {names} is outside the generic "
            "two-state cell table — see docs/cell_coverage.md; extend "
            "cell_semantics.py with table+test+corpus, or move the property to "
            "external SBY and attach `--sva-evidence` / another tool"
        )
    if len(clocks) > 1:
        hints.append(
            "multi-clock boundary: multiple clock domains "
            f"({len(clocks)}) are outside the single-clock generic emitter — "
            "split by clock domain or use external SBY with `--sva-evidence`; "
            "see docs/cell_coverage.md"
        )
    if nonrising:
        hints.append(
            "clock-edge boundary: non-rising-edge sequential cell(s) "
            + ", ".join(sorted(nonrising)[:3])
            + " are outside the generic emitter's rising-edge scope; see "
            "docs/cell_coverage.md and use external SBY/`--sva-evidence`"
        )
    if undeclared_mem:
        names = ", ".join(sorted(undeclared_mem)[:4])
        hints.append(
            f"memory boundary: undeclared memory cell(s) {names} — declare "
            "`[design] memory_blackbox = [\"mem\"]` for an abstract read-data "
            "port (no held-value claim) or use external SBY/`--sva-evidence`; "
            "see docs/cell_coverage.md"
        )
    if undeclared_bb:
        names = ", ".join(sorted(undeclared_bb)[:4])
        hints.append(
            f"blackbox boundary: non-$ cell(s) {names} are not declared — add "
            "them to `[design] blackbox` (`design.blackbox = [...]`) for "
            "abstraction, or use an external tool; see docs/cell_coverage.md"
        )
    if xz_constants:
        names = ", ".join(sorted(xz_constants)[:4])
        hints.append(
            f"X/Z boundary: connection constant(s) {names} are not two-valued — "
            "if zero is intended, re-synth with `rtllink synth --setundef-zero` "
            "or `[design] setundef = \"zero\"`; otherwise treat four-valued "
            "behaviour as out of scope and use external SBY/`--sva-evidence`; "
            "see docs/cell_coverage.md"
        )
    return hints


def cmd_doctor(args: argparse.Namespace) -> int:
    config_path = getattr(args, "config_opt", None) or getattr(args, "config", None)
    # Resolve/load first: a missing default config must fail before any output.
    cfg = _load(config_path)                  # None → _default_config()
    info = yosys_mod.doctor(cfg)
    shown = _display_config_path(cfg.path)
    info["design_toml"] = shown
    if is_unpinned(cfg):
        # An unpinned design is valid before `rtllink synth`: doctor reports
        # the environment as healthy and points at the pinning step, while
        # inventory/gen/crosscheck keep refusing it (exit 2).
        info["notes"] = [n for n in info["notes"] if "pinned netlist image" not in n]
        info["notes"].append(
            "pinned image: UNPINNED — run `rtllink synth` before "
            "inventory/gen/crosscheck"
        )
        info["ok"] = not info["missing_core"]
    next_steps, boundary_hints = _doctor_onboarding(cfg, info)
    info["next_steps"] = next_steps
    info["boundary_hints"] = boundary_hints
    if args.json:
        print(json.dumps(with_warnings(info, cfg), indent=2, ensure_ascii=False))
    else:
        print(f"checking design.toml: {shown}")
        for tool in info["tools"]:
            mark = "ok" if tool["found"] else ("MISSING" if tool["required"] else "skip")
            print(f"{tool['name']:<20} {mark:<8} {tool['version']}")
        for note in info["notes"]:
            print(f"  - {note}")
        for step in next_steps:
            print(f"  next: {step}")
        for hint in boundary_hints:
            print(f"  boundary: {hint}")
        print_warnings(cfg)
    return 0 if info["ok"] else 1


def _put(path: Path, text: str, *, force: bool) -> None:
    """Write a template, or keep the user's copy (even under --force)."""
    if path.exists() and not force:
        print(f"kept existing {path}")
        return
    path.write_text(text, encoding="utf-8")
    print(f"wrote {path}")


def _put_scaffold(path: Path, text: str) -> None:
    """User-owned scaffold: never overwritten, including by --force."""
    _put(path, text, force=False)


def cmd_init(args: argparse.Namespace) -> int:
    target = Path(args.dir).resolve()
    name = target.name                      # display label: hyphens are legal
    top = _explicit_top(args.top) if args.top is not None else _sv_identifier(name)
    namespace = _sv_identifier(name)        # generated Spec namespace only
    module_name = _module_from_top(top)

    # The bundled lean/ tree is read-only for the CLI (§12.2).  Refuse before
    # creating a single directory so the generated config stays readable.
    root = find_repo_root(target)
    repo_lean = (root / "lean").resolve()
    if target.is_relative_to(repo_lean):
        raise ConfigError(f"init must not write into the repository's lean/ tree: {target}")

    config_path = target / "design.toml"
    if config_path.exists() and not args.force:
        print(f"error: {config_path} exists (use --force)", file=sys.stderr)
        return 2

    target.mkdir(parents=True, exist_ok=True)
    for sub in ("rtl", "data", "gen", "audit", "audit/mutants"):
        (target / sub).mkdir(parents=True, exist_ok=True)

    config = f'''# Generated by `rtllink init {name}`.  Review before running.
[design]
name = "{name}"                 # display label only; hyphens allowed here
emitter = "none"                # no known law / no generator yet
top = "{top}"                   # SystemVerilog identifier
sources = ["rtl/{top}.sv"]
include_dirs = ["rtl"]
defines = {{}}
params = {{}}
frontend = "yosys"              # the stub needs no shims
shims = []

[clock]
ports = ["clk_i"]

[reset]
port = "rst_ni"
active_low = true

[lean]
spec = "Spec.lean"
model = "gen/{module_name}.lean"    # own gen/, never the bundled lean/ tree
backend = "decide"
allowed_axioms = ["propext", "Classical.choice", "Quot.sound"]

[netlist]
image = "data/{top}.json"
module = "{top}"                # normalized top; "none" accepts any identifier
sha256 = "unpinned"
yosys = "unpinned"
pipeline = "unpinned"

[gen]
out = "gen/{module_name}.lean"       # required in #7, relative + project-local

[crosscheck]
simulator = "python"
vectors = 2000
seed = 1
target = "none"                 # no contract yet -> explicit SKIP (never a silent PASS)

[audit]
enabled = false                 # no vacuity/mutants yet -> SKIP
max_mutants = 64
vacuity_traces = 3
contract = "contract.json"
vacuity = "audit/vacuity.lean"
mutants_dir = "audit/mutants"

[xcheck]
enabled = false
emit_vcd = true
'''
    spec = (
        "-- Generated by `rtllink init`.  State the claim for this block here.\n"
        "import RTLLink.Machine\n\n"
        f"namespace {namespace}.Spec\n\n"
        f"end {namespace}.Spec\n"
    )
    rtl = f'''// Generated by `rtllink init`.  Replace the body; keep the module name in sync
// with design.top / netlist.module in design.toml.
module {top} (
  input  logic clk_i,
  input  logic rst_ni,
  output logic q_o
);
  logic q;
  // TODO: describe the block's real state and next-state logic here.
  always_ff @(posedge clk_i or negedge rst_ni) begin
    if (!rst_ni) q <= 1'b0;
    else        q <= q;
  end
  assign q_o = q;
endmodule
'''
    contract = {
        "task_id": name,
        "title": f"TODO: describe the claim for {name}",
        "nl_spec": (
            "TODO: state this block's natural-language specification here "
            "before enabling audit."
        ),
        "formal": {
            "statement": "TODO: state the theorem to be proved for this block here.",
        },
        "acceptance": {"build": True, "no_sorry": True, "no_custom_axiom": True},
        "budget": {"max_rounds": 8, "max_wall_min": 240},
        # Issue #87: sign-off is a contract worksheet, not a hidden default.
        # TODO entries are deliberately explicit: replace them before --gate.
        "signoff": {
            "required_steps": ["inventory", "gen", "crosscheck", "audit"],
            "skipped_steps": [
                {
                    "step": "xcheck",
                    "status": "SKIP",
                    "reason": "TODO: state why X checking is out of scope for this block",
                },
            ],
            "required_independent_mutants": 1,
        },
        "non_claims": [
            "TODO: state one non-goal of this block (e.g. no multi-clock or X propagation)",
        ],
    }

    _put(config_path, config, force=args.force)
    _put(target / "Spec.lean", spec, force=args.force)
    _put_scaffold(target / "rtl" / f"{top}.sv", rtl)
    _put_scaffold(target / "contract.json",
                  json.dumps(contract, indent=2, ensure_ascii=False) + "\n")
    print("next: rtllink synth design.toml, then rtllink check --no-write design.toml")
    print("  (optional) rtllink doctor design.toml   # unpinned でも exit 0")
    return 0


def _guess_ports(target: Path, top: str) -> tuple[str, str]:
    clock, reset = "clk_i", "rst_ni"
    for source in sorted((target / "rtl").glob("*.sv")) + sorted(target.glob("*.sv")):
        text = source.read_text(encoding="utf-8", errors="replace")
        for line in text.splitlines():
            low = line.lower()
            if "input" in low and "clk" in low and clock == "clk_i":
                for token in line.replace(",", " ").split():
                    if "clk" in token.lower() and not token.startswith("//"):
                        clock = token.strip(";,()")
                        break
            if "input" in low and "rst" in low and reset == "rst_ni":
                for token in line.replace(",", " ").split():
                    if "rst" in token.lower() and not token.startswith("//"):
                        reset = token.strip(";,()")
                        break
    return clock, reset


def _pin_string(value: Any, what: str) -> str:
    """Validate a pin value before writing it into design.toml."""
    if not isinstance(value, str) or not value.strip():
        raise RuntimeError(f"{what} is empty; refusing to pin")
    text = value.strip()
    if "\n" in text or "\r" in text:
        raise ConfigError(f"{what} must not contain a newline")
    return text


def cmd_synth(args: argparse.Namespace) -> int:
    """Generate and atomically pin a netlist image (issue #6 §3)."""
    cfg = _load(args.config)
    assert_image_out_safe(cfg)          # same project guard as [gen] out
    if cfg.path.is_symlink():
        raise ConfigError(f"refusing to patch a symlinked design.toml: {cfg.path}")
    image = cfg.netlist_image
    image.parent.mkdir(parents=True, exist_ok=True)
    fd, raw = tempfile.mkstemp(prefix=f".{image.name}.", suffix=".tmp",
                               dir=image.parent)
    os.close(fd)
    tmp: Path | None = Path(raw)
    try:
        info = yosys_mod.synthesize(
            cfg, tmp, pipeline_path=cfg.netlist_image_raw,
            setundef="zero" if getattr(args, "setundef_zero", False) else None)
        try:
            data = json.loads(tmp.read_text(encoding="utf-8"))
        except (OSError, UnicodeDecodeError, json.JSONDecodeError) as exc:
            raise ConfigError(f"synthesized JSON is invalid: {exc}") from exc
        module = _synth_module(cfg, data.get("modules") if isinstance(data, dict) else None)
        sha = hashlib.sha256(tmp.read_bytes()).hexdigest()
        version = _pin_string(info.get("yosys_version") if isinstance(info, dict) else None,
                              "yosys --version")
        pipeline = _pin_string(info.get("pipeline") if isinstance(info, dict) else None,
                               "pipeline")
        os.replace(tmp, image)          # atomic image placement
        tmp = None
        patched = patch_values(
            cfg.path.read_text(encoding="utf-8"),
            "netlist",
            {"module": module, "sha256": sha, "yosys": version, "pipeline": pipeline},
        )
        _atomic_write(cfg.path, patched)
    except RuntimeError as exc:
        message = f"synth: {one_line(exc)}"
        if "yosys" in str(exc).lower() and "install yosys" not in message:
            message += "; install yosys or use a checked-in pinned image"
        print(f"error: {message}", file=sys.stderr)
        if os.environ.get("RTLLINK_DEBUG") == "1":
            traceback.print_exception(type(exc), exc, exc.__traceback__,
                                      file=sys.stderr)
        return 1
    finally:
        if tmp is not None and tmp.exists():
            tmp.unlink()

    if args.json:
        print(json.dumps(with_warnings({
            "image": cfg.netlist_image_raw, "module": module, "sha256": sha,
            "yosys": version, "pipeline": pipeline,
        }, cfg), indent=2, ensure_ascii=False))
    else:
        print(f"synth: wrote {cfg.netlist_image_raw} (module={module}, "
              f"sha256={sha}, yosys={version})")
        print("pinned design.toml: netlist.module/sha256/yosys/pipeline  "
              "(other keys unchanged)")
        print("next: rtllink inventory design.toml, "
              "then rtllink check --no-write design.toml")
        print_warnings(cfg)
    return 0


def cmd_spec(args: argparse.Namespace) -> int:
    """SVA-first spec input: .sv/.sva -> Lean + bv_decide + vacuity + mutants.

    Issue #72.  No Lean is run here: the ordinary ``audit`` evaluates the
    generated vacuity witness and mutants, so the exit-code contract stays
    unchanged.  ``--json`` always prints exactly one object.
    """
    source = Path(args.sva).resolve()
    try:
        doc = sva_mod.parse(source)
        sha = hashlib.sha256(source.read_bytes()).hexdigest()
    except OSError as exc:
        raise ConfigError(f"cannot read SVA input {source}: {exc}") from exc

    config_arg = getattr(args, "config", None)
    cfg = _load(config_arg) if config_arg else None
    # Issue #165 item 3: config declarations first, then CLI instantiations in
    # order.  Expansion and validation happen before any generated file or
    # design.toml rewrite is written; empty templates keep the old parse.
    template_specs = [
        *(cfg.assume_templates if cfg is not None else ()),
        *(getattr(args, "assume_template", None) or ()),
    ]
    if template_specs:
        doc = sva_mod.parse(source, assume_templates=template_specs)
    if getattr(args, "out", None):
        out = Path(args.out).resolve()
    elif config_arg:
        out = cfg.example_dir
    else:
        out = source.parent
    module = getattr(args, "module", None) or "RTLLink.Spec.SvaSpec"

    # Issue #86: the generated Spec.lean uses bv_decide while `init` writes
    # backend = "decide".  Validate the surgical rewrite *before* writing any
    # generated file, then commit it only after generation succeeded.
    patched_config: tuple[Path, str] | None = None
    backend_warning: str | None = None
    if cfg is not None and cfg.backend != "bv_decide":
        if not getattr(args, "no_update_config", False):
            patched_config = (
                cfg.path,
                patch_values(cfg.path.read_text(encoding="utf-8"),
                             "lean", {"backend": "bv_decide"}),
            )
        else:
            backend_warning = (
                'warning: audit requires [lean] backend = "bv_decide" in '
                f'{cfg.path} (spec --sva generates bv_decide proofs); '
                'update it explicitly or rerun without --no-update-config'
            )
    elif cfg is None:
        backend_warning = (
            'warning: spec --sva generates bv_decide proofs; audit requires '
            '[lean] backend = "bv_decide" in design.toml '
            '(pass --config to update it automatically)'
        )

    manifest = sva_mod.generate(doc, out, module, source_sha256=sha)
    if patched_config is not None:
        _atomic_write(*patched_config)
    if backend_warning:
        print(backend_warning, file=sys.stderr)

    # Issue #99: opt-in verification of the generated bv_decide theorems.  A
    # genuine SAT failure writes counterexample.vcd through the #71 writer;
    # PASS/UNKNOWN/TIMEOUT never create one.  Without --verify this command
    # stays byte-identical (it still never runs Lean).
    exit_code = 0
    if getattr(args, "verify", False):
        verify_cfg = cfg.module_dict() if cfg is not None else {
            "repo_root": str(find_repo_root(out)), "example_dir": out,
            "netlist": None, "emit_vcd": True,
        }
        verification = bvcex_mod.verify_lean(
            out / "Spec.lean", verify_cfg,
            theorem=module, timeout_s=getattr(args, "lean_timeout", None))
        manifest["verification"] = verification
        if "counterexample_vcd" in verification:
            manifest["counterexample"] = report_mod.counterexample_record([
                report_mod.StepResult("spec", verification["status"],
                                      detail=verification)])
        status = verification["status"]
        exit_code = (0 if status == report_mod.PASS else
                     3 if status in report_mod.UNRESOLVED else 1)

    if args.json:
        payload = with_warnings(manifest, cfg) if cfg is not None else dict(manifest)
        if backend_warning:
            payload["warnings"] = [*payload.get("warnings", []), backend_warning]
        print(json.dumps(payload, indent=2, ensure_ascii=False))
    else:
        print(f"spec: {source.name} -> {len(manifest['properties'])} "
              f"propert{'y' if len(manifest['properties']) == 1 else 'ies'} "
              f"({module})")
        for item in manifest["generated"]:
            print(f"  wrote {out / item['path']}")
        print(f"  manifest {out / 'audit' / 'sva.json'}")
        if getattr(args, "verify", False):
            print(f"  verify: {verification['status']}")
            if "vcd" in verification:
                print(f"  VCD {verification['vcd']}")
            if verification.get("reason"):
                print(f"  reason: {verification['reason']}")
    return exit_code


def cmd_inventory(args: argparse.Namespace) -> int:
    cfg = _load(args.config)
    require_pinned(cfg)
    from .ir import inventory  # lazy: doctor/init do not need the emitter

    try:
        result = inventory(cfg.netlist_image, module=cfg.netlist_module,
                           emitter=cfg.emitter, sha256=cfg.netlist_sha256,
                           blackbox=cfg.blackbox,
                           memory_blackbox=cfg.memory_blackbox)
    except Refusal as exc:
        raise ConfigError(str(exc)) from exc
    result.setdefault("notes", []).append(
        f"frontend={cfg.frontend}; pinned image={cfg.netlist_image.name}"
    )
    if args.json:
        print(json.dumps(with_warnings(result, cfg), indent=2, ensure_ascii=False))
    else:
        print(f"inventory {cfg.netlist_module}: {result.get('cells')} cells, "
              f"{len(result.get('unsupported', []))} unsupported, "
              f"{len(result.get('undriven', []))} undriven")
        for key, value in sorted(result.get("cell_types", {}).items()):
            print(f"  {key:<12} {value}")
        if result.get("state_regs"):
            print("  registers:")
            for reg in result["state_regs"]:
                print(f"    {reg['name']}: {reg['type']} width={reg['width']} "
                      f"reset={reg.get('reset_value')}")
        print_warnings(cfg)
    return 0 if result.get("ok") else 1


def _skip_emitter(cfg: Any):
    """``emitter = "none"``: no generator, no write, no image law applied."""
    def emit(json_path, out_path, **kw):
        return {
            "ok": True,
            "status": "SKIP",
            "checks": 0,
            "message": f"gen SKIP: emitter=none, no Lean generator for {cfg.netlist_module}",
            "out": str(out_path),
            "check": bool(kw.get("check")),
        }
    return emit


def _emitter_for(cfg: Any):
    """Select the emitter from the schema registry, never from ``name``."""
    spec = EMITTERS[cfg.emitter]  # load_config() already validated the enum
    if spec.emit is None:
        return _skip_emitter(cfg)
    if cfg.emitter == "generic":
        # The generic emitter derives the Lean namespace/module from the
        # pinned netlist module, so pass it explicitly (like arbiter_wide
        # passes its parameters).
        return lambda json_path, out_path, **kw: spec.emit(
            json_path, out_path, module=cfg.netlist_module,
            blackbox=cfg.blackbox,
            memory_blackbox=cfg.memory_blackbox, **kw
        )
    if cfg.emitter == "arbiter_wide":
        return lambda json_path, out_path, **kw: spec.emit(
            json_path, out_path, params=cfg.params, **kw
        )
    return spec.emit


def _run_gen(cfg: Any, *, check: bool) -> dict[str, Any]:
    """The single write path: pin + output guard + Refusal -> ConfigError."""
    require_pinned(cfg)
    assert_gen_out_safe(cfg)  # defence-in-depth: also applied in load_config
    try:
        return _emitter_for(cfg)(cfg.netlist_image, cfg.gen_out, check=check)
    except Refusal as exc:
        raise ConfigError(str(exc)) from exc


def cmd_gen(args: argparse.Namespace) -> int:
    cfg = _load(args.config)
    result = _run_gen(cfg, check=args.check)
    if args.json:
        print(json.dumps(with_warnings(result, cfg), indent=2, ensure_ascii=False))
    else:
        print(result.get("message") or f"wrote {result['out']}")
        if result.get("sha256") is not None:
            print(f"  sha256={result['sha256']} cells={result['cells']} "
                  f"checks={result['checks']}")
        print_warnings(cfg)
    return 0 if result.get("ok") else 1


def cmd_crosscheck(args: argparse.Namespace) -> int:
    cfg = _load(args.config)
    require_pinned(cfg)
    from .crosscheck import run

    result = run(cfg.module_dict())
    if result.get("status") == "SKIP":
        if args.json:
            print(json.dumps(with_warnings(result, cfg), indent=2, ensure_ascii=False))
        else:
            print(result.get("message") or "crosscheck: SKIP")
            print_warnings(cfg)
        return 0
    # Issue #91: a signal death / timeout is unresolved, not a mismatch.  Keep
    # the single-JSON contract and report exit 3, never a FAIL label or VCD.
    if result.get("status") in report_mod.UNRESOLVED:
        status = result["status"]
        if args.json:
            print(json.dumps(with_warnings(result, cfg), indent=2, ensure_ascii=False))
        else:
            print(f"crosscheck {cfg.crosscheck_target}: {status} "
                  f"({result.get('checks', 0)} checks)")
            for failure in (result.get("failures") or [])[:5]:
                print(f"  {failure}")
            print_warnings(cfg)
        return 3
    if not result.get("pass", True):
        # Issue #71: the canonical src line is valid on stderr in both output
        # modes; stdout stays one JSON object with --json.
        _print_failure_sources(result, f"crosscheck {cfg.crosscheck_target} FAIL")
    if args.json:
        print(json.dumps(with_warnings(result, cfg), indent=2, ensure_ascii=False))
    else:
        print(f"crosscheck {cfg.crosscheck_target}: "
              f"{'PASS' if result['pass'] else 'FAIL'} "
              f"({result['checks']} checks)")
        print_failure_summary(result.get("failures", []))
        if result.get("vcd"):
            print(f"  VCD {result['vcd']}")
        print_warnings(cfg)
    return 0 if result["pass"] else 1


def _audit_config(cfg: Any, args: argparse.Namespace) -> dict[str, Any]:
    """Flat audit config with optional CLI backend/timeout/jobs overrides."""
    module = cfg.module_dict()
    backend = getattr(args, "audit_backend", None)
    if backend is not None:
        module["audit_backend"] = backend
    value = getattr(args, "lean_timeout", None)
    if value is not None:
        try:
            seconds = int(value)
        except (TypeError, ValueError) as exc:
            raise ConfigError("--lean-timeout must be an integer") from exc
        if not 1 <= seconds <= MAX_LEAN_TIMEOUT:
            raise ConfigError(
                f"--lean-timeout must be between 1 and {MAX_LEAN_TIMEOUT} seconds")
        module["lean_timeout_s"] = seconds
        module["lean_timeout_source"] = "cli"
    # Issue #4 PR2: highest-priority slot; the env var is read by audit.py and
    # [audit] jobs arrives as module_dict()['audit_jobs_design'].  getattr keeps
    # older SimpleNamespace call sites (which predate this flag) working.
    jobs = getattr(args, "audit_jobs", None)
    if jobs is not None:
        try:
            count = int(jobs)
        except (TypeError, ValueError) as exc:
            raise ConfigError("--audit-jobs must be an integer") from exc
        if isinstance(jobs, bool) or not 1 <= count <= MAX_AUDIT_JOBS:
            raise ConfigError(
                f"--audit-jobs must be between 1 and {MAX_AUDIT_JOBS}")
        module["audit_jobs"] = count
    return module


def cmd_audit(args: argparse.Namespace) -> int:
    cfg = _load(args.config)
    from .audit import run

    auto_manifest = None
    if getattr(args, "auto_mutants", False):
        require_pinned(cfg)
        from . import mutants as mutants_mod
        auto_manifest = mutants_mod.generate(cfg)
    result = run(_audit_config(cfg, args))
    if auto_manifest is not None:
        # Machine-readable record of the generated mutants.  Their ``auto_``
        # prefix marks them implementer-authored, so signoff's #70 independent
        # author count is untouched; they still join audit.detail.mutants and
        # therefore the ordinary mutant adequacy gate.
        result["auto_mutants"] = {
            "kind": auto_manifest["kind"],
            "path": str(cfg.example_dir / "audit" / "auto_mutants.json"),
            "sha256": auto_manifest["sha256"],
            "image_sha256": auto_manifest["image_sha256"],
            "generator_sha256": auto_manifest["generator_sha256"],
            "operators": auto_manifest["operators"],
            "emitted": auto_manifest["emitted"],
            "expected_kills": sum(1 for item in auto_manifest["entries"]
                                  if item.get("expect_kill")),
            "entries": auto_manifest["entries"],
        }
    status = result.get("status") or (
        report_mod.PASS if result["pass"] else report_mod.FAIL)
    if args.json:
        print(json.dumps(with_warnings(result, cfg), indent=2, ensure_ascii=False))
    else:
        print(f"audit {cfg.name}: {status}")
        vacuity = result.get("vacuity_status") or (
            "OK" if result.get("vacuity_ok") else "FAIL")
        print(f"  vacuity: {vacuity}")
        evaluated = result.get("mutants_evaluated", result["mutants_total"])
        suffix = ""
        if result.get("mutants_unknown"):
            label = "TIMEOUT" if any(m["status"] == "timeout"
                                     for m in result.get("mutants", [])) else "UNKNOWN"
            limit = f"; limit={result['timeout_s']}s" if result.get("timeout_s") else ""
            suffix = f" (+{result['mutants_unknown']} {label}{limit})"
        print(f"  mutants: {result['mutants_killed']}/{evaluated} killed{suffix}")
        if auto_manifest is not None:
            print(f"  auto-mutants: {auto_manifest['emitted']} generated "
                  f"({len(auto_manifest['operators'])} operators); "
                  f"record {cfg.example_dir / 'audit' / 'auto_mutants.json'}")
        if result.get("reason"):
            print(f"  reason: {result['reason']}")
        cc = result.get("crosscheck", {})
        print(f"  crosscheck: {cc.get('checks', 0)} checks")
        for err in result.get("contract_errors", [])[:3]:
            print(f"  contract error: {err}")
        print_warnings(cfg)
    if status in report_mod.UNRESOLVED:
        return 3  # attempted but undecided: never a successful sign-off
    return 0 if result["pass"] else 1


def cmd_xcheck(args: argparse.Namespace) -> int:
    cfg = _load(args.config)
    if not cfg.xcheck_enabled:
        print("xcheck: SKIP (xcheck.enabled = false)")
        return 0
    from .xcheck import run

    result = run(cfg.module_dict(), sabotage=args.sabotage)
    if not result.get("pass", True):
        # Issue #71: stderr carries src locations in human and --json modes;
        # --json stdout is still exactly one object.
        _print_failure_sources(result, f"xcheck {cfg.name} FAIL")
    if args.json:
        print(json.dumps(with_warnings(result, cfg), indent=2, ensure_ascii=False))
    else:
        print(f"xcheck {cfg.name}: {'PASS' if result['pass'] else 'FAIL'} "
              f"({result['checks']} checks)")
        print_failure_summary(result.get("failures", []))
        if result.get("vcd"):
            print(f"  VCD {result['vcd']}")
        print_warnings(cfg)
    return 0 if result["pass"] else 1


def run_check(cfg: Any, args: argparse.Namespace, *,
              write_report: bool = True) -> tuple[dict[str, Any], list[report_mod.StepResult]]:
    """Run the five steps and return ``(report, steps)``.

    Extracted from ``cmd_check`` so issue #57's ``signoff-matrix`` can run one
    ``check`` per swept configuration without writing into the example dir.
    The single-config command and its report/exit behaviour are unchanged.
    """
    require_pinned(cfg)  # before any step or report file is written
    audit_cfg = _audit_config(cfg, args)  # --lean-timeout, if given
    steps: list[report_mod.StepResult] = []

    def _inventory() -> dict[str, Any]:
        from .ir import inventory
        return _wrapped(lambda: inventory(
            cfg.netlist_image, module=cfg.netlist_module,
            emitter=cfg.emitter, sha256=cfg.netlist_sha256,
            blackbox=cfg.blackbox,
            memory_blackbox=cfg.memory_blackbox))

    def _gen() -> dict[str, Any]:
        return _wrapped(lambda: _run_gen(cfg, check=args.no_write))

    steps.append(_timed("inventory", _inventory))
    steps.append(_timed("gen", _gen))

    if args.skip_crosscheck:
        from .crosscheck import skipped_result
        cc_result: dict[str, Any] = skipped_result()
        steps.append(_skip("crosscheck", cc_result["message"], detail=dict(cc_result)))
    else:
        cc_result = {"pass": None, "checks": 0, "failures": [], "ran": False}

        def _cc() -> dict[str, Any]:
            from .crosscheck import run
            nonlocal cc_result
            cc_result = run(cfg.module_dict())
            cc_result.setdefault("ok", cc_result.get("pass", True))
            cc_result.setdefault("ran", True)
            # report.md renders `notes` verbatim.  The hybrid result carries
            # the selection metadata; spell out that exhaustiveness comes from
            # Lean's bv_decide, not from this Python search (issue #2 §4).
            if cc_result.get("mode") == "hybrid":
                selection = ", ".join(
                    f"{key}={cc_result[key]}" for key in (
                        "mode", "space", "exhaustive_limit", "vectors", "seed",
                        "boundary_count", "exhaustive") if key in cc_result)
                cc_result.setdefault("notes", []).append(
                    "Exhaustiveness rests on the Lean `bv_decide` proof "
                    "(SAT + LRAT, kernel-checked), not on the Python "
                    "crosscheck: pass=true covers only the selected vectors "
                    f"(hybrid selection: {selection}).")
            return cc_result
        steps.append(_timed("crosscheck", _cc))

    if not cfg.audit_enabled:
        steps.append(_skip("audit", "disabled by audit.enabled = false"))
    else:
        def _audit() -> dict[str, Any]:
            from .audit import run
            result = run(audit_cfg, crosscheck_result=cc_result)
            result.setdefault("ok", result["pass"])
            return result
        steps.append(_timed("audit", _audit))

    if not cfg.xcheck_enabled:
        steps.append(_skip("xcheck", "disabled by xcheck.enabled = false"))
    else:
        def _xcheck() -> dict[str, Any]:
            from .xcheck import run
            result = run(cfg.module_dict())
            result.setdefault("ok", result.get("pass", True))
            return result
        steps.append(_timed("xcheck", _xcheck))

    generated = (report_mod.write_report(cfg, steps) if write_report
                 else report_mod.build_report(cfg, steps))
    return generated, steps


def cmd_check(args: argparse.Namespace) -> int:
    cfg = _load(args.config)
    generated, steps = run_check(
        cfg, args, write_report=not getattr(args, "no_report", False))
    if not args.json:
        report_mod.print_summary(generated)
    for step in steps:
        if step.status == report_mod.ERROR:
            print(step.message, file=sys.stderr)
            if os.environ.get("RTLLINK_DEBUG") == "1" and step.exception is not None:
                exc = step.exception
                traceback.print_exception(type(exc), exc, exc.__traceback__,
                                          file=sys.stderr)
    for step in steps:
        # Issue #71: a FAIL with Yosys src locations gets one canonical line
        # on stderr; mocked failures without locations keep stderr empty.
        if step.status == report_mod.FAIL and step.detail:
            _print_failure_sources(step.detail, f"{step.name} FAIL")
    if args.json:
        # The JSON channel is stdout-only: no human summary, step list or
        # report paths (the canonical error line above stays on stderr).
        print(json.dumps(generated, indent=2, ensure_ascii=False))
    else:
        for step in steps:
            print(f"  {step.name:<12} {step.status:<5} {step.message}")
        if not getattr(args, "no_report", False):
            print(f"reports: {cfg.example_dir / 'report.json'}")
            print(f"         {cfg.example_dir / 'report.md'}")
        # Canonical error lines above stay the only stderr output on an error
        # path; diagnostics are printed once at the end of a non-error run.
        if not any(step.status == report_mod.ERROR for step in steps):
            print_warnings(cfg)
    return generated["exit_code"]


def _wrapped(fn: Callable[[], dict[str, Any]]) -> dict[str, Any]:
    """Give inventory/gen results the generic ``ok`` key used by _timed."""
    result = fn()
    result.setdefault("ok", bool(result.get("pass", True)))
    return result


# ---------------------------------------------------------------------------
# Advisory CI formats (issue #74): JUnit XML / SARIF from report + signoff
# ---------------------------------------------------------------------------

def _report_sources(args: argparse.Namespace) -> tuple[Any, dict[str, Any], str,
                                                      dict[str, Any] | None, str | None]:
    """Resolve the design, report and optional signoff documents.

    Returns ``(cfg, report, shown_report, signoff, shown_signoff)``.  Bad input
    is a config error (exit 2); no report or manifest is ever modified here.
    """
    # Only the design directory is needed here: conversion reads report.json
    # and signoff.json, never the netlist or the Lean toolchain.  Do not run
    # load_config()/require_pinned(), which would reject a report-only sandbox.
    config = getattr(args, "config", None)
    if config is None:
        try:
            config = _default_config()  # cwd design.toml / bundled default
        except ConfigError:
            config = None             # --from can work without a design.toml
    cfg = None
    if config is not None:
        path = Path(config)
        if not path.is_file():
            raise ConfigError(f"no design.toml: {path}")
        cfg = SimpleNamespace(path=path, example_dir=path.resolve().parent,
                              warnings=())

    source = getattr(args, "from_", None)
    if source == "-":
        raw = sys.stdin.buffer.read()
        try:
            report = json.loads(raw.decode("utf-8"))
        except (UnicodeDecodeError, json.JSONDecodeError) as exc:
            raise ConfigError(f"invalid report JSON on stdin: {exc}") from exc
        signoff_mod.validate_report(report, "<stdin>")
        shown = "<stdin>"
    else:
        path = Path(source) if source else (
            cfg.example_dir / "report.json" if cfg is not None else None)
        if path is None:
            raise ConfigError("no report: pass --from or a design.toml")
        report, _ = signoff_mod.load_report(path)
        shown = "report.json" if source is None else _display_config_path(path)

    signoff_path = getattr(args, "signoff", None)
    if signoff_path is None and cfg is not None:
        candidate = cfg.example_dir / "signoff.json"
        if candidate.is_file():
            signoff_path = str(candidate)
    document = None
    shown_signoff = None
    if signoff_path is not None:
        path = Path(signoff_path)
        try:
            document = json.loads(path.read_text(encoding="utf-8"))
        except OSError as exc:
            raise ConfigError(f"cannot read signoff: {path}: {exc}") from exc
        except (UnicodeDecodeError, json.JSONDecodeError) as exc:
            raise ConfigError(f"invalid signoff JSON: {path}: {exc}") from exc
        ci_formats_mod.validate_signoff(document)
        shown_signoff = _display_config_path(path)
    return cfg, report, shown, document, shown_signoff


def cmd_report(args: argparse.Namespace) -> int:
    """Emit advisory JUnit XML / SARIF; exit echoes the source report."""
    cfg, report, shown, document, shown_signoff = _report_sources(args)
    code = ci_formats_mod.report_exit(report)   # always 0/1/2/3

    junit = getattr(args, "junit", None)
    sarif = getattr(args, "sarif", None)
    if junit is None and sarif is None and cfg is None:
        raise ConfigError("no output: pass --junit / --sarif or a design.toml")
    if junit is None and cfg is not None:
        junit = cfg.example_dir / "report.junit.xml"
    if sarif is None and cfg is not None:
        sarif = cfg.example_dir / "report.sarif"

    found = ci_formats_mod.findings(report, document)
    counts = {
        "tests": len(found),
        "failures": sum(1 for f in found if f.status in
                        (report_mod.FAIL, *report_mod.UNRESOLVED)),
        "errors": sum(1 for f in found if f.status == report_mod.ERROR),
        "skipped": sum(1 for f in found if f.status == report_mod.SKIP),
    }
    written: dict[str, Any] = {}
    if junit is not None:
        written["junit"] = ci_formats_mod.write_junit(junit, report, document)
    if sarif is not None:
        written["sarif"] = ci_formats_mod.write_sarif(sarif, report, document)

    payload = {
        "kind": ci_formats_mod.KIND,
        "design": report.get("design"),
        "top": report.get("top"),
        "report": shown,
        "signoff": shown_signoff,
        "exit_code": code,
        "advisory": True,
        "counts": counts,
        **written,
        "warnings": config_warnings(cfg) if cfg is not None else [],
    }
    if args.json:
        # One JSON object, no human lines; errors stay canonical on stderr.
        print(json.dumps(payload, indent=2, ensure_ascii=False))
    else:
        print(f"report {report.get('design')}: exit={code} "
              f"advisory JUnit/SARIF from {shown}")
        print(f"  findings: tests={counts['tests']} failures={counts['failures']} "
              f"errors={counts['errors']} skipped={counts['skipped']}")
        for info in written.values():
            print(f"  wrote {info['path']}")
        if cfg is not None:
            print_warnings(cfg)
    return code


# ---------------------------------------------------------------------------
# Equivalence (epic #14 S3): opt-in second-image boundary difference check
# ---------------------------------------------------------------------------

def cmd_equivalence(args: argparse.Namespace) -> int:
    """Compare the pinned image against a second, independently built image.

    No second image is discovered automatically: the two bundled
    ``prim_arbiter_wide`` images have different parameters, so only an
    explicit ``--against`` turns the detector on.  Without it the result is a
    visible SKIP, never a PASS.
    """
    cfg = _load(args.config)
    require_pinned(cfg)
    left = equivalence_mod.load_image(cfg.netlist_image, module=cfg.netlist_module)
    against = getattr(args, "against", None)
    if against is None:
        result = equivalence_mod.skipped_result(left)
        code = 0
    else:
        right = equivalence_mod.load_image(Path(against))
        result = equivalence_mod.compare(
            left, right, vectors=cfg.vectors, seed=cfg.seed,
            exhaustive_limit=cfg.exhaustive_limit)
        code = 0 if result["report"]["status"] in ("PASS", "SKIP") else 1
    report = result["report"]
    if args.json:
        # One JSON object on stdout (issue #10); warnings stay inside it.
        print(json.dumps(with_warnings(result, cfg), indent=2, ensure_ascii=False))
    else:
        print(f"equivalence {cfg.name}: {report['status']} "
              f"({report['checks']} checks, "
              f"{len(report['mismatches'])} mismatches)")
        if report.get("reason"):
            print(f"  reason: {report['reason']}")
        for image in report.get("images", []):
            print(f"  image: {image['path']} sha256={image['sha256'][:12]} "
                  f"module={image['module']}")
        if report.get("unsupported"):
            print("  unsupported: " + ", ".join(report["unsupported"][:3]))
        for note in report.get("notes", []):
            print(f"  note: {note}")
        print_warnings(cfg)
    return code


# ---------------------------------------------------------------------------
# Sign-off (epic #14 PR-S1): independent manifest + verification
# ---------------------------------------------------------------------------

def _signoff_report_source(cfg: Any, source: str | None
                           ) -> tuple[dict[str, Any], bytes, str, str, str | None]:
    """Read report.json (default), a path, or stdin (``--from -``).

    Returns ``(report, raw, shown_path, report_source, inline_text)``.  A stdin
    report carries its text so ``verify-signoff`` does not need a sibling
    ``report.json``; ``build_manifest`` reduces it to a time-independent
    projection before storing it (epic #14 S2).
    """
    if source is None:
        path = cfg.example_dir / "report.json"
        report, raw = signoff_mod.load_report(path)
        return report, raw, "report.json", "file", None
    if source == "-":
        raw = sys.stdin.buffer.read()
        try:
            text = raw.decode("utf-8")
            report = json.loads(text)
        except (UnicodeDecodeError, json.JSONDecodeError) as exc:
            raise ConfigError(f"invalid report JSON on stdin: {exc}") from exc
        signoff_mod.validate_report(report, "<stdin>")
        return report, raw, "<stdin>", "stdin", text
    path = Path(source)
    report, raw = signoff_mod.load_report(path)
    shown = _display_config_path(path)
    try:
        base = cfg.example_dir.resolve()
        resolved = path.resolve()
        if resolved.is_relative_to(base):
            # verify() resolves report_ref.path from the manifest directory.
            shown = str(resolved.relative_to(base))
    except (OSError, ValueError):
        pass
    return report, raw, shown, "file", None


def _signoff_error_line(assessment: dict[str, Any]) -> str | None:
    for reason in assessment.get("reasons", []):
        if reason.startswith("config:"):
            return one_line(reason)
    return None


def _signoff_equivalence(source: str | None, cfg: Any) -> dict[str, Any] | None:
    """Read an optional digest-bound equivalence result as additive evidence.

    The primary image must be this design's pinned image; evidence from a
    different design is a config error (exit 2, ``equivalence_image_mismatch``).
    """
    if source is None:
        return None
    path = Path(source)
    try:
        raw = path.read_bytes()
    except OSError as exc:
        raise ConfigError(f"cannot read equivalence result: {path}: {exc}") from exc
    try:
        document = json.loads(raw.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError) as exc:
        raise ConfigError(f"invalid equivalence result JSON: {path}: {exc}") from exc
    return equivalence_mod.normalize_result(document, cfg=cfg)


def _signoff_lean_equiv(source: str | None, cfg: Any) -> dict[str, Any] | None:
    """Read one ``rtllink.lean-equivalence`` evidence document (issue #62).

    The document, its Lean file, its theorem declaration and both images are
    validated in ``signoff.load_lean_equivalence``.  A malformed record, a
    foreign design or a file-hash mismatch is a config error (exit 2) before
    any manifest is written.
    """
    if source is None:
        return None
    return signoff_mod.load_lean_equivalence(source, cfg, cfg.root)


def _signoff_frontend_equiv(source: str | None, cfg: Any) -> dict[str, Any] | None:
    """Read one ``rtllink.frontend-equivalence`` evidence document (#156).

    The document, its Lean file, all theorem declarations, all three images
    and the axiom whitelist are validated in
    ``signoff.load_frontend_equivalence``; a malformed record, foreign design
    or file-hash mismatch is a config error (exit 2) before any manifest is
    written.
    """
    if source is None:
        return None
    return signoff_mod.load_frontend_equivalence(source, cfg, cfg.root)


def _signoff_clr_condition(source: str | None, cfg: Any) -> dict[str, Any] | None:
    """Read one ``rtllink.clr-condition`` evidence document (#156 Task 3).

    The document, its Lean file, all theorem declarations, all three images,
    all three models and the axiom whitelist are validated in
    ``signoff.load_clr_condition``; a malformed record, foreign design or
    file-hash mismatch is a config error (exit 2) before any manifest is
    written.
    """
    if source is None:
        return None
    return signoff_mod.load_clr_condition(source, cfg, cfg.root)


def _signoff_spec_connection(source: str | None, cfg: Any) -> dict[str, Any] | None:
    """Read one ``rtllink.spec-connection`` evidence document (#156 Task 4).

    The document, its Lean file, all theorem declarations, all three images and
    models, the pinned legacy D2/link files and the axiom whitelist are
    validated in ``signoff.load_spec_connection``; a malformed record, foreign
    design or file-hash mismatch is a config error (exit 2) before any manifest
    is written.
    """
    if source is None:
        return None
    return signoff_mod.load_spec_connection(source, cfg, cfg.root)


def _signoff_bv_decide(source: str | None, cfg: Any) -> dict[str, Any] | None:
    """Read one ``rtllink.bv-decide-proof`` evidence document (issue #63).

    Its bundle bytes, Lean file, theorem declarations and generated-axiom
    attestation are validated in ``signoff.load_bv_decide_proof``; a foreign
    design, a tampered proof or an unlabelled Python sampler is a config error
    (exit 2) before a manifest is written.
    """
    if source is None:
        return None
    return signoff_mod.load_bv_decide_proof(source, cfg, cfg.root)


def _signoff_sva_lean(source: str | None, cfg: Any) -> dict[str, Any] | None:
    """Read one ``rtllink.sva-lean-proof`` evidence document (issue #58).

    The emitter's lowering, the Lean file, its theorem declarations and the
    antecedent-reach witness are validated in ``signoff.load_sva_lean``; a
    foreign design, a wrong signal map, a tampered proof or a bad witness is a
    config error (exit 2) before any manifest is written.
    """
    if source is None:
        return None
    return signoff_mod.load_sva_lean(source, cfg, cfg.root)


def _signoff_triage(source: str | None, cfg: Any) -> list[dict[str, Any]] | None:
    """Read an optional X/CDC triage record as additive sign-off evidence.

    A malformed record is a config error (exit 2) before any manifest is
    written.  ``cfg`` is accepted for symmetry with the other signoff helpers.
    """
    if source is None:
        return None
    return signoff_mod.load_triage(source)


def _resign_fields(changed: list[str]) -> str:
    return ", ".join(field if field == "manifest" else "pins." + field
                     for field in changed)


def _resign_display(override: dict[str, Any]) -> dict[str, Any]:
    """Display-only record of an #89 opt-in, never part of the manifest."""
    return {"allowed_by": override["flag"], "changed": override["changed"]}


def cmd_signoff(args: argparse.Namespace) -> int:
    """Build signoff.json; ``--gate`` also applies the signoff-v1 verdict."""
    cfg = _load(args.config)
    require_pinned(cfg)
    report, raw, shown, report_source, inline = _signoff_report_source(
        cfg, getattr(args, "from_", None))
    equivalence = _signoff_equivalence(getattr(args, "equivalence", None), cfg)
    lean_equiv = _signoff_lean_equiv(getattr(args, "lean_equiv", None), cfg)
    frontend_equiv = _signoff_frontend_equiv(
        getattr(args, "frontend_equiv", None), cfg)
    clr_condition = _signoff_clr_condition(
        getattr(args, "clr_condition", None), cfg)
    spec_connection = _signoff_spec_connection(
        getattr(args, "spec_connection", None), cfg)
    bv_decide = _signoff_bv_decide(getattr(args, "bv_decide_proof", None), cfg)
    sva_lean = _signoff_sva_lean(getattr(args, "sva_lean", None), cfg)
    triage = _signoff_triage(getattr(args, "triage", None), cfg)
    # Issue #59: external SVA evidence / declared non-goal.  Paths are read
    # and validated inside build_manifest() so a malformed record is a config
    # error before any manifest is written.
    sva_evidence = getattr(args, "sva_evidence", None)
    sva_waiver = getattr(args, "sva_waiver", None)
    lake_build = None
    attested = getattr(args, "lake_build_exit", None)
    if attested is not None:
        lake_build = {"exit_code": attested, "source": "cli"}
    try:
        manifest = signoff_mod.build_manifest(
            cfg, report, report_sha256=signoff_mod.bytes_sha256(raw),
            report_path=shown, lake_build=lake_build,
            report_source=report_source, report_inline=inline,
            equivalence=equivalence, triage=triage,
            sva_evidence=sva_evidence, sva_waiver=sva_waiver,
            lean_equiv=lean_equiv, frontend_equiv=frontend_equiv,
            clr_condition=clr_condition,
            spec_connection=spec_connection,
            bv_decide_proof=bv_decide, sva_lean=sva_lean)
    except ConfigError as exc:
        # Issue #113: the pin projection runs before any manifest is written.
        # A wheel-only install has none of the checkout files it reads, so add
        # the next action to stderr; the canonical error line and exit 2 stay
        # exactly as they were (report_error runs in main()).
        guidance = signoff_mod.pin_environment_hint(exc)
        if guidance:
            print(f"hint: {guidance}", file=sys.stderr)
        raise
    assessment = manifest["assessment"]
    code = signoff_mod.assessment_exit(assessment)
    out = cfg.example_dir / "signoff.json"
    # Issue #89: refuse to silently rebind inputs / pins of a sibling manifest.
    # The guard runs at the write boundary: build_manifest() stays a pure
    # projection and the manifest is never written when provenance changed.
    try:
        override = signoff_mod.check_resign_guard(
            out, manifest,
            allow_input_change=bool(getattr(args, "allow_input_change", False)))
    except signoff_mod.ResignGuardError as exc:
        if args.json:
            print(json.dumps(exc.payload(), indent=2, ensure_ascii=False))
        else:
            print(format_error(exc), file=sys.stderr)
        return 2
    _atomic_write(out, json.dumps(manifest, indent=2, ensure_ascii=False) + "\n")
    if args.json:
        # Display-only hints never enter the digest-bound manifest body.
        hints = signoff_mod.gate_hints(assessment.get("reasons", []))
        shown = dict(manifest)
        if hints:
            shown["hints"] = hints
        if override:
            shown["resign"] = _resign_display(override)
        print(json.dumps(shown, indent=2, ensure_ascii=False))
    else:
        digest = manifest["digest"][:12]
        print(f"signoff {cfg.name}: {assessment['result']} "
              f"(policy={assessment['policy']}, digest={digest})")
        print(f"  report: {shown} sha256={manifest['body']['report_ref']['sha256'][:12]}")
        attached = manifest["body"].get("equivalence")
        if attached is not None:
            print(f"  equivalence: {attached['report']['status']} "
                  f"({attached['report']['checks']} checks, "
                  f"digest={attached['digest'][:12]})")
        lean = (manifest["body"].get("evidence") or {}).get("lean_equivalence")
        if lean is not None:
            print(f"  lean-equiv: {lean['status']} {lean['theorem']} "
                  f"({lean['proof_kind']}, sha256={lean['lean_sha256'][:12]})")
        frontend = (manifest["body"].get("evidence") or {}).get("frontend_equivalence")
        if frontend is not None:
            print(f"  frontend-equiv: {frontend['status']} {frontend['theorem']} "
                  f"({frontend['proof_kind']}, sha256={frontend['lean_sha256'][:12]})")
        clr = (manifest["body"].get("evidence") or {}).get("clr_condition")
        if clr is not None:
            print(f"  clr-condition: {clr['status']} {clr['theorem']} "
                  f"({clr['proof_kind']}, sha256={clr['lean_sha256'][:12]})")
        spec = (manifest["body"].get("evidence") or {}).get("spec_connection")
        if spec is not None:
            print(f"  spec-connection: {spec['status']} {spec['theorem']} "
                  f"({spec['proof_kind']}, sha256={spec['lean_sha256'][:12]})")
        bv = (manifest["body"].get("evidence") or {}).get("bv_decide")
        if bv is not None:
            print(f"  bv-decide: {bv['status']} {bv['theorem']} "
                  f"({bv['proof_kind']}, axioms={len(bv['axioms'])}, "
                  f"crosscheck={bv['crosscheck']['role']} "
                  f"({bv['crosscheck']['label']}))")
        svl = (manifest["body"].get("evidence") or {}).get("sva_lean")
        if svl is not None:
            witness = svl.get("witness")
            print(f"  sva-lean: {svl['status']} {svl['theorem']} "
                  f"({svl['proof_kind']}, "
                  f"witness={'reached@' + str(witness['cycle']) if witness and witness.get('reached') else 'none'})")
        tri = manifest["body"].get("triage") or {}
        reviewed = tri.get("entries") or []
        observed = tri.get("counterexamples") or []
        if reviewed or observed or triage is not None:
            print(f"  triage: {len(reviewed)} reviewed / "
                  f"{len(observed)} counterexample(s)")
        vcd_record = manifest["body"].get("counterexample_vcd")
        if vcd_record:
            print(f"  counterexample: {vcd_record['path']} "
                  f"sha256={vcd_record['sha256'][:12]}")
        sva_section = (manifest["body"].get("coverage") or {}).get("sva") or {}
        sva = sva_section.get("evidence") or {}
        if sva.get("bundle") is not None or sva.get("waiver") is not None \
                or sva.get("required"):
            print(f"  sva: status={sva.get('status')} "
                  f"result={sva.get('result') or '-'} "
                  f"required={sva.get('required')}")
        if assessment["reasons"]:
            print("  reasons: " + ", ".join(assessment["reasons"]))
            for hint in signoff_mod.gate_hints(assessment["reasons"]):
                print(f"  hint: {hint}")
        if code == 2:
            print(f"error: {_signoff_error_line(assessment)}", file=sys.stderr)
        if override:
            print(f"  re-sign: allowed by {override['flag']} "
                  f"(changed: {_resign_fields(override['changed'])})")
        print(f"  wrote {out}")
        print_warnings(cfg)
    return code if args.gate else (2 if code == 2 else 0)


def cmd_verify_signoff(args: argparse.Namespace) -> int:
    """Verify a manifest standalone: digest, report bytes, policy."""
    path = Path(args.signoff)
    assessment = signoff_mod.verify(path)
    code = signoff_mod.assessment_exit(assessment)
    if args.json:
        payload = {"signoff": str(path), "assessment": assessment}
        hints = signoff_mod.gate_hints(assessment.get("reasons", []))
        if hints:
            payload["hints"] = hints
        print(json.dumps(payload, indent=2, ensure_ascii=False))
    else:
        print(f"verify-signoff {path}: {assessment['result']}")
        for reason in assessment["reasons"]:
            print(f"  {reason}")
        for hint in signoff_mod.gate_hints(assessment.get("reasons", [])):
            print(f"  hint: {hint}")
        if code == 2:
            print(f"error: {_signoff_error_line(assessment)}", file=sys.stderr)
    return code


# ---------------------------------------------------------------------------
# Parameter matrix (issue #57): one check + manifest per configuration
# ---------------------------------------------------------------------------

def _matrix_report(cfg: Any, entry: Any, args: argparse.Namespace
                   ) -> tuple[dict[str, Any], bytes]:
    """Load a declared ``check`` report, or run check for this configuration.

    A declared report is byte-preserved so the manifest's ``report_ref.sha256``
    can be re-verified from the copy written beside the manifest.  The live
    path runs ``check`` with gen in --check mode and no writes to the example
    dir; both paths feed the same ``build_manifest`` projection.
    """
    if entry.report:
        path = cfg.example_dir / entry.report
        return signoff_mod.load_report(path)
    check_args = SimpleNamespace(
        config=str(cfg.path),
        no_write=True,
        skip_crosscheck=False,
        no_report=True,
        audit_backend=getattr(args, "audit_backend", None),
        lean_timeout=getattr(args, "lean_timeout", None),
        audit_jobs=getattr(args, "audit_jobs", None),
    )
    report, _ = run_check(cfg, check_args, write_report=False)
    raw = (signoff_mod.canonical(report) + "\n").encode("utf-8")
    return report, raw


def cmd_signoff_matrix(args: argparse.Namespace) -> int:
    """Check every swept configuration, then gate all of their manifests."""
    cfg = _load(args.config)
    matrix = load_matrix(cfg.path)
    out_dir = Path(args.out_dir).resolve()
    out_dir.mkdir(parents=True, exist_ok=True)
    entries: list[dict[str, Any]] = []
    resign_overrides: list[dict[str, Any]] = []
    for declaration in matrix.configs:
        derived = signoff_mod.matrix_config(cfg, declaration)
        report, raw = _matrix_report(derived, declaration, args)
        triage = _signoff_triage(
            str(derived.example_dir / declaration.triage) if declaration.triage
            else None, derived)
        manifest = signoff_mod.build_manifest(
            derived, report, report_sha256=signoff_mod.bytes_sha256(raw),
            report_path="report.json", report_source="file", triage=triage)
        target = out_dir / declaration.id
        target.mkdir(parents=True, exist_ok=True)
        # Issue #89: the same write-boundary guard applies per configuration.
        # A refused config writes neither of its files; earlier configs may
        # already be on disk (no whole-matrix rollback).
        try:
            override = signoff_mod.check_resign_guard(
                target / "signoff.json", manifest,
                allow_input_change=bool(getattr(args, "allow_input_change", False)))
        except signoff_mod.ResignGuardError as exc:
            if args.json:
                print(json.dumps({**exc.payload(), "matrix": True},
                                 indent=2, ensure_ascii=False))
            else:
                print(format_error(exc), file=sys.stderr)
            return 2
        if override:
            resign_overrides.append({"id": declaration.id,
                                     **_resign_display(override)})
        _atomic_write(target / "report.json", raw.decode("utf-8"))
        _atomic_write(target / "signoff.json",
                      json.dumps(manifest, indent=2, ensure_ascii=False) + "\n")
        # Verify the manifest that was actually written, and record its
        # on-disk digest and verified assessment.  The document is built once
        # from these values: body.configs[], body.sha256, digest and assessment
        # are therefore always mutually consistent (PR #60 P2).
        verified = signoff_mod.verify(target / "signoff.json", cfg=derived)
        written = json.loads((target / "signoff.json").read_text(encoding="utf-8"))
        entries.append({
            "id": declaration.id,
            "params": dict(derived.params),
            "manifest": f"{declaration.id}/signoff.json",
            "digest": written["digest"],
            "assessment": verified,
        })
    document = signoff_mod.build_matrix_document(matrix, cfg, entries)
    _atomic_write(out_dir / "matrix.json",
                  json.dumps(document, indent=2, ensure_ascii=False) + "\n")
    # The aggregate gate re-verifies from disk.  Never patch only the stored
    # assessment: if verification disagrees, keep the self-consistent document
    # and report the stricter verdict on the CLI/exit path instead.
    final = signoff_mod.verify_matrix(matrix, out_dir, cfg)
    assessment = final if final != document["assessment"] \
        else document["assessment"]
    code = signoff_mod.assessment_exit(assessment)
    if args.json:
        # One JSON object; the printed assessment is the final verdict that
        # determines the exit code (even when disk verification disagreed).
        shown = dict(document)
        shown["assessment"] = assessment
        if resign_overrides:
            shown["resign"] = {"configs": resign_overrides}
        print(json.dumps(shown, indent=2, ensure_ascii=False))
    else:
        print(f"signoff-matrix {cfg.name}: {assessment['result']} "
              f"({len(entries)} configuration(s))")
        for entry in entries:
            verdict = entry["assessment"]["result"]
            print(f"  {entry['id']}: {verdict} "
                  f"digest={entry['digest'][:12]}")
        for item in resign_overrides:
            print(f"  {item['id']}: re-sign allowed by {item['allowed_by']} "
                  f"(changed: {_resign_fields(item['changed'])})")
        for reason in assessment["reasons"]:
            print(f"  {reason}")
        if code == 2:
            print(f"error: {_signoff_error_line(assessment)}", file=sys.stderr)
        print(f"  wrote {out_dir / 'matrix.json'}")
        print_warnings(cfg)
    return code


def cmd_verify_matrix(args: argparse.Namespace) -> int:
    """Re-verify a matrix document without Lean or a fresh check."""
    cfg = _load(args.config)
    matrix = load_matrix(cfg.path)
    out_dir = Path(args.out_dir).resolve()
    shown = _display_config_path(out_dir / "matrix.json")
    assessment = signoff_mod.verify_matrix(matrix, out_dir, cfg)
    code = signoff_mod.assessment_exit(assessment)
    if args.json:
        print(json.dumps({"matrix": shown, "assessment": assessment},
                         indent=2, ensure_ascii=False))
    else:
        print(f"verify-matrix {shown}: {assessment['result']}")
        for reason in assessment["reasons"]:
            print(f"  {reason}")
        if code == 2:
            print(f"error: {_signoff_error_line(assessment)}", file=sys.stderr)
    return code


# ---------------------------------------------------------------------------
# Argument parsing
# ---------------------------------------------------------------------------

def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(
        prog="rtllink",
        description="Unmodified RTL → Lean transition models, cross-check and audit.",
    )
    sub = parser.add_subparsers(dest="command", required=True)

    p = sub.add_parser("doctor", help="check the toolchain and pinned netlist")
    p.add_argument("config", nargs="?", help="optional design.toml")
    p.add_argument("--config", dest="config_opt")
    p.add_argument("--json", action="store_true")
    p.set_defaults(func=cmd_doctor)

    p = sub.add_parser("init", help="generate a design.toml and Spec.lean skeleton")
    p.add_argument("dir")
    p.add_argument("--top")
    p.add_argument("--force", action="store_true")
    p.set_defaults(func=cmd_init)

    for name, func, help_text in (
        ("inventory", cmd_inventory, "diagnose cells, unsupported syntax and clocks"),
        ("gen", cmd_gen, "emit the Lean transition model from the pinned JSON"),
        ("crosscheck", cmd_crosscheck,
         "compare the generated model with an independent Python model (no HDL "
         "simulator; opt-in hybrid via [crosscheck] exhaustive_limit)"),
        ("audit", cmd_audit, "vacuity, mutant killing and axiom audit"),
        ("xcheck", cmd_xcheck,
         "4-valued Stateful X check for the skid_buffer_x contract (X/Z is "
         "outside two-valued Lean model/equivalence proofs; not a general "
         "RTL X/Z checker)"),
    ):
        p = sub.add_parser(name, help=help_text)
        p.add_argument("config", nargs="?", help="path to design.toml")
        p.add_argument("--json", action="store_true")
        if name == "gen":
            p.add_argument("--check", action="store_true", help="diff instead of writing")
        if name == "audit":
            p.add_argument("--auto-mutants", action="store_true",
                           help="generate mux/comparison/mask/reset mutants from "
                                "the pinned netlist before auditing (issue #72); "
                                "recorded in audit/auto_mutants.json")
            p.add_argument("--audit-backend", metavar="NAME",
                           help="audit backend: 'process' or 'lean-meta' (default: process, "
                                "or [audit] backend / RTLLINK_AUDIT_BACKEND)")
            p.add_argument("--lean-timeout", metavar="SECONDS",
                           help=f"per-call Lean limit in seconds (default: "
                                f"{DEFAULT_LEAN_TIMEOUT}, or [audit] lean_timeout_s)")
            p.add_argument("--audit-jobs", metavar="JOBS",
                           help=f"parallel Lean workers, 1..{MAX_AUDIT_JOBS} "
                                "(default: min(files, CPUs, 8), or "
                                "[audit] jobs / RTLLINK_AUDIT_JOBS)")
        if name == "xcheck":
            p.add_argument("--sabotage", action="store_true",
                           help="flip the mux4 X/Z-select behaviour and require "
                                "failure (exit 1) to prove the checker is not "
                                "vacuous")
        p.set_defaults(func=func)

    p = sub.add_parser(
        "spec", help="SVA-first spec input: .sv/.sva -> Lean + bv_decide "
                     "spec, vacuity witness and mutants (issue #72); bounded "
                     "##N / ##[m:n] delays (N<=8), complex SVA via "
                     "--sva-evidence")
    p.add_argument("--sva", required=True, metavar="FILE",
                   help="SystemVerilog/SVA file with assume/assert/cover "
                        "properties (single-clock two-valued subset; bounded "
                        "##N and ##[m:n] delays up to 8; complex SVA / "
                        "multi-clock / 4-value go to SBY + --sva-evidence)")
    p.add_argument("--out", metavar="DIR",
                   help="output directory (default: --config design dir, or the "
                        "SVA file's directory)")
    p.add_argument("--config", metavar="DESIGN_TOML",
                   help="optional design.toml whose directory receives the files; "
                        "its [lean] backend is updated to bv_decide (issue #86)")
    p.add_argument("--no-update-config", action="store_true",
                   help="leave design.toml untouched and warn that audit needs "
                        "backend = bv_decide (issue #86)")
    p.add_argument("--module", metavar="NAMESPACE",
                   help="Lean namespace (default: RTLLink.Spec.SvaSpec)")
    p.add_argument("--assume-template", action="append", default=None,
                   metavar="NAME(ARGS)",
                   help="repeatable built-in boundary assumption template "
                        "expanded to one fixed `assume property` in the "
                        "current subset (stall_stable, bounded_response, "
                        "fault_recovery_bounded); unbounded liveness is "
                        "refused and belongs on SBY + --sva-evidence "
                        "(issue #165)")
    p.add_argument("--json", action="store_true",
                   help="print the generated-file manifest as one JSON object")
    p.add_argument("--verify", action="store_true",
                   help="typecheck the generated Spec.lean with Lean; a "
                        "bv_decide counterexample is written to "
                        "counterexample.vcd (issue #99)")
    p.set_defaults(func=cmd_spec)

    p = sub.add_parser("synth", help="synthesize and pin the netlist image")
    p.add_argument("config", help="path to design.toml")
    p.add_argument("--json", action="store_true", help="print the pin result as JSON")
    p.add_argument("--setundef-zero", action="store_true",
                   help="normalise x/z with `setundef -zero; opt_clean` for this "
                        "synth; persisted alternative: [design] setundef = \"zero\"")
    p.set_defaults(func=cmd_synth)

    p = sub.add_parser("check", help="run inventory → gen → crosscheck → audit")
    p.add_argument("config", nargs="?", help="path to design.toml")
    p.add_argument("--json", action="store_true",
                   help="print the full report as JSON on stdout only "
                        "(one object + optional warnings field; no human "
                        "summary, errors on stderr)")
    p.add_argument("--no-write", action="store_true",
                   help="run gen in --check mode: do not write the generated Lean "
                        "model (report.json / report.md are still written "
                        "unless --no-report)")
    p.add_argument("--no-report", action="store_true",
                   help="do not write report.json / report.md (the report is still "
                        "printed; exit code unchanged)")
    p.add_argument("--audit-backend", metavar="NAME",
                   help="audit backend: 'process' or 'lean-meta' (default: process, "
                        "or [audit] backend / RTLLINK_AUDIT_BACKEND)")
    p.add_argument("--lean-timeout", metavar="SECONDS",
                   help=f"per-call Lean limit in seconds (default: "
                        f"{DEFAULT_LEAN_TIMEOUT}, or [audit] lean_timeout_s)")
    p.add_argument("--audit-jobs", metavar="JOBS",
                   help=f"parallel Lean workers, 1..{MAX_AUDIT_JOBS} "
                        "(default: min(files, CPUs, 8), or "
                        "[audit] jobs / RTLLINK_AUDIT_JOBS)")
    p.add_argument("--skip-crosscheck", action="store_true",
                   help="including the copy inside audit: skip crosscheck entirely "
                        "(audit PASS excludes crosscheck; report records crosscheck "
                        "SKIP / ran=False)")
    p.set_defaults(func=cmd_check)

    p = sub.add_parser(
        "report", help="project report.json / signoff.json into advisory "
                       "JUnit XML and SARIF for CI dashboards (issue #74)")
    p.add_argument("config", nargs="?", help="path to design.toml (default paths "
                   "and signoff detection use its directory)")
    p.add_argument("--from", dest="from_", metavar="REPORT",
                   help="read the check report from a path or '-' (stdin) "
                        "instead of <design dir>/report.json")
    p.add_argument("--signoff", metavar="MANIFEST",
                   help="read signoff.json from a path instead of the default "
                        "<design dir>/signoff.json when present")
    p.add_argument("--junit", metavar="PATH",
                   help="write JUnit XML here (default: <design dir>/report.junit.xml)")
    p.add_argument("--sarif", metavar="PATH",
                   help="write SARIF 2.1.0 here (default: <design dir>/report.sarif)")
    p.add_argument("--json", action="store_true",
                   help="print one advisory JSON object on stdout")
    p.set_defaults(func=cmd_report)

    p = sub.add_parser(
        "equivalence",
        help="opt-in second-image boundary difference check (no Yosys verification)")
    p.add_argument("config", nargs="?", help="path to design.toml")
    p.add_argument("--against", metavar="NETLIST_JSON",
                   help="second pinned image from an independent generation path; "
                        "without it the result is a visible SKIP (no automatic "
                        "comparison of different-parameter images)")
    p.add_argument("--json", action="store_true",
                   help="print one JSON result object on stdout")
    p.set_defaults(func=cmd_equivalence)

    p = sub.add_parser("signoff", help="project a deterministic signoff.json from report.json")
    p.add_argument("config", nargs="?", help="path to design.toml")
    p.add_argument("--gate", action="store_true",
                   help="exit with the signoff-v1 verdict (0/1/2/3); without it "
                        "only generation errors are non-zero")
    p.add_argument("--from", dest="from_", metavar="REPORT",
                   help="read the check report from a path or '-' (stdin) instead "
                        "of <design dir>/report.json; stdin reports are recorded "
                        "as a deterministic inline projection (no report.json "
                        "needed at verify time)")
    p.add_argument("--lake-build-exit", type=int, metavar="N",
                   help="attest the exit code of `lake build` (default: inferred "
                        "from the audit step of the report)")
    p.add_argument("--equivalence", metavar="RESULT_JSON",
                   help="attach the digest-bound result of `rtllink equivalence "
                        "--json` as additive evidence (never changes the gate)")
    p.add_argument("--lean-equiv", dest="lean_equiv", metavar="RESULT_JSON",
                   help="attach a Lean step/out equivalence theorem "
                        "(kind rtllink.lean-equivalence); its Lean file, "
                        "theorem name and two image hashes are SHA-256 bound "
                        "and gate when contract.signoff.lean_equivalence_required "
                        "is true")
    p.add_argument("--frontend-equiv", dest="frontend_equiv", metavar="RESULT_JSON",
                   help="attach additive frontend-equivalence evidence (kind "
                        "rtllink.frontend-equivalence): the sv2v/read_verilog vs "
                        "read_slang Lean proof, three image hashes, theorem "
                        "declarations and axiom whitelist are SHA-256 bound; "
                        "verified whenever present and gated only when declared")
    p.add_argument("--clr-condition", dest="clr_condition", metavar="RESULT_JSON",
                   help="attach additive clr_i=1 emitted-model evidence (kind "
                        "rtllink.clr-condition): the explicit clr_i=1 one-step "
                        "theorem for the three unmodified prim_fifo_sync models, "
                        "three image/model hashes, theorem declarations and axiom "
                        "whitelist are SHA-256 bound; verified whenever present "
                        "and gated only when declared")
    p.add_argument("--spec-connection", dest="spec_connection", metavar="RESULT_JSON",
                   help="attach additive spec-transfer connection evidence (kind "
                        "rtllink.spec-connection): the generic refinement layer "
                        "and concrete connection from the legacy adapted-netlist "
                        "functional spec to the three unmodified prim_fifo_sync "
                        "models, with image/model/legacy pins, theorem declarations "
                        "and axiom whitelist SHA-256 bound; verified whenever present "
                        "and gated only when declared")
    p.add_argument("--bv-decide-proof", dest="bv_decide_proof",
                   metavar="RESULT_JSON",
                   help="attach a bv_decide large-block proof (kind "
                        "rtllink.bv-decide-proof): control/data split, copy split, "
                        "per-cone theorem names, Lean and generated-axiom hashes "
                        "are SHA-256 bound; Python sampling is advisory only and "
                        "gates when contract.signoff.bv_decide_required is true")
    p.add_argument("--triage", metavar="TRIAGE_JSON",
                   help="attach an X/CDC counterexample triage record from "
                        "xcheck as additive evidence (X/Z role; not timing/STA "
                        "evidence); an unreviewed or stale counterexample "
                        "keeps the gate UNRESOLVED")
    p.add_argument("--sva-lean", dest="sva_lean", metavar="RESULT_JSON",
                    help="attach a direct SVA-to-Lean subset proof (kind "
                         "rtllink.sva-lean-proof): #58 single-clock two-valued "
                         "fixture subset, emitter signal map, theorem and Lean "
                         "SHA plus an antecedent-reach witness are SHA-256 "
                         "bound; missing/vacuous witnesses are UNRESOLVED when "
                         "contract.signoff.sva_lean_required is true")
    p.add_argument("--sva-evidence", metavar="RESULT_JSON",
                   help="attach hash-bound external SVA evidence (kind "
                        "rtllink.sva-evidence), e.g. SBY for complex SVA, "
                        "multi-clock/four-valued or large BMC/PDR; bytes and "
                        "referenced logs are SHA-256 bound (not a direct proof "
                        "by rtllink) and gate when "
                        "contract.signoff.sva_evidence_required is true; "
                        "for SVA only (timing/STA is external and has no "
                        "evidence schema yet, so do not pass STA results here)")
    p.add_argument("--sva-waiver", metavar="WAIVER_JSON",
                   help="declare SVA non-goal (kind rtllink.sva-waiver) with a "
                        "reviewer, reason and machine-readable alternative; it "
                        "does not waive a contract that requires evidence")
    p.add_argument("--allow-input-change", action="store_true",
                   help="explicitly allow re-signing when inputs or netlist pins "
                        "differ from the sibling signoff.json (issue #89); "
                        "required after a reviewed re-synth / re-pin")
    p.add_argument("--json", action="store_true",
                   help="print the manifest as one JSON object on stdout")
    p.set_defaults(func=cmd_signoff)

    p = sub.add_parser("verify-signoff", help="verify a signoff.json without Lean")
    p.add_argument("signoff", help="path to signoff.json")
    p.add_argument("--json", action="store_true",
                   help="print the verification verdict as one JSON object")
    p.set_defaults(func=cmd_verify_signoff)

    p = sub.add_parser(
        "signoff-matrix",
        help="check every [matrix] configuration and gate all of their manifests")
    p.add_argument("config", help="path to design.toml declaring [matrix].configs")
    p.add_argument("--out-dir", required=True, metavar="DIR",
                   help="write <id>/report.json, <id>/signoff.json and matrix.json here")
    p.add_argument("--audit-backend", metavar="NAME",
                   help="audit backend passed to each configuration's check")
    p.add_argument("--lean-timeout", metavar="SECONDS",
                   help="per-call Lean limit passed to each configuration's check")
    p.add_argument("--audit-jobs", metavar="JOBS",
                   help="parallel Lean workers passed to each configuration's check")
    p.add_argument("--allow-input-change", action="store_true",
                   help="explicitly allow re-signing a configuration whose inputs "
                        "or netlist pins differ from its sibling signoff.json "
                        "(issue #89)")
    p.add_argument("--json", action="store_true",
                   help="print the aggregate matrix.json as one JSON object")
    p.set_defaults(func=cmd_signoff_matrix)

    p = sub.add_parser(
        "verify-matrix", help="re-verify a signoff-matrix output without Lean")
    p.add_argument("config", help="the base design.toml declaring [matrix].configs")
    p.add_argument("--out-dir", required=True, metavar="DIR",
                   help="directory containing matrix.json and <id>/signoff.json")
    p.add_argument("--json", action="store_true",
                   help="print the aggregate verdict as one JSON object")
    p.set_defaults(func=cmd_verify_matrix)
    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    try:
        return int(args.func(args))
    except KeyboardInterrupt:
        print("error: interrupted", file=sys.stderr)
        return 1
    except Exception as exc:  # noqa: BLE001 - single CLI error boundary
        return report_error(exc)


if __name__ == "__main__":
    sys.exit(main())
