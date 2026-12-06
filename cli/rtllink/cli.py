"""Command-line entry point for rtllink.

Exit-code contract: ``0`` all steps resolved PASS/SKIP, ``1`` at least one
FAIL/ERROR, ``2`` configuration or argument error, ``3`` no failure but at
least one unresolved TIMEOUT/UNKNOWN step (never a PASS).
"""

from __future__ import annotations

import argparse
import json
import sys
import time
from pathlib import Path
from typing import Any, Callable

from . import report as report_mod
from . import yosys as yosys_mod
from .config import (
    ConfigError,
    DEFAULT_LEAN_TIMEOUT,
    EMITTERS,
    MAX_LEAN_TIMEOUT,
    assert_gen_out_safe,
    is_unpinned,
    load_config,
    require_pinned,
)
from .emit_lean import Refusal

STEP_ORDER = ("inventory", "gen", "crosscheck", "audit", "xcheck")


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
    raise ConfigError("no design.toml found; pass one explicitly")


def _load(path: str | Path | None) -> Any:
    return load_config(path or _default_config())


def _timed(name: str, fn: Callable[[], dict[str, Any]]) -> report_mod.StepResult:
    started = time.monotonic()
    try:
        detail = fn()
    except ConfigError as exc:
        return report_mod.StepResult(name, report_mod.ERROR, message=str(exc),
                                     elapsed_s=time.monotonic() - started)
    except Exception as exc:  # noqa: BLE001 - the CLI must not crash on a bad netlist
        return report_mod.StepResult(name, report_mod.ERROR,
                                     message=f"{type(exc).__name__}: {exc}",
                                     elapsed_s=time.monotonic() - started)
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


def _skip(name: str, message: str) -> report_mod.StepResult:
    return report_mod.StepResult(name, report_mod.SKIP, message=message)


# ---------------------------------------------------------------------------
# Individual commands
# ---------------------------------------------------------------------------

def cmd_doctor(args: argparse.Namespace) -> int:
    cfg = None
    config_path = getattr(args, "config_opt", None) or getattr(args, "config", None)
    if config_path:
        cfg = _load(config_path)
    info = yosys_mod.doctor(cfg)
    if cfg is not None and is_unpinned(cfg):
        # An unpinned design is valid before `rtllink synth`: doctor reports
        # the environment as healthy and points at the pinning step, while
        # inventory/gen/crosscheck keep refusing it (exit 2).
        info["notes"] = [n for n in info["notes"] if "pinned netlist image" not in n]
        info["notes"].append(
            "pinned image: UNPINNED — run `rtllink synth` before "
            "inventory/gen/crosscheck"
        )
        info["ok"] = not info["missing_core"]
    if args.json:
        print(json.dumps(info, indent=2, ensure_ascii=False))
    else:
        for tool in info["tools"]:
            mark = "ok" if tool["found"] else ("MISSING" if tool["required"] else "skip")
            print(f"{tool['name']:<20} {mark:<8} {tool['version']}")
        for note in info["notes"]:
            print(f"  - {note}")
    return 0 if info["ok"] else 1


def cmd_init(args: argparse.Namespace) -> int:
    target = Path(args.dir).resolve()
    if target.exists() and any(target.iterdir()) and not args.force:
        print(f"error: {target} is not empty (use --force)", file=sys.stderr)
        return 2
    target.mkdir(parents=True, exist_ok=True)
    (target / "rtl").mkdir(exist_ok=True)
    (target / "data").mkdir(exist_ok=True)

    top = args.top or target.name
    clock, reset = _guess_ports(target, top)
    text = f'''# Generated by `rtllink init {target.name}`.  Review before running.
[design]
name = "{target.name}"
top = "{top}"
sources = ["rtl/{top}.sv"]
include_dirs = ["rtl"]
defines = {{}}
params = {{}}
frontend = "yosys"
shims = []

[clock]
ports = ["{clock}"]

[reset]
port = "{reset}"
active_low = true

[lean]
spec = "Spec.lean"
backend = "decide"
allowed_axioms = ["propext", "Classical.choice", "Quot.sound"]

[netlist]
image = "data/{top}.json"
sha256 = ""
yosys = ""
pipeline = ""

[crosscheck]
simulator = "python"
vectors = 2000
seed = 1

[audit]
enabled = true
max_mutants = 64
vacuity_traces = 3
emit_templates = true
contract = "contract.json"
vacuity = "audit/vacuity.lean"
mutants_dir = "audit/mutants"
# lean_timeout_s = 300   # per-call Lean limit (1..3600 s); --lean-timeout overrides

[xcheck]
enabled = false
emit_vcd = true
'''
    config_path = target / "design.toml"
    if config_path.exists() and not args.force:
        print(f"error: {config_path} exists (use --force)", file=sys.stderr)
        return 2
    config_path.write_text(text, encoding="utf-8")
    spec_path = target / "Spec.lean"
    if not spec_path.exists() or args.force:
        spec_path.write_text(
            "-- Generated by `rtllink init`.  State the claim for this block here.\n"
            "import RTLLink.Machine\n\n"
            f"namespace {target.name.replace('-', '_')}.Spec\n\n"
            "end " + target.name.replace('-', '_') + ".Spec\n",
            encoding="utf-8",
        )
    print(f"wrote {config_path}")
    print(f"wrote {spec_path}")
    print("next: pin data/<top>.json, then `rtllink check design.toml`")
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


def cmd_inventory(args: argparse.Namespace) -> int:
    cfg = _load(args.config)
    require_pinned(cfg)
    from .ir import inventory  # lazy: doctor/init do not need the emitter

    try:
        result = inventory(cfg.netlist_image, module=cfg.netlist_module,
                           emitter=cfg.emitter, sha256=cfg.netlist_sha256)
    except Refusal as exc:
        raise ConfigError(f"inventory refused: {exc}") from exc
    result.setdefault("notes", []).append(
        f"frontend={cfg.frontend}; pinned image={cfg.netlist_image.name}"
    )
    if args.json:
        print(json.dumps(result, indent=2, ensure_ascii=False))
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
        raise ConfigError(f"gen refused: {exc}") from exc


def cmd_gen(args: argparse.Namespace) -> int:
    cfg = _load(args.config)
    result = _run_gen(cfg, check=args.check)
    if args.json:
        print(json.dumps(result, indent=2, ensure_ascii=False))
    else:
        print(result.get("message") or f"wrote {result['out']}")
        if result.get("sha256") is not None:
            print(f"  sha256={result['sha256']} cells={result['cells']} "
                  f"checks={result['checks']}")
    return 0 if result.get("ok") else 1


def cmd_crosscheck(args: argparse.Namespace) -> int:
    cfg = _load(args.config)
    require_pinned(cfg)
    from .crosscheck import run

    result = run(cfg.module_dict())
    if result.get("status") == "SKIP":
        if args.json:
            print(json.dumps(result, indent=2, ensure_ascii=False))
        else:
            print(result.get("message") or "crosscheck: SKIP")
        return 0
    if args.json:
        print(json.dumps(result, indent=2, ensure_ascii=False))
    else:
        print(f"crosscheck {cfg.crosscheck_target}: "
              f"{'PASS' if result['pass'] else 'FAIL'} "
              f"({result['checks']} checks)")
        for failure in result.get("failures", [])[:5]:
            print(f"  FAIL {failure}")
    return 0 if result["pass"] else 1


def _audit_config(cfg: Any, args: argparse.Namespace) -> dict[str, Any]:
    """Flat audit config with optional CLI backend/timeout overrides (no TOML write)."""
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
    return module


def cmd_audit(args: argparse.Namespace) -> int:
    cfg = _load(args.config)
    from .audit import run

    result = run(_audit_config(cfg, args))
    status = result.get("status") or (
        report_mod.PASS if result["pass"] else report_mod.FAIL)
    if args.json:
        print(json.dumps(result, indent=2, ensure_ascii=False))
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
        if result.get("reason"):
            print(f"  reason: {result['reason']}")
        cc = result.get("crosscheck", {})
        print(f"  crosscheck: {cc.get('checks', 0)} checks")
        for err in result.get("contract_errors", [])[:3]:
            print(f"  contract error: {err}")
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
    if args.json:
        print(json.dumps(result, indent=2, ensure_ascii=False))
    else:
        print(f"xcheck {cfg.name}: {'PASS' if result['pass'] else 'FAIL'} "
              f"({result['checks']} checks)")
        for failure in result.get("failures", [])[:5]:
            print(f"  FAIL {failure}")
        if result.get("vcd"):
            print(f"  VCD {result['vcd']}")
    return 0 if result["pass"] else 1


def cmd_check(args: argparse.Namespace) -> int:
    cfg = _load(args.config)
    require_pinned(cfg)  # before any step or report file is written
    audit_cfg = _audit_config(cfg, args)  # --lean-timeout, if given
    steps: list[report_mod.StepResult] = []

    def _inventory() -> dict[str, Any]:
        from .ir import inventory
        return _wrapped(lambda: inventory(
            cfg.netlist_image, module=cfg.netlist_module,
            emitter=cfg.emitter, sha256=cfg.netlist_sha256))

    def _gen() -> dict[str, Any]:
        return _wrapped(lambda: _run_gen(cfg, check=args.no_write))

    steps.append(_timed("inventory", _inventory))
    steps.append(_timed("gen", _gen))

    cc_result: dict[str, Any] = {"pass": None, "checks": 0, "failures": [], "ran": False}
    if args.skip_crosscheck:
        steps.append(_skip("crosscheck", "skipped with --skip-crosscheck"))
    else:
        def _cc() -> dict[str, Any]:
            from .crosscheck import run
            nonlocal cc_result
            cc_result = run(cfg.module_dict())
            cc_result.setdefault("ok", cc_result.get("pass", True))
            return cc_result
        steps.append(_timed("crosscheck", _cc))

    if not cfg.audit_enabled:
        steps.append(_skip("audit", "disabled by audit.enabled = false"))
    else:
        def _audit() -> dict[str, Any]:
            from .audit import run
            result = run(audit_cfg, crosscheck_result=cc_result or None)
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

    generated = report_mod.write_report(cfg, steps)
    report_mod.print_summary(generated)
    if args.json:
        print(json.dumps(generated, indent=2, ensure_ascii=False))
    else:
        for step in steps:
            print(f"  {step.name:<12} {step.status:<5} {step.message}")
        print(f"reports: {cfg.example_dir / 'report.json'}")
        print(f"         {cfg.example_dir / 'report.md'}")
    return generated["exit_code"]


def _wrapped(fn: Callable[[], dict[str, Any]]) -> dict[str, Any]:
    """Give inventory/gen results the generic ``ok`` key used by _timed."""
    result = fn()
    result.setdefault("ok", bool(result.get("pass", True)))
    return result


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
        ("crosscheck", cmd_crosscheck, "compare the generated model with an independent simulator"),
        ("audit", cmd_audit, "vacuity, mutant killing and axiom audit"),
        ("xcheck", cmd_xcheck, "Stateful X check (M2)"),
    ):
        p = sub.add_parser(name, help=help_text)
        p.add_argument("config", nargs="?", help="path to design.toml")
        p.add_argument("--json", action="store_true")
        if name == "gen":
            p.add_argument("--check", action="store_true", help="diff instead of writing")
        if name == "audit":
            p.add_argument("--audit-backend", metavar="NAME",
                           help="audit backend: 'process' or 'lean-meta' (default: process, "
                                "or [audit] backend / RTLLINK_AUDIT_BACKEND)")
            p.add_argument("--lean-timeout", metavar="SECONDS",
                           help=f"per-call Lean limit in seconds (default: "
                                f"{DEFAULT_LEAN_TIMEOUT}, or [audit] lean_timeout_s)")
        if name == "xcheck":
            p.add_argument("--sabotage", action="store_true",
                           help="flip one mux4 table entry to prove the checker is not vacuous")
        p.set_defaults(func=func)

    p = sub.add_parser("check", help="run inventory → gen → crosscheck → audit")
    p.add_argument("config", nargs="?", help="path to design.toml")
    p.add_argument("--json", action="store_true", help="print the full JSON report")
    p.add_argument("--no-write", action="store_true", help="gen --check (no file writes)")
    p.add_argument("--audit-backend", metavar="NAME",
                   help="audit backend: 'process' or 'lean-meta' (default: process, "
                        "or [audit] backend / RTLLINK_AUDIT_BACKEND)")
    p.add_argument("--lean-timeout", metavar="SECONDS",
                   help=f"per-call Lean limit in seconds (default: "
                        f"{DEFAULT_LEAN_TIMEOUT}, or [audit] lean_timeout_s)")
    p.add_argument("--skip-crosscheck", action="store_true")
    p.set_defaults(func=cmd_check)
    return parser


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    try:
        return int(args.func(args))
    except ConfigError as exc:
        print(f"config error: {exc}", file=sys.stderr)
        return 2
    except KeyboardInterrupt:
        print("interrupted", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
