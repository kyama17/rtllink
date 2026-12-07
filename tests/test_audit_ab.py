"""Issue #4: real A/B of both audit backends over all five examples.

The fast tests never start Lean.  This module is opt-in because it typechecks
every example twice (process backend vs. lean-meta backend) and can take many
minutes:

    RTLLINK_AUDIT_AB=1 python3 -m unittest tests.test_audit_ab -v

Use ``RTLLINK_AUDIT_AB_EXAMPLES`` to narrow a slow run (comma separated):

    RTLLINK_AUDIT_AB=1 RTLLINK_AUDIT_AB_EXAMPLES=prim_fifo_sync \
        python3 -m unittest tests.test_audit_ab -v

Only semantic keys are compared; performance and backend-specific keys are
printed as a benchmark record instead.  The design for this test is recorded on
issue #4 (not committed to the repository).
"""

from __future__ import annotations

import datetime as dt
import os
import sys
import time
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import audit as audit_mod          # noqa: E402
from rtllink import report as report_mod        # noqa: E402
from rtllink import yosys as yosys_mod          # noqa: E402

AB_ENV = "RTLLINK_AUDIT_AB"
EXAMPLES_ENV = "RTLLINK_AUDIT_AB_EXAMPLES"

ALL_EXAMPLES = (
    "prim_fifo_sync",
    "prim_arbiter_ppc",
    "prim_fifo_async",
    "skid_buffer_x",
    "prim_arbiter_wide",
)

# Issue #4 acceptance keys, plus the other tri-state fields that must not
# diverge between backends.  Timing / backend keys are deliberately absent.
KEYS = (
    "pass", "status", "vacuity_status", "vacuity_ok",
    "mutants_killed", "mutants_survived", "mutants_total",
    "mutants_evaluated", "mutants_unknown", "mutants_ok", "mutants_kill_rate",
)

CC = {"pass": True, "checks": 1}


def _examples() -> tuple[str, ...]:
    raw = os.environ.get(EXAMPLES_ENV)
    if raw is None:
        return ALL_EXAMPLES
    names = tuple(filter(None, (n.strip() for n in raw.split(","))))
    unknown = [n for n in names if n not in ALL_EXAMPLES]
    if unknown:
        raise AssertionError(f"{EXAMPLES_ENV}: unknown example(s): {unknown}")
    return names


def _cfg(example: Path) -> dict:
    return {
        "repo_root": ROOT,
        "example_dir": example,
        "contract": example / "contract.json",
        "vacuity": example / "audit" / "vacuity.lean",
        "mutants_dir": example / "audit" / "mutants",
    }


def _semantics(detail: dict) -> tuple:
    """Everything the two backends must agree on, including raw exit codes."""
    return (
        tuple(detail[key] for key in KEYS),
        tuple((m["file"], m["status"], m["killed"], m["exit_code"])
              for m in detail["mutants"]),
        report_mod.exit_code([report_mod.StepResult("audit", detail["status"])]),
    )


def _clean_env() -> dict:
    env = dict(os.environ)
    env.pop(audit_mod.AUDIT_BACKEND_ENV, None)
    env.pop("RTLLINK_AUDIT_JOBS", None)
    return env


class ExampleInventoryTests(unittest.TestCase):
    """Cheap guard so an opt-in run cannot silently compare an empty set."""

    def test_all_five_examples_have_vacuity_and_mutants(self):
        for name in ALL_EXAMPLES:
            example = ROOT / "examples" / name
            with self.subTest(example=name):
                self.assertTrue((example / "design.toml").is_file())
                self.assertTrue((example / "audit" / "vacuity.lean").is_file())
                mutants = sorted((example / "audit" / "mutants").glob("*.lean"))
                self.assertTrue(mutants, f"no mutants for {name}")


@unittest.skipUnless(os.environ.get(AB_ENV) == "1",
                     f"set {AB_ENV}=1 for the slow real-backend A/B")
class AuditBackendABTests(unittest.TestCase):
    """process (default jobs) and lean-meta must reach the same verdict."""

    def test_all_examples_agree_and_record_benchmark(self):
        if not yosys_mod.lean_available():
            self.skipTest("lake env lean unavailable")
        env = _clean_env()
        for name in _examples():
            with self.subTest(example=name):
                example = ROOT / "examples" / name
                cfg = _cfg(example)
                results: dict[str, dict] = {}
                walls: dict[str, float] = {}
                for backend in ("process", "lean-meta"):
                    t0 = time.monotonic()
                    with mock.patch.dict(os.environ, env, clear=True):
                        results[backend] = audit_mod.run(
                            dict(cfg, audit_backend=backend),
                            crosscheck_result=dict(CC))
                    walls[backend] = round(time.monotonic() - t0, 2)
                    detail = results[backend]
                    print(
                        f"BENCH date={dt.datetime.now().astimezone().isoformat(timespec='seconds')} "
                        f"example={name} backend={backend} "
                        f"jobs={detail.get('audit_jobs', 'n/a')} "
                        f"source={detail.get('audit_jobs_source', 'n/a')} "
                        f"cpu={os.cpu_count()} wall_s={walls[backend]} "
                        f"status={detail['status']} "
                        f"killed={detail['mutants_killed']}/{detail['mutants_evaluated']} "
                        f"unknown={detail['mutants_unknown']}",
                        flush=True,
                    )
                process, meta = results["process"], results["lean-meta"]
                for key in KEYS:
                    self.assertEqual(process[key], meta[key], f"{name}: {key}")
                self.assertEqual(
                    [(m["file"], m["status"], m["killed"], m["exit_code"])
                     for m in process["mutants"]],
                    [(m["file"], m["status"], m["killed"], m["exit_code"])
                     for m in meta["mutants"]],
                    f"{name}: per-mutant status/killed/exit_code",
                )
                # Raw lean rc plus the CLI exit code derived from status.
                self.assertEqual(
                    report_mod.exit_code(
                        [report_mod.StepResult("audit", process["status"])]),
                    report_mod.exit_code(
                        [report_mod.StepResult("audit", meta["status"])]),
                    f"{name}: exit_code",
                )
                self.assertEqual(_semantics(process), _semantics(meta), name)


if __name__ == "__main__":
    unittest.main()
