"""Issue #165 item 4: structured failure diagnostics for agent iteration.

The projection is pure over ``StepResult`` objects: no Lean, no Yosys, no
files.  These tests pin the additive schema, determinism, PASS backward
compatibility, single-JSON CLI behaviour, ``--no-report`` non-pollution, and
sign-off digest neutrality.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue165_diagnostics -v
"""

from __future__ import annotations

import io
import json
import sys
import tempfile
import unittest
from contextlib import ExitStack, redirect_stderr, redirect_stdout
from dataclasses import replace
from pathlib import Path
from types import SimpleNamespace
from unittest.mock import patch

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))
sys.path.insert(0, str(ROOT))

from rtllink import audit as audit_mod                # noqa: E402
from rtllink import cli as cli_mod                    # noqa: E402
from rtllink import crosscheck as crosscheck_mod      # noqa: E402
from rtllink import diagnostics as diagnostics_mod    # noqa: E402
from rtllink import ir as ir_mod                      # noqa: E402
from rtllink import report as report_mod              # noqa: E402
from rtllink import signoff as signoff_mod            # noqa: E402
from rtllink import xcheck as xcheck_mod              # noqa: E402
from rtllink.config import ConfigError, load_config   # noqa: E402

EXAMPLE = ROOT / "examples" / "prim_fifo_sync"
DESIGN = EXAMPLE / "design.toml"


def _cfg() -> SimpleNamespace:
    return SimpleNamespace(name="prim_fifo_sync", top="prim_fifo_sync",
                           warnings=(), example_dir=EXAMPLE)


def _report(steps: list[report_mod.StepResult]) -> dict:
    return report_mod.build_report(_cfg(), steps)


def _only(report: dict, kind: str) -> dict:
    matches = [item for item in report["diagnostics"] if item["kind"] == kind]
    assert len(matches) == 1, matches
    return matches[0]


def _assert_common(test: unittest.TestCase, item: dict, *,
                   kind: str, severity: str, status: str, step: str) -> None:
    test.assertEqual(item["schema_version"], 1)
    test.assertEqual(item["kind"], kind)
    test.assertEqual(item["severity"], severity)
    test.assertEqual(item["status"], status)
    test.assertEqual(item["step"], step)
    test.assertTrue(isinstance(item["message"], str) and item["message"])
    test.assertTrue(isinstance(item["hints"], list) and item["hints"])
    test.assertNotIn("timestamp", item)


class BackwardCompatibilityTests(unittest.TestCase):
    def test_pass_report_has_no_diagnostics_and_markdown_is_unchanged(self):
        steps = [
            report_mod.StepResult("inventory", report_mod.PASS, detail={"cells": 1}),
            report_mod.StepResult("gen", report_mod.PASS, detail={"checks": 2}),
            report_mod.StepResult("crosscheck", report_mod.PASS,
                                  detail={"checks": 3, "pass": True}),
            report_mod.StepResult("audit", report_mod.PASS,
                                  detail={"mutants_killed": 1,
                                          "mutants_evaluated": 1}),
            report_mod.StepResult("xcheck", report_mod.SKIP, message="disabled",
                                  detail={"status": "SKIP"}),
        ]
        report = _report(steps)
        self.assertEqual(
            set(report),
            {"schema_version", "tool", "design", "top", "timestamp",
             "exit_code", "summary", "steps", "warnings"},
        )
        self.assertNotIn("diagnostics", report)
        md = report_mod.markdown(report)
        self.assertNotIn("## Diagnostics", md)
        json.dumps(report)  # still a single plain JSON object

    def test_diagnostics_are_deterministic_across_runs(self):
        def make():
            detail = {
                "pass": False, "checks": 2,
                "failures": ["vector 0: probe [1] != netlist [0]"],
                "sources": [{"name": "b", "src": "b.sv:2"},
                            {"name": "a", "src": "a.sv:1"}],
                "counterexample_vcd": {
                    "path": "counterexample.vcd", "sha256": "f" * 64,
                    "kind": "crosscheck-mismatch",
                },
            }
            return _report([
                report_mod.StepResult("gen", report_mod.PASS, detail={}),
                report_mod.StepResult("crosscheck", report_mod.FAIL,
                                      detail=detail, message="crosscheck FAIL"),
            ])
        first = make()
        second = make()
        self.assertEqual(first["diagnostics"], second["diagnostics"])
        self.assertEqual(
            json.dumps(first["diagnostics"], sort_keys=True),
            json.dumps(second["diagnostics"], sort_keys=True),
        )
        self.assertEqual(
            [item["name"] for item in first["diagnostics"][0]["sources"]],
            ["a", "b"],
        )

    def test_signoff_canonical_gate_ignore_diagnostics_but_file_ref_binds_bytes(self):
        from tests.test_signoff import default_lean_equiv, fixture_report

        cfg = load_config(DESIGN)
        base = fixture_report(cfg)
        self.assertNotIn("diagnostics", base)  # PASS fixture has no key
        failed = _report([report_mod.StepResult(
            "crosscheck", report_mod.FAIL,
            detail={"failures": ["bit mismatch"]}, message="crosscheck FAIL",
        )])
        with_diag = json.loads(json.dumps(base))
        with_diag["diagnostics"] = failed["diagnostics"]
        signoff_mod.validate_report(with_diag)
        signoff_mod.validate_report(base)
        self.assertEqual(
            signoff_mod.canonical_report(with_diag),
            signoff_mod.canonical_report(base),
        )
        # File-sourced manifests bind the raw report.json bytes as before:
        # adding diagnostics changes report_ref.sha256 and the manifest digest,
        # even though canonical_report() and the gate assessment are unchanged.
        raw_base = (json.dumps(base, indent=2) + "\n").encode("utf-8")
        raw_with = (json.dumps(with_diag, indent=2) + "\n").encode("utf-8")
        sha_base = signoff_mod.bytes_sha256(raw_base)
        sha_with = signoff_mod.bytes_sha256(raw_with)
        self.assertNotEqual(sha_base, sha_with)
        common = {"report_path": "report.json",
                  "lean_equiv": default_lean_equiv(cfg)}
        m_base = signoff_mod.build_manifest(
            cfg, base, report_sha256=sha_base, **common)
        m_with = signoff_mod.build_manifest(
            cfg, with_diag, report_sha256=sha_with, **common)
        self.assertEqual(m_base["body"]["report_ref"]["sha256"], sha_base)
        self.assertEqual(m_with["body"]["report_ref"]["sha256"], sha_with)
        self.assertNotEqual(m_base["digest"], m_with["digest"])
        self.assertEqual(m_base["assessment"]["result"],
                         m_with["assessment"]["result"])
        self.assertEqual(m_base["assessment"]["reasons"],
                         m_with["assessment"]["reasons"])
        # Stdin-sourced reports use canonical_report() inline, so the digest
        # does not change when only diagnostics differ.
        stdin_common = {"report_source": "stdin", "report_path": "<stdin>",
                        "report_sha256": "0" * 64,
                        "lean_equiv": default_lean_equiv(cfg)}
        s_base = signoff_mod.build_manifest(
            cfg, base,
            report_inline=signoff_mod.canonical_report(base), **stdin_common)
        s_with = signoff_mod.build_manifest(
            cfg, with_diag,
            report_inline=signoff_mod.canonical_report(with_diag),
            **stdin_common)
        self.assertEqual(s_base["digest"], s_with["digest"])
        self.assertEqual(s_base["body"]["report_ref"],
                         s_with["body"]["report_ref"])


class FailureKindTests(unittest.TestCase):
    def test_crosscheck_mismatch_has_exact_facts_and_sources(self):
        record = {"path": "counterexample.vcd", "sha256": "a" * 64,
                  "kind": "crosscheck-mismatch",
                  "sources": [{"name": "cell", "src": "my_ctrl.sv:12"}]}
        report = _report([report_mod.StepResult(
            "crosscheck", report_mod.FAIL,
            message="crosscheck FAIL: 1 failure",
            detail={
                "pass": False, "checks": 2,
                "failures": ["vector 0: probe [1] != netlist [0]"],
                "sources": [{"name": "cell", "src": "my_ctrl.sv:12"}],
                "counterexample_vcd": record,
            },
        )])
        self.assertEqual(report["exit_code"], 1)
        item = _only(report, "crosscheck_fail")
        _assert_common(self, item, kind="crosscheck_fail", severity="error",
                       status="FAIL", step="crosscheck")
        self.assertEqual(item["failures"], ["vector 0: probe [1] != netlist [0]"])
        self.assertEqual(item["sources"], [{"name": "cell", "src": "my_ctrl.sv:12"}])
        self.assertEqual(item["counterexample"], {
            "path": "counterexample.vcd", "sha256": "a" * 64,
            "kind": "crosscheck-mismatch", "step": "crosscheck",
        })
        self.assertIn("counterexample.vcd", report_mod.markdown(report))

    def test_bv_decide_fail_uses_real_crosscheck_extraction_shape(self):
        record = {"path": "counterexample.vcd", "sha256": "b" * 64,
                  "kind": "bv_decide-counterexample"}
        # Real generic-crosscheck FAIL shape: no sat_model; variables live in
        # counterexample_extraction.variables.
        report = _report([report_mod.StepResult(
            "crosscheck", report_mod.FAIL,
            message="bv_decide FAIL: theorem",
            detail={
                "pass": False, "checks": 1,
                "failures": ["bv_decide FAIL: theorem: counterexample"],
                "sources": [{"name": "m", "src": "m.sv:3"}],
                "counterexample_extraction": {
                    "status": "diagnostics", "marker": "m",
                    "variables": ["x", "b"], "step": "crosscheck",
                },
                "counterexample_vcd": record,
            },
        )])
        item = _only(report, "bv_decide_fail")
        _assert_common(self, item, kind="bv_decide_fail", severity="error",
                       status="FAIL", step="crosscheck")
        self.assertEqual(item["signals"], ["b", "x"])
        self.assertEqual(item["counterexample"]["kind"],
                         "bv_decide-counterexample")
        self.assertEqual(item["counterexample"]["sha256"], "b" * 64)
        self.assertEqual(item["sources"], [{"name": "m", "src": "m.sv:3"}])

    def test_vacuity_fail_projects_reason_and_hint(self):
        report = _report([report_mod.StepResult(
            "audit", report_mod.FAIL,
            message="audit FAIL: vacuity=FAIL, mutants=1/1 killed",
            detail={
                "vacuity_status": "FAIL", "vacuity_ok": False,
                "vacuity_reason": "witness proof failed",
                "vacuity_output": "error: unsolved goals",
                "mutants": [{"file": "m1.lean", "status": "fail", "killed": True,
                             "author": "implementer"}],
                "mutants_killed": 1, "mutants_evaluated": 1,
            },
        )])
        item = _only(report, "vacuity_fail")
        _assert_common(self, item, kind="vacuity_fail", severity="error",
                       status="FAIL", step="audit")
        self.assertEqual(item["vacuity"], {
            "status": "FAIL", "ok": False, "reason": "witness proof failed",
        })
        self.assertEqual(item["reason"], "witness proof failed")
        self.assertEqual(item["failures"], ["witness proof failed"])
        self.assertTrue(any("vacuity" in hint.lower() for hint in item["hints"]))

    def test_vacuity_bv_decide_counterexample_attaches_vcd_and_signals(self):
        record = {"path": "counterexample.vcd", "sha256": "c" * 64,
                  "kind": "bv_decide-counterexample"}
        report = _report([report_mod.StepResult(
            "audit", report_mod.FAIL,
            detail={
                "vacuity_status": "FAIL", "vacuity_ok": False,
                "vacuity_reason": "",
                "sat_model": {"z": [1]},
                "counterexample_vcd": record,
                "mutants": [],
            },
        )])
        item = _only(report, "vacuity_fail")
        self.assertEqual(item["counterexample"]["path"], "counterexample.vcd")
        self.assertEqual(item["signals"], ["z"])
        self.assertEqual(item["vacuity"]["status"], "FAIL")

    def test_surviving_mutant_and_unknown_mutant_are_separate(self):
        report = _report([report_mod.StepResult(
            "audit", report_mod.FAIL,
            detail={
                "mutants": [
                    {"file": "auto_reset_drop_c.lean", "status": "ok",
                     "killed": False, "author": "implementer",
                     "reason": "", "snippet": ""},
                    {"file": "indep_keep.lean", "status": "fail",
                     "killed": True, "author": "independent"},
                    {"file": "auto_timeout.lean", "status": "timeout",
                     "killed": None, "author": "implementer",
                     "reason": "timed out after 300 s", "snippet": ""},
                    {"file": "indep_unknown.lean", "status": "unknown",
                     "killed": None, "author": "independent",
                     "reason": "terminated by signal 9", "snippet": ""},
                ],
                "auto_mutants": {"entries": [{
                    "file": "auto_reset_drop_c.lean",
                    "operator": "reset_drop", "cell": "$adff$c",
                }]},
            },
        )])
        self.assertEqual(
            [item["kind"] for item in report["diagnostics"]],
            ["mutant_survived", "mutant_unknown", "mutant_unknown"],
        )
        survived = report["diagnostics"][0]
        _assert_common(self, survived, kind="mutant_survived", severity="error",
                       status="FAIL", step="audit")
        self.assertEqual(survived["target"], "auto_reset_drop_c.lean")
        self.assertEqual(survived["mutant"]["file"], "auto_reset_drop_c.lean")
        self.assertEqual(survived["mutant"]["name"], "auto_reset_drop_c")
        self.assertEqual(survived["mutant"]["status"], "ok")
        self.assertIs(survived["mutant"]["killed"], False)
        self.assertEqual(survived["mutant"]["author"], "implementer")
        self.assertEqual(survived["mutant"]["operator"], "reset_drop")
        self.assertEqual(survived["mutant"]["cell"], "$adff$c")
        timeout = report["diagnostics"][1]
        self.assertEqual(timeout["severity"], "warning")
        self.assertEqual(timeout["status"], "TIMEOUT")
        self.assertEqual(timeout["mutant"]["reason"], "timed out after 300 s")
        unknown = report["diagnostics"][2]
        self.assertEqual(unknown["status"], "UNKNOWN")
        md = report_mod.markdown(report)
        self.assertIn("mutant survived: auto_reset_drop_c", md)
        self.assertIn("indep_unknown.lean", md)

    def test_xcheck_fail_projects_witness_and_vcd(self):
        record = {"path": "counterexample.vcd", "sha256": "d" * 64,
                  "kind": "stateful-x"}
        report = _report([report_mod.StepResult(
            "xcheck", report_mod.FAIL, message="stateful-x-detector: FAIL",
            detail={
                "pass": False, "checks": 10,
                "failures": ["mux4 .x .case1: got 'one', want 'x'"],
                "counterexample": {"select": True, "mux_reg": False},
                "counterexample_vcd": record,
                "sources": [{"name": "mux4", "src": "rtl/skid_buffer.sv:25"}],
            },
        )])
        item = _only(report, "xcheck_fail")
        _assert_common(self, item, kind="xcheck_fail", severity="error",
                       status="FAIL", step="xcheck")
        self.assertEqual(item["signals"], ["mux_reg", "select"])
        self.assertEqual(item["counterexample"]["kind"], "stateful-x")
        self.assertEqual(item["sources"][0]["src"], "rtl/skid_buffer.sv:25")

    def test_contract_and_axiom_failures_are_structured(self):
        report = _report([report_mod.StepResult(
            "audit", report_mod.FAIL,
            detail={
                "contract_errors": ["nl_spec too short"],
                "vacuity_status": "OK", "vacuity_ok": True,
                "mutants": [],
                "axioms": {"ok": False, "custom_axioms": ["badAx"],
                           "native_decide": False, "bv_decide": False,
                           "bv_decide_allowed": False},
            },
        )])
        kinds = [item["kind"] for item in report["diagnostics"]]
        self.assertEqual(kinds, ["contract_error", "axiom_error"])
        contract = report["diagnostics"][0]
        _assert_common(self, contract, kind="contract_error",
                       severity="error", status="FAIL", step="audit")
        self.assertEqual(contract["message"], "nl_spec too short")
        axiom = report["diagnostics"][1]
        _assert_common(self, axiom, kind="axiom_error", severity="error",
                       status="FAIL", step="audit")
        self.assertEqual(axiom["failures"], ["badAx"])

    def test_empty_optional_strings_are_omitted_for_real_audit_shape(self):
        report = _report([
            report_mod.StepResult("crosscheck", report_mod.FAIL, detail={
                "pass": False, "checks": 1, "failures": ["bit mismatch"],
                "reason": "",
            }),
            report_mod.StepResult("audit", report_mod.FAIL, detail={
                "reason": "",
                "vacuity_status": "FAIL", "vacuity_ok": False,
                "vacuity_reason": "",
                "mutants": [{"file": "auto_x.lean", "status": "ok",
                             "killed": False, "author": "implementer",
                             "reason": "", "snippet": ""}],
                "axioms": {"ok": True},
            }),
        ])
        self.assertEqual(
            [item["kind"] for item in report["diagnostics"]],
            ["crosscheck_fail", "vacuity_fail", "mutant_survived"],
        )
        for item in report["diagnostics"]:
            self.assertNotIn("reason", item)
        vacuity = report["diagnostics"][1]
        self.assertEqual(vacuity["vacuity"], {"status": "FAIL", "ok": False})
        self.assertNotIn("failures", vacuity)
        mutant = report["diagnostics"][2]["mutant"]
        self.assertNotIn("reason", mutant)
        self.assertNotIn("snippet", mutant)
        self.assertNotIn('"reason": ""', json.dumps(report["diagnostics"]))

    def test_audit_fail_with_unresolved_vacuity_is_warning_not_vacuity_fail(self):
        for vac_status in ("TIMEOUT", "UNKNOWN"):
            with self.subTest(vacuity=vac_status):
                report = _report([report_mod.StepResult(
                    "audit", report_mod.FAIL, detail={
                        "contract_errors": ["bad contract"],
                        "vacuity_status": vac_status, "vacuity_ok": None,
                        "vacuity_reason": "lean unresolved",
                        "mutants": [], "axioms": {"ok": True},
                    },
                )])
                self.assertEqual(
                    [item["kind"] for item in report["diagnostics"]],
                    ["contract_error", "unresolved"],
                )
                item = report["diagnostics"][1]
                _assert_common(self, item, kind="unresolved", severity="warning",
                               status=vac_status, step="audit")
                self.assertEqual(item["vacuity"], {
                    "status": vac_status, "ok": None,
                    "reason": "lean unresolved",
                })
                self.assertTrue(any("TIMEOUT/UNKNOWN" in hint
                                    for hint in item["hints"]))
                self.assertFalse(any("vacuity witness failed" in hint
                                     or "antecedent" in hint
                                     for hint in item["hints"]))
                self.assertNotIn("vacuity_fail",
                                 [d["kind"] for d in report["diagnostics"]])

    def test_audit_fail_propagated_from_crosscheck_does_not_duplicate(self):
        crosscheck_detail = {
            "pass": False, "checks": 2, "failures": ["bit mismatch"],
            "reason": "",
        }
        audit_detail = {
            "vacuity_status": "OK", "vacuity_ok": True,
            "mutants": [{"file": "m.lean", "status": "fail", "killed": True}],
            "mutants_killed": 1, "mutants_evaluated": 1, "mutants_ok": True,
            "axioms": {"ok": True},
            "crosscheck": {"pass": False, "checks": 2,
                           "failures": ["bit mismatch"]},
            "reason": "",
        }
        report = _report([
            report_mod.StepResult("crosscheck", report_mod.FAIL,
                                  detail=crosscheck_detail,
                                  message="crosscheck FAIL"),
            report_mod.StepResult("audit", report_mod.FAIL,
                                  detail=audit_detail,
                                  message="audit FAIL: crosscheck=FAIL"),
        ])
        self.assertEqual([d["kind"] for d in report["diagnostics"]],
                         ["crosscheck_fail"])
        # A genuinely audit-owned fallback (no nested crosscheck failure) is
        # still emitted so an unknown FAIL shape is never silent.
        fallback = _report([report_mod.StepResult(
            "audit", report_mod.FAIL, detail={
                "vacuity_status": "OK", "vacuity_ok": True,
                "mutants": [], "mutants_ok": False,
                "axioms": {"ok": True}, "reason": "",
            },
        )])
        self.assertEqual([d["kind"] for d in fallback["diagnostics"]],
                         ["step_fail"])

    def test_config_and_runtime_errors_are_distinguished(self):
        report = _report([
            report_mod.StepResult("gen", report_mod.ERROR, error_kind="config",
                                  message="error: ConfigError: bad netlist"),
            report_mod.StepResult("audit", report_mod.ERROR, error_kind="runtime",
                                  message="error: RuntimeError: boom"),
        ])
        self.assertEqual(report["exit_code"], 2)
        config = _only(report, "config_error")
        _assert_common(self, config, kind="config_error", severity="error",
                       status="ERROR", step="gen")
        self.assertIn("exit 2", config["hints"][0])
        runtime = _only(report, "runtime_error")
        _assert_common(self, runtime, kind="runtime_error", severity="error",
                       status="ERROR", step="audit")

    def test_timeout_and_unknown_are_unresolved_warnings_not_fails(self):
        report = _report([
            report_mod.StepResult("audit", report_mod.TIMEOUT,
                                  message="audit TIMEOUT",
                                  detail={"reason": "lean timeout"}),
            report_mod.StepResult("crosscheck", report_mod.UNKNOWN,
                                  message="crosscheck UNKNOWN",
                                  detail={"reason": "cannot run lake"}),
        ])
        self.assertEqual(report["exit_code"], 3)
        items = report["diagnostics"]
        self.assertEqual([item["kind"] for item in items],
                         ["unresolved", "unresolved"])
        for item, status, step, reason in (
                (items[0], "TIMEOUT", "audit", "lean timeout"),
                (items[1], "UNKNOWN", "crosscheck", "cannot run lake")):
            _assert_common(self, item, kind="unresolved", severity="warning",
                           status=status, step=step)
            self.assertEqual(item["reason"], reason)
            self.assertNotIn("counterexample_vcd", item)


class CliContractTests(unittest.TestCase):
    def _args(self, *, json_: bool = True, no_report: bool = True):
        return SimpleNamespace(
            config=DESIGN, json=json_, no_write=True, skip_crosscheck=False,
            audit_backend=None, lean_timeout=None, no_report=no_report,
        )

    def _patch_steps(self, stack: ExitStack) -> None:
        stack.enter_context(patch.object(
            ir_mod, "inventory", return_value={"pass": True, "cells": 1}))
        stack.enter_context(patch.object(
            cli_mod, "_run_gen", return_value={"ok": True, "pass": True,
                                               "cells": 1}))
        stack.enter_context(patch.object(
            crosscheck_mod, "run", return_value={"pass": False, "checks": 2,
                                                 "failures": ["bit mismatch"],
                                                 "sources": [
                                                     {"name": "c",
                                                      "src": "a.sv:1"}]}))
        stack.enter_context(patch.object(
            audit_mod, "run", return_value={"pass": True, "ok": True,
                                            "checks": 1}))
        stack.enter_context(patch.object(
            xcheck_mod, "run", return_value={"pass": True, "checks": 1}))

    def test_check_json_stdout_is_one_object_with_diagnostics(self):
        with ExitStack() as stack:
            self._patch_steps(stack)
            out, err = io.StringIO(), io.StringIO()
            with redirect_stdout(out), redirect_stderr(err):
                code = cli_mod.cmd_check(self._args(json_=True, no_report=True))
        self.assertEqual(code, 1)
        payload = json.loads(out.getvalue())
        # Existing canonical FAIL source line stays on stderr; stdout is one JSON.
        self.assertEqual(err.getvalue(),
                         "error: crosscheck FAIL [src: c=a.sv:1]\n")
        self.assertEqual(payload["exit_code"], 1)
        item = _only(payload, "crosscheck_fail")
        self.assertEqual(item["failures"], ["bit mismatch"])
        self.assertEqual(item["sources"], [{"name": "c", "src": "a.sv:1"}])
        self.assertNotIn("reports:", out.getvalue())

    def test_config_error_exit2_is_a_single_json_with_diagnostic(self):
        with ExitStack() as stack:
            stack.enter_context(patch.object(
                ir_mod, "inventory", side_effect=ConfigError("bad input")))
            stack.enter_context(patch.object(
                cli_mod, "_run_gen", return_value={"ok": True, "pass": True}))
            stack.enter_context(patch.object(
                crosscheck_mod, "run", return_value={"pass": True, "checks": 1}))
            stack.enter_context(patch.object(
                audit_mod, "run", return_value={"pass": True, "ok": True}))
            stack.enter_context(patch.object(
                xcheck_mod, "run", return_value={"pass": True, "checks": 1}))
            out, err = io.StringIO(), io.StringIO()
            with redirect_stdout(out), redirect_stderr(err):
                code = cli_mod.cmd_check(self._args(json_=True, no_report=True))
        self.assertEqual(code, 2)
        payload = json.loads(out.getvalue())
        self.assertEqual(payload["exit_code"], 2)
        item = _only(payload, "config_error")
        self.assertEqual(item["step"], "inventory")
        self.assertEqual(item["status"], "ERROR")
        self.assertTrue(err.getvalue().startswith("error: "))

    def test_no_report_preserves_existing_report_files(self):
        cfg = load_config(DESIGN)
        with tempfile.TemporaryDirectory(prefix="rtllink-issue165-") as tmp:
            example_dir = Path(tmp)
            existing_json = example_dir / "report.json"
            existing_md = example_dir / "report.md"
            existing_json.write_text('{"sentinel": true}\n', encoding="utf-8")
            existing_md.write_text("sentinel report\n", encoding="utf-8")
            temp_cfg = replace(cfg, example_dir=example_dir)
            with ExitStack() as stack:
                stack.enter_context(patch.object(cli_mod, "_load",
                                                 return_value=temp_cfg))
                self._patch_steps(stack)
                out, err = io.StringIO(), io.StringIO()
                with redirect_stdout(out), redirect_stderr(err):
                    code = cli_mod.cmd_check(
                        self._args(json_=True, no_report=True))
            self.assertEqual(code, 1)
            self.assertEqual(json.loads(out.getvalue())["exit_code"], 1)
            self.assertEqual(err.getvalue(),
                             "error: crosscheck FAIL [src: c=a.sv:1]\n")
            self.assertEqual(existing_json.read_text(encoding="utf-8"),
                             '{"sentinel": true}\n')
            self.assertEqual(existing_md.read_text(encoding="utf-8"),
                             "sentinel report\n")

    def test_no_report_human_output_unchanged_on_pass(self):
        with ExitStack() as stack:
            self._patch_steps(stack)
            # make every step pass so only the PASS output contract is tested
            for target, method in (
                    (crosscheck_mod, "run"),
                    (audit_mod, "run"),
                    (xcheck_mod, "run")):
                stack.enter_context(patch.object(
                    target, method, return_value={"pass": True, "ok": True,
                                                  "checks": 1}))
            out, err = io.StringIO(), io.StringIO()
            with redirect_stdout(out), redirect_stderr(err):
                code = cli_mod.cmd_check(self._args(json_=False, no_report=True))
        self.assertEqual(code, 0)
        self.assertEqual(err.getvalue(), "")
        self.assertNotIn("Diagnostics", out.getvalue())
        self.assertNotIn("reports:", out.getvalue())


if __name__ == "__main__":
    unittest.main()
