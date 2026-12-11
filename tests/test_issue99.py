"""Issue #99: bv_decide SAT counterexample -> standard VCD.

Lean is never run here.  The exact Lean 4.36 diagnostic from a failing
``bv_decide`` proof is used as a mock, then the parsed assignment is checked
through the shared #71 writer, report projection and signoff binding.  The VCD
bytes are deterministic, so SHA-256 and GTKWave/Surfer readability are stable.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue99 -v
"""

from __future__ import annotations

import hashlib
import io
import json
import shutil
import sys
import tempfile
import unittest
from contextlib import ExitStack, redirect_stderr, redirect_stdout
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))
sys.path.insert(0, str(ROOT))

from rtllink import audit as audit_mod                  # noqa: E402
from rtllink import bv_decide_cex as bvcex_mod          # noqa: E402
from rtllink import cli as cli_mod                      # noqa: E402
from rtllink import crosscheck as crosscheck_mod        # noqa: E402
from rtllink import generic_xcheck as generic_mod       # noqa: E402
from rtllink import report as report_mod                # noqa: E402
from rtllink import signoff as signoff_mod              # noqa: E402
from rtllink import xcheck as xcheck_mod                # noqa: E402
from rtllink.config import ConfigError, load_config     # noqa: E402

GENERIC_IMAGE = ROOT / "tests" / "fixtures" / "generic" / "my_ctrl.json"

# Verbatim output of `lake env lean` on the pinned v4.36.0 toolchain for
# `example (x : BitVec 4) (b : Bool) : x = 0 && b = true := by bv_decide`.
LEAN_CEX = (
    "Probe.lean:5:2: error: The prover found a counterexample, "
    "consider the following assignment:\n"
    "x = 15#4\n"
    "b = false\n"
)
UNSUPPORTED = (
    "Spec.lean:9:2: error: None of the hypotheses are in the supported "
    "BitVec fragment after applying preprocessing.\n"
)


def _cfg(tmp: Path, **extra: object) -> dict:
    return {"example_dir": tmp, "netlist": GENERIC_IMAGE,
            "repo_root": ROOT, "emit_vcd": True, **extra}


def _detail(status: str = report_mod.FAIL) -> dict:
    return {"status": status, "failures": ["bv_decide SAT model violates the property"]}


class DiagnosticParserTests(unittest.TestCase):
    def test_real_probe_assignment_becomes_width_preserving_bits(self):
        model = bvcex_mod.parse_assignments(LEAN_CEX)
        self.assertEqual(model, {"x": [1, 1, 1, 1], "b": [0]})
        self.assertTrue(bvcex_mod.has_failure(LEAN_CEX))

    def test_value_forms(self):
        self.assertEqual(bvcex_mod.parse_value("10"), [1, 0, 1, 0])
        self.assertEqual(bvcex_mod.parse_value("3#5"), [0, 0, 0, 1, 1])
        self.assertEqual(bvcex_mod.parse_value("0xa#4"), [1, 0, 1, 0])
        self.assertEqual(bvcex_mod.parse_value("true"), [1])
        self.assertIsNone(bvcex_mod.parse_value("BitVec.ofNat 4 3"))

    def test_unsupported_fragment_has_no_witness(self):
        self.assertEqual(bvcex_mod.parse_assignments(UNSUPPORTED), {})
        self.assertFalse(bvcex_mod.has_failure(UNSUPPORTED))
        self.assertEqual(bvcex_mod.parse_assignments(None), {})
        marker_only = "error: " + bvcex_mod.MARKER + "\nsome other message\n"
        self.assertEqual(bvcex_mod.parse_assignments(marker_only), {})

    def test_non_assignment_text_ends_the_block(self):
        text = (bvcex_mod.MARKER + "\nx = 3#2\nall goals completed! \U0001f431\n"
                "b = true\n")
        self.assertEqual(bvcex_mod.parse_assignments(text), {"x": [1, 1]})


class VcdGenerationTests(unittest.TestCase):
    def test_fail_writes_standard_vcd_with_model_and_src(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            detail = bvcex_mod.attach(
                _cfg(directory), _detail(), lean_output=LEAN_CEX,
                theorem="RTLLink.Spec.SvaSpec.p")
            record = detail["counterexample_vcd"]
            path = directory / record["path"]
            self.assertEqual(record["path"], "counterexample.vcd")
            self.assertEqual(record["kind"], "bv_decide-counterexample")
            self.assertEqual(record["sha256"], hashlib.sha256(path.read_bytes()).hexdigest())
            text = path.read_text(encoding="utf-8")
            for token in ("$timescale 1ns $end", "$scope module rtllink $end",
                          "$var wire 1 ! fail $end", '$var wire 1 " b $end',
                          '$var wire 4 % x $end', "$comment",
                          bvcex_mod.MARKER,
                          "src: $xor$my_ctrl.sv:12$5=my_ctrl.sv:12",
                          "$dumpvars", 'b1111 %', '0 "'):
                self.assertIn(token, text)
            self.assertEqual(detail["vcd_sha256"], record["sha256"])
            self.assertEqual(detail["sat_model"], {"x": [1, 1, 1, 1], "b": [0]})
            self.assertEqual(detail["counterexample_extraction"]["status"],
                             "diagnostics")
            self.assertIn("[src: $add$my_ctrl.sv:13$6=my_ctrl.sv:13",
                          detail["failures"][0])

    def test_vcd_bytes_are_deterministic(self):
        digests = []
        for _ in range(2):
            with tempfile.TemporaryDirectory() as tmp:
                directory = Path(tmp)
                bvcex_mod.attach(_cfg(directory), _detail(), lean_output=LEAN_CEX)
                digests.append(hashlib.sha256(
                    (directory / "counterexample.vcd").read_bytes()).hexdigest())
        self.assertEqual(digests[0], digests[1])

    def test_crosscheck_consumes_parsed_bv_decide_output(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            cfg = _cfg(directory, emitter="generic")
            failed = {
                "pass": False, "ok": False, "checks": 1,
                "failures": ["bv_decide SAT model violates the property"],
                "script": "crosscheck/generic", "lean_output": LEAN_CEX,
            }
            result = crosscheck_mod._attach_counterexample(cfg, failed)
            self.assertFalse(result["pass"])
            text = (directory / "counterexample.vcd").read_text(encoding="utf-8")
            for token in ('$var wire 4 % x $end', 'b1111 %', "src: ",
                          "my_ctrl.sv:12", "bv_decide counterexample"):
                self.assertIn(token, text)
            self.assertEqual(result["counterexample_vcd"]["kind"],
                             bvcex_mod.KIND)
            self.assertEqual(result["vcd_sha256"], hashlib.sha256(
                (directory / "counterexample.vcd").read_bytes()).hexdigest())

    def test_generic_probe_carries_a_real_counterexample_diagnostic(self):
        def fake(argv, **kwargs):
            return SimpleNamespace(returncode=1, stdout="", stderr=LEAN_CEX)

        with tempfile.TemporaryDirectory(prefix="rtllink-99-probe-") as tmp:
            flat, _ = _flat_probe(tmp)
            with mock.patch.object(generic_mod.subprocess, "run", side_effect=fake):
                result = generic_mod.run(flat)
            self.assertEqual(result["status"], report_mod.FAIL)
            self.assertIn(bvcex_mod.MARKER, result["lean_output"])
            self.assertEqual(bvcex_mod.parse_assignments(result["lean_output"]),
                             {"x": [1, 1, 1, 1], "b": [0]})


def _flat_probe(tmp: str) -> tuple[dict, Path]:
    from tests.test_issue91 import _flat
    return _flat(tmp, vectors=2)


class NonGenerationTests(unittest.TestCase):
    def test_only_fail_writes_a_vcd(self):
        for status in (report_mod.PASS, report_mod.SKIP, report_mod.TIMEOUT,
                       report_mod.UNKNOWN):
            with self.subTest(status=status), tempfile.TemporaryDirectory() as tmp:
                directory = Path(tmp)
                detail = bvcex_mod.attach(
                    _cfg(directory), _detail(status), lean_output=LEAN_CEX)
                self.assertNotIn("counterexample_vcd", detail)
                self.assertFalse((directory / "counterexample.vcd").exists())

    def test_fail_without_assignment_is_unknown_with_a_reason(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            with mock.patch.object(audit_mod, "run_lean",
                                   return_value=(1, 0.1, UNSUPPORTED)):
                detail = bvcex_mod.verify_lean(
                    directory / "Spec.lean", _cfg(directory), theorem="p")
            self.assertEqual(detail["status"], report_mod.UNKNOWN)
            self.assertIn(bvcex_mod.UNAVAILABLE, detail["reason"])
            self.assertNotIn("counterexample_vcd", detail)
            self.assertFalse((directory / "counterexample.vcd").exists())

    def test_verify_lean_routes_fail_pass_timeout_and_unknown(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            cases = [
                ((0, 0.1, "ok"), report_mod.PASS),
                ((1, 0.1, LEAN_CEX), report_mod.FAIL),
                ((None, 0.1, "timed out after 300 s"), report_mod.TIMEOUT),
                ((None, 0.1, "cannot run lake: missing"), report_mod.UNKNOWN),
            ]
            for fake, expected in cases:
                with self.subTest(expected=expected):
                    with mock.patch.object(audit_mod, "run_lean",
                                           return_value=fake):
                        detail = bvcex_mod.verify_lean(
                            directory / "Spec.lean", _cfg(directory))
                    self.assertEqual(detail["status"], expected)
                    wrote = (directory / "counterexample.vcd").exists()
                    self.assertEqual(wrote, expected == report_mod.FAIL)
                    if wrote:
                        (directory / "counterexample.vcd").unlink()

    def test_emit_vcd_false_keeps_a_real_fail_and_marks_the_extraction(self):
        """PR #104 review: no VCD is a config choice, not a missing witness."""
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            cfg = _cfg(directory, emit_vcd=False)
            detail = bvcex_mod.attach(
                cfg, _detail(), lean_output=LEAN_CEX, theorem="Spec.p")
            self.assertEqual(detail["status"], report_mod.FAIL)
            self.assertNotIn("counterexample_vcd", detail)
            self.assertNotIn("vcd_error", detail)
            self.assertFalse((directory / "counterexample.vcd").exists())
            self.assertEqual(detail["counterexample_extraction"]["status"],
                             "diagnostics")
            self.assertEqual(detail["sat_model"],
                             {"x": [1, 1, 1, 1], "b": [0]})

            with mock.patch.object(audit_mod, "run_lean",
                                   return_value=(1, 0.1, LEAN_CEX)):
                verified = bvcex_mod.verify_lean(
                    directory / "Spec.lean", cfg, theorem="Spec.p")
            self.assertEqual(verified["status"], report_mod.FAIL)
            self.assertNotIn("reason", verified)
            self.assertNotIn("counterexample_vcd", verified)
            self.assertEqual(verified["counterexample_extraction"]["status"],
                             "diagnostics")
            self.assertFalse((directory / "counterexample.vcd").exists())

    def test_audit_vacuity_fail_attaches_the_bv_decide_waveform(self):
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            vacuity = directory / "vacuity.lean"
            vacuity.write_text("example : True := by trivial\n", encoding="utf-8")
            mutants = directory / "mutants"
            mutants.mkdir()
            (mutants / "m.lean").write_text("example : False := by decide\n",
                                            encoding="utf-8")
            cfg = _cfg(directory, vacuity=vacuity, mutants_dir=mutants,
                       model=ROOT / "lean" / "RTLLink" / "Spec" / "Gen" /
                       "PrimFifoD2.lean",
                       link=ROOT / "lean" / "RTLLink" / "Spec" /
                       "PrimFifoLink.lean")
            fake = [(1, 0.1, LEAN_CEX), (1, 0.1, "error: unsolved goals")]
            with mock.patch.object(audit_mod, "resolve_lean_env",
                                   return_value=audit_mod.LeanContext(
                                       "lean", {}, 0.0)):
                with mock.patch.object(audit_mod, "run_lean_many",
                                       return_value=fake):
                    with mock.patch.object(crosscheck_mod, "run",
                                           return_value={"pass": True,
                                                         "checks": 1}):
                        result = audit_mod.run(cfg)
            self.assertEqual(result["status"], report_mod.FAIL)
            self.assertEqual(result["counterexample_vcd"]["kind"],
                             bvcex_mod.KIND)
            text = (directory / "counterexample.vcd").read_text(encoding="utf-8")
            self.assertIn(bvcex_mod.MARKER, text)
            self.assertIn("b1111 %", text)

    def test_audit_dead_mutant_never_creates_a_waveform(self):
        from tests.test_issue72 import fake_lean  # noqa: F401 (documents intent)
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            cfg = _cfg(directory, mutants_dir=directory / "mutants",
                       vacuity=directory / "vacuity.lean",
                       contract=GENERIC_IMAGE)
            # The vacuity file is missing here: no vacuity output, no VCD.
            with mock.patch.object(audit_mod, "run_lean_many",
                                   return_value=[(1, 0.1, LEAN_CEX)]):
                with mock.patch.object(crosscheck_mod, "run",
                                       return_value={"pass": True, "checks": 1}):
                    with mock.patch.object(audit_mod, "resolve_lean_env",
                                           return_value=audit_mod.LeanContext(
                                               "lean", {}, 0.0)):
                        result = audit_mod.run(cfg)
            self.assertNotIn("counterexample_vcd", result)
            self.assertFalse((directory / "counterexample.vcd").exists())


class ReportAndSignoffTests(unittest.TestCase):
    def test_report_projection_and_exit_code(self):
        with tempfile.TemporaryDirectory() as tmp:
            detail = bvcex_mod.attach(
                _cfg(Path(tmp)), _detail(), lean_output=LEAN_CEX)
            steps = [report_mod.StepResult("spec", report_mod.FAIL, detail=detail)]
            built = report_mod.build_report(SimpleNamespace(
                name="d", top="t", warnings=()), steps)
            self.assertEqual(built["exit_code"], 1)
            self.assertEqual(set(built["counterexample"]),
                             {"path", "sha256", "step", "kind", "sources"})
            self.assertEqual(built["counterexample"]["step"], "spec")
            self.assertEqual(built["counterexample"]["kind"],
                             "bv_decide-counterexample")
            self.assertEqual(built["counterexample"]["sources"][0]["src"],
                             "my_ctrl.sv:13")
            self.assertEqual(report_mod.exit_code([
                report_mod.StepResult("x", report_mod.PASS)]), 0)
            self.assertEqual(report_mod.exit_code([
                report_mod.StepResult("x", report_mod.UNKNOWN)]), 3)
            self.assertEqual(report_mod.exit_code([
                report_mod.StepResult("x", report_mod.FAIL,
                                      error_kind="config")]), 2)
            json.loads(json.dumps(built))

    def test_signoff_bundles_and_rehashes_the_vcd(self):
        from tests.test_signoff import fixture_report, manifest_for

        cfg = load_config(ROOT / "examples" / "prim_fifo_sync" / "design.toml")
        base_report = fixture_report(cfg)
        vcd_path = cfg.example_dir / "counterexample.vcd"
        vcd_path.write_text(LEAN_CEX, encoding="utf-8")
        self.addCleanup(vcd_path.unlink, missing_ok=True)
        report = json.loads(json.dumps(base_report))
        report["counterexample"] = {
            "path": "counterexample.vcd",
            "sha256": hashlib.sha256(LEAN_CEX.encode("utf-8")).hexdigest(),
            "step": "spec", "kind": "bv_decide-counterexample",
            "sources": [{"name": "module my_ctrl", "src": "my_ctrl.sv:12"}],
        }
        manifest = manifest_for(cfg, report)
        record = manifest["body"]["counterexample_vcd"]
        self.assertEqual(record["path"],
                         "examples/prim_fifo_sync/counterexample.vcd")
        self.assertEqual(record["sha256"], report["counterexample"]["sha256"])
        self.assertEqual(record["kind"], "bv_decide-counterexample")
        self.assertEqual(json.loads(signoff_mod.canonical_report(report))[
            "counterexample"], report["counterexample"])
        with tempfile.TemporaryDirectory() as tmp:
            directory = Path(tmp)
            (directory / "report.json").write_text(
                signoff_mod.canonical(report), encoding="utf-8")
            (directory / "signoff.json").write_text(
                json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
            self.assertEqual(signoff_mod.verify(directory / "signoff.json",
                                                cfg=cfg)["result"], "PASS")
            vcd_path.write_text("tampered\n", encoding="utf-8")
            assessment = signoff_mod.verify(directory / "signoff.json", cfg=cfg)
            self.assertIn("config:vcd_sha256_mismatch", assessment["reasons"])
            self.assertEqual(signoff_mod.assessment_exit(assessment), 2)
            vcd_path.unlink(missing_ok=True)
            missing = signoff_mod.verify(directory / "signoff.json", cfg=cfg)
            self.assertIn("config:vcd_missing", missing["reasons"])


class CliContractTests(unittest.TestCase):
    def _sva(self, tmp: Path) -> Path:
        path = tmp / "spec.sva"
        path.write_text(
            "module demo; cover property (req_i); "
            "assert property (req_i |-> ready_i); endmodule\n",
            encoding="utf-8")
        return path

    def _spec_args(self, path: Path, **extra: object) -> SimpleNamespace:
        values = dict(sva=str(path), config=None, out=str(path.parent),
                      module="RTLLink.Spec.SvaSpec", json=True, verify=True,
                      no_update_config=False)
        values.update(extra)
        return SimpleNamespace(**values)

    def test_verify_exit_codes_and_single_json(self):
        cases = [
            (report_mod.PASS, 0),
            (report_mod.FAIL, 1),
            (report_mod.TIMEOUT, 3),
            (report_mod.UNKNOWN, 3),
        ]
        for status, expected in cases:
            with self.subTest(status=status), tempfile.TemporaryDirectory() as tmp:
                source = self._sva(Path(tmp))
                detail = {"status": status, "failures": []}
                if status == report_mod.FAIL:
                    record = xcheck_mod.record_vcd(
                        _cfg(Path(tmp)), kind=bvcex_mod.KIND,
                        signals=[{"name": "fail", "width": 1,
                                  "values": [(0, 1)]}])
                    detail["counterexample_vcd"] = record
                out, err = io.StringIO(), io.StringIO()
                with mock.patch.object(bvcex_mod, "verify_lean",
                                       return_value=detail):
                    with redirect_stdout(out), redirect_stderr(err):
                        code = cli_mod.cmd_spec(self._spec_args(source))
                self.assertEqual(code, expected)
                payload = json.loads(out.getvalue())  # exactly one JSON object
                self.assertEqual(payload["verification"]["status"], status)
                if status == report_mod.FAIL:
                    self.assertEqual(payload["counterexample"]["kind"],
                                     bvcex_mod.KIND)

    def test_verify_fail_without_vcd_still_exits_one(self):
        with tempfile.TemporaryDirectory() as tmp:
            source = self._sva(Path(tmp))
            detail = {"status": report_mod.FAIL, "failures": [],
                      "counterexample_extraction": {"status": "diagnostics"}}
            out, err = io.StringIO(), io.StringIO()
            with mock.patch.object(bvcex_mod, "verify_lean",
                                   return_value=detail):
                with redirect_stdout(out), redirect_stderr(err):
                    code = cli_mod.cmd_spec(self._spec_args(source))
            self.assertEqual(code, 1)
            payload = json.loads(out.getvalue())
            self.assertNotIn("counterexample", payload)
            self.assertEqual(payload["verification"]["status"],
                             report_mod.FAIL)

    def test_without_verify_the_command_never_runs_lean(self):
        with tempfile.TemporaryDirectory() as tmp:
            source = self._sva(Path(tmp))
            out, err = io.StringIO(), io.StringIO()
            with mock.patch.object(bvcex_mod, "verify_lean") as verify:
                with redirect_stdout(out), redirect_stderr(err):
                    code = cli_mod.cmd_spec(self._spec_args(
                        source, json=False, verify=False))
            self.assertEqual(code, 0)
            verify.assert_not_called()
            self.assertNotIn("verification", out.getvalue())


if __name__ == "__main__":
    unittest.main()
