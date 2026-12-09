"""Issue #71: FAIL 時の反例 VCD / RTL 行番号 / report+signoff の束込み.

Lean を使わず、壊した fixture (生成 Lean の代わりに probe 不一致を返す mock)
と xcheck の sabotage で FAIL 経路を検証する。標準 VCD は GTKWave / Surfer で
開ける平文で、時刻・乱数に依存しないため SHA-256 が再現可能である。

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue71 -v
"""

from __future__ import annotations

import hashlib
import io
import json
import shutil
import sys
import tempfile
import unittest
from contextlib import redirect_stderr, redirect_stdout
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))
sys.path.insert(0, str(ROOT))

from rtllink import cli as cli_mod  # noqa: E402
from rtllink import crosscheck as crosscheck_mod  # noqa: E402
from rtllink import generic_xcheck as generic_mod  # noqa: E402
from rtllink import report as report_mod  # noqa: E402
from rtllink import signoff as signoff_mod  # noqa: E402
from rtllink import xcheck as xcheck_mod  # noqa: E402
from rtllink.config import load_config  # noqa: E402

SKID_IMAGE = ROOT / "examples" / "skid_buffer_x" / "data" / "skid_dw1.json"
GENERIC_IMAGE = ROOT / "tests" / "fixtures" / "generic" / "my_ctrl.json"


def _cfg(example_dir: Path, image: Path, **extra: object) -> dict:
    return {"example_dir": example_dir, "netlist": image,
            "emit_vcd": True, **extra}


class VcdFormatTests(unittest.TestCase):
    def test_standard_vcd_is_deterministic_and_holds_src_comments(self):
        signals = [
            {"name": "fail", "width": 1, "values": [(0, 1)]},
            {"name": "word", "width": 4, "values": [(0, 3), (10, "10xz")]},
        ]
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / "counterexample.vcd"
            first = xcheck_mod.write_counterexample_vcd(
                target, signals=signals, comments=["mismatch", "src: c=my_ctrl.sv:12"])
            text = target.read_text(encoding="utf-8")
            self.assertEqual(text, first)
            for token in ("$timescale 1ns $end", "$scope module rtllink $end",
                          "$var wire 1 ! fail $end", '$var wire 4 " word $end',
                          "$comment", " src: c=my_ctrl.sv:12", "$dumpvars",
                          'b0011 "', "#10", 'b10xz "'):
                self.assertIn(token, text)
            self.assertEqual(xcheck_mod.write_counterexample_vcd(
                target, signals=signals,
                comments=["mismatch", "src: c=my_ctrl.sv:12"]), first)

    def test_identifiers_stay_unique_past_the_single_char_alphabet(self):
        signals = [{"name": f"signal{i}", "width": 1, "values": [(0, 0)]}
                   for i in range(130)]
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / "counterexample.vcd"
            xcheck_mod.write_counterexample_vcd(target, signals=signals)
            ids = [line.split()[3] for line in target.read_text().splitlines()
                   if line.startswith("$var ")]
            self.assertEqual(len(ids), 130)
            self.assertEqual(len(set(ids)), 130)
            self.assertEqual(ids[0], "!")
            self.assertEqual(ids[91], "~")
            self.assertEqual(ids[92], "!!")

    def test_64_bit_probe_mismatch_has_unique_ids(self):
        ones = [index % 2 for index in range(64)]
        failure = f"vector 0: probe {ones} != netlist {[0] * 64}"
        signals = crosscheck_mod._mismatch_signals([failure])
        self.assertEqual(len(signals), 2 + 2 * 64)
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / "counterexample.vcd"
            xcheck_mod.write_counterexample_vcd(target, signals=signals,
                                                comments=[failure])
            ids = [line.split()[3] for line in target.read_text().splitlines()
                   if line.startswith("$var ")]
            self.assertEqual(len(ids), 130)
            self.assertEqual(len(set(ids)), 130)
            self.assertIn("probe[63]", target.read_text())
            self.assertIn("netlist[63]", target.read_text())

    def test_src_location_normalises_yosys_ranges(self):
        self.assertEqual(xcheck_mod.src_location("my_ctrl.sv:12.20-12.33"),
                         "my_ctrl.sv:12")
        self.assertEqual(xcheck_mod.src_location("foo.sv:123"), "foo.sv:123")
        self.assertIsNone(xcheck_mod.src_location(None))


class XcheckFailureTests(unittest.TestCase):
    def test_sabotage_writes_counterexample_vcd_with_rtl_line(self):
        with tempfile.TemporaryDirectory() as tmp:
            result = xcheck_mod.run(_cfg(Path(tmp), SKID_IMAGE), sabotage=True)
            self.assertFalse(result["pass"])
            path = Path(result["vcd"])
            self.assertEqual(path.name, "counterexample.vcd")
            self.assertTrue(path.is_file())
            text = path.read_text(encoding="utf-8")
            self.assertIn("$timescale", text)
            self.assertIn("$dumpvars", text)
            self.assertIn("$var wire 1 ! fail $end", text)
            self.assertIn("src: ", text)
            self.assertIn("rtl/skid_buffer.sv:25", text)
            self.assertEqual(result["vcd_sha256"], hashlib.sha256(
                path.read_bytes()).hexdigest())
            self.assertIn("[src: ", result["failures"][0])
            self.assertLess(result["checks"], 8000)


class CrosscheckFailureTests(unittest.TestCase):
    def _mismatch(self, **detail: object) -> dict:
        return {"pass": False, "ok": False, "checks": 1,
                "script": "crosscheck/generic",
                "failures": ["vector 0: probe [1, 0] != netlist [0, 0]"],
                **detail}

    def test_generic_probe_mismatch_becomes_a_waveform(self):
        with tempfile.TemporaryDirectory() as tmp:
            cfg = _cfg(Path(tmp), GENERIC_IMAGE, emitter="generic")
            with mock.patch.object(generic_mod, "run",
                                   return_value=self._mismatch()):
                result = crosscheck_mod.run(cfg)
            self.assertFalse(result["pass"])
            text = Path(result["vcd"]).read_text(encoding="utf-8")
            for token in ("$var wire 1 % probe[0] $end",
                          "$var wire 1 ' netlist[0] $end", "src: ",
                          "my_ctrl.sv:12", "vector 0: probe"):
                self.assertIn(token, text)
            self.assertIn("[src: ", result["failures"][0])
            self.assertEqual(result["vcd_sha256"], hashlib.sha256(
                Path(result["vcd"]).read_bytes()).hexdigest())

    def test_sat_model_assignments_become_named_signals(self):
        model = {"a": 1, "b": 0, "wide": 5}
        with tempfile.TemporaryDirectory() as tmp:
            cfg = _cfg(Path(tmp), GENERIC_IMAGE, emitter="generic")
            detail = self._mismatch(sat_model=model)
            detail["failures"] = ["bv_decide SAT model violates the property"]
            with mock.patch.object(generic_mod, "run", return_value=detail):
                result = crosscheck_mod.run(cfg)
            text = Path(result["vcd"]).read_text(encoding="utf-8")
            for token in ("$var wire 1 ! fail $end", '$var wire 1 " a $end',
                          "$var wire 1 % b $end", "$var wire 3 & wide $end"):
                self.assertIn(token, text)

    def test_pass_does_not_write_a_counterexample(self):
        with tempfile.TemporaryDirectory() as tmp:
            cfg = _cfg(Path(tmp), GENERIC_IMAGE, emitter="generic")
            with mock.patch.object(generic_mod, "run",
                                   return_value={"pass": True, "checks": 1,
                                                 "failures": []}):
                result = crosscheck_mod.run(cfg)
            self.assertNotIn("counterexample_vcd", result)
            self.assertFalse((Path(tmp) / "counterexample.vcd").exists())


class CliSourceLineTests(unittest.TestCase):
    def _design(self, tmp: str) -> Path:
        design = Path(tmp) / "skid"
        (design / "data").mkdir(parents=True)
        shutil.copy2(ROOT / "examples" / "skid_buffer_x" / "design.toml",
                     design / "design.toml")
        shutil.copy2(SKID_IMAGE, design / "data" / "skid_dw1.json")
        return design

    def test_src_line_reaches_stderr_in_both_output_modes(self):
        with tempfile.TemporaryDirectory() as tmp:
            design = self._design(tmp)
            for json_mode in (True, False):
                with self.subTest(json=json_mode):
                    out, err = io.StringIO(), io.StringIO()
                    args = SimpleNamespace(config=str(design / "design.toml"),
                                           json=json_mode, sabotage=True)
                    with redirect_stdout(out), redirect_stderr(err):
                        code = cli_mod.cmd_xcheck(args)
                    self.assertEqual(code, 1)
                    self.assertTrue(err.getvalue().startswith("error: "))
                    self.assertIn("rtl/skid_buffer.sv:25", err.getvalue())
                    if json_mode:
                        payload = json.loads(out.getvalue())  # one JSON object
                        self.assertFalse(payload["pass"])
                        self.assertIn("rtl/skid_buffer.sv:25",
                                      payload["failures"][0])
                    else:
                        self.assertIn("FAIL", out.getvalue())


class ReportTests(unittest.TestCase):
    def test_report_records_vcd_without_changing_exit_codes(self):
        record = {"path": "counterexample.vcd", "sha256": "a" * 64,
                  "kind": "crosscheck-mismatch",
                  "sources": [{"name": "c", "src": "my_ctrl.sv:12"}]}
        steps = [
            report_mod.StepResult("crosscheck", report_mod.FAIL,
                                  detail={"failures": ["bad"],
                                          "counterexample_vcd": record}),
            report_mod.StepResult("gen", report_mod.PASS, detail={}),
        ]
        cfg = SimpleNamespace(name="d", top="t", warnings=())
        report = report_mod.build_report(cfg, steps)
        self.assertEqual(report["exit_code"], 1)
        self.assertEqual(report["counterexample"]["path"], "counterexample.vcd")
        self.assertEqual(report["counterexample"]["sha256"], "a" * 64)
        self.assertEqual(report["summary"]["FAIL"], 1)
        self.assertIn("sha256=" + "a" * 64, report_mod.markdown(report))
        self.assertIsNone(report_mod.counterexample_record(
            [report_mod.StepResult("xcheck", report_mod.PASS, detail={})]))
        json.loads(json.dumps(report))  # one JSON object, no special types


class SignoffTests(unittest.TestCase):
    def test_vcd_bundle_is_additive_and_hash_bound(self):
        from tests.test_signoff import fixture_report, manifest_for

        cfg = load_config(ROOT / "examples" / "prim_fifo_sync" / "design.toml")
        base_report = fixture_report(cfg)
        base = manifest_for(cfg, base_report)
        vcd_path = cfg.example_dir / "counterexample.vcd"
        body_text = "$timescale 1ns $end\n$dumpvars\n$end\n"
        vcd_path.write_text(body_text, encoding="utf-8")
        self.addCleanup(vcd_path.unlink, missing_ok=True)
        report = json.loads(json.dumps(base_report))
        report["counterexample"] = {
            "path": "counterexample.vcd",
            "sha256": hashlib.sha256(body_text.encode("utf-8")).hexdigest(),
            "step": "crosscheck", "kind": "crosscheck-mismatch",
            "sources": [{"name": "c", "src": "my_ctrl.sv:12"}],
        }
        manifest = manifest_for(cfg, report)
        recorded = manifest["body"]["counterexample_vcd"]
        self.assertEqual(recorded["path"],
                         "examples/prim_fifo_sync/counterexample.vcd")
        self.assertEqual(recorded["sha256"], report["counterexample"]["sha256"])
        self.assertNotEqual(manifest["digest"], base["digest"])
        self.assertEqual(manifest["assessment"], base["assessment"])
        for key, value in base["body"].items():
            if key == "report_ref":  # the report bytes now contain the VCD ref
                continue
            self.assertEqual(manifest["body"][key], value, key)
        self.assertEqual(manifest["digest"],
                         signoff_mod.canonical_hash(manifest["body"]))
        # The stdin projection carries the record without any timestamp.
        inline = json.loads(signoff_mod.canonical_report(report))
        self.assertEqual(inline["counterexample"], report["counterexample"])
        # verify() re-hashes the generated VCD, but never treats it as a source
        # input (#47).  A tampered waveform is a config error (exit 2).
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


if __name__ == "__main__":
    unittest.main()
