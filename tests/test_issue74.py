"""issue #74: advisory JUnit XML / SARIF projections for CI dashboards.

stdlib unittest only; no Lean is executed.  A small report fixture exercises
all four audit domains (control FSM, handshake, CDC boundary, X-optimism), the
0/1/2/3 exit contract, the single-JSON channel and the signoff advisory guard.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue74 -v
"""

from __future__ import annotations

import copy
import hashlib
import io
import json
import shutil
import sys
import tempfile
import unittest
import xml.etree.ElementTree as ET
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import ci_formats as ci_mod         # noqa: E402
from rtllink import cli as cli_mod               # noqa: E402
from rtllink import report as report_mod         # noqa: E402
from rtllink import signoff as signoff_mod       # noqa: E402
from rtllink.config import ConfigError           # noqa: E402

DESIGN = ROOT / "examples" / "prim_fifo_sync" / "design.toml"


def cfg_stub(name: str = "demo", top: str = "demo_top", example_dir: Path = Path(".")):
    return SimpleNamespace(name=name, top=top, example_dir=example_dir, warnings=())


def fixture_report() -> dict:
    """Five check steps covering all four dashboard domains."""
    x_witness = {"kind": "conservative stateful-X false positive", "select": "x"}
    cdc_witness = {"kind": "cdc gray pointer crossing", "boundary": "async fifo"}
    steps = [
        report_mod.StepResult("inventory", report_mod.PASS,
                              detail={"cells": 49, "sha256": "a" * 64}, elapsed_s=0.01),
        report_mod.StepResult("gen", report_mod.PASS,
                              detail={"checks": 128, "sha256": "b" * 64}, elapsed_s=0.02),
        report_mod.StepResult("crosscheck", report_mod.PASS,
                              detail={"checks": 3884, "ran": True},
                              message="3884 checks", elapsed_s=0.03),
        report_mod.StepResult("audit", report_mod.PASS, detail={
            "vacuity_status": "OK", "vacuity_ok": True,
            "mutants_killed": 5, "mutants_total": 5, "mutants_evaluated": 5,
            "mutants_unknown": 0,
            "axioms": {"ok": True, "custom_axioms": [], "native_decide": False},
        }, message="vacuity=OK, mutants=5/5 killed", elapsed_s=0.04),
        report_mod.StepResult("xcheck", report_mod.PASS,
                              detail={"checks": 7344, "counterexample": x_witness},
                              elapsed_s=0.05),
        # A second xcheck with a CDC witness: the same tool, a different domain.
        report_mod.StepResult("xcheck", report_mod.PASS,
                              detail={"checks": 100, "counterexample": cdc_witness},
                              elapsed_s=0.06),
    ]
    return report_mod.build_report(cfg_stub(), steps)


def status_report(status: str) -> dict:
    steps = [
        report_mod.StepResult("inventory", report_mod.PASS, detail={"cells": 1}),
        report_mod.StepResult("gen", report_mod.PASS, detail={"checks": 1}),
        report_mod.StepResult("crosscheck", report_mod.PASS,
                              detail={"ran": True, "checks": 1}),
        report_mod.StepResult("audit", status, detail={
            "vacuity_status": status if status in report_mod.UNRESOLVED else "OK",
            "vacuity_ok": None if status in report_mod.UNRESOLVED else True,
        }),
        report_mod.StepResult("xcheck", report_mod.SKIP, detail={}),
    ]
    return report_mod.build_report(cfg_stub(), steps)


def triage_signoff(cid: str, status: str = "accepted", witness: dict | None = None) -> dict:
    body = {
        "triage": {
            "entries": [{
                "id": cid, "status": status, "reviewer": "reviewer@example.invalid",
                "rationale": "reviewed conservative X witness", "sha256": "a" * 64,
                "target": "cone",
            }],
            "counterexamples": [{"id": cid, "step": "xcheck",
                                 "witness": witness or {"kind": "stateful-x"},
                                 "detail_hash": "b" * 64}],
        },
    }
    return {
        "schema_version": 1, "kind": "rtllink.signoff",
        "digest": signoff_mod.canonical_hash(body),
        "assessment": {"result": "PASS", "policy": "signoff-v1", "reasons": []},
        "body": body,
    }


def run_cli(*argv: object) -> tuple[int, str, str]:
    out, err = io.StringIO(), io.StringIO()
    with mock.patch("sys.stdout", out), mock.patch("sys.stderr", err):
        code = cli_mod.main([str(item) for item in argv])
    return code, out.getvalue(), err.getvalue()


class MappingTests(unittest.TestCase):
    def test_domain_mapping_names_the_four_audit_areas(self):
        report = fixture_report()
        names = {step["name"]: ci_mod.map_domain(step) for step in report["steps"]}
        self.assertEqual(names["inventory"], ci_mod.DOMAIN_CONTROL)
        self.assertEqual(names["gen"], ci_mod.DOMAIN_CONTROL)
        self.assertEqual(names["crosscheck"], ci_mod.DOMAIN_HANDSHAKE)
        self.assertEqual(names["audit"], ci_mod.DOMAIN_CONTROL)
        witnesses = [step for step in report["steps"] if step["name"] == "xcheck"]
        self.assertEqual({ci_mod.map_domain(step) for step in witnesses},
                         {ci_mod.DOMAIN_X, ci_mod.DOMAIN_CDC})
        self.assertEqual(ci_mod.map_domain({"name": "other", "message": "cdc gray"}),
                         ci_mod.DOMAIN_CDC)
        self.assertEqual(ci_mod.map_domain({"name": "other", "message": "stateful X"}),
                         ci_mod.DOMAIN_X)
        self.assertEqual(ci_mod.map_domain({"name": "other"}), ci_mod.DOMAIN_PIPELINE)

    def test_status_to_sarif_level_and_junit_node(self):
        self.assertEqual(ci_mod.LEVEL_BY_STATUS[report_mod.PASS], "note")
        self.assertEqual(ci_mod.LEVEL_BY_STATUS[report_mod.SKIP], "note")
        self.assertEqual(ci_mod.LEVEL_BY_STATUS[report_mod.FAIL], "error")
        self.assertEqual(ci_mod.LEVEL_BY_STATUS[report_mod.ERROR], "error")
        self.assertEqual(ci_mod.LEVEL_BY_STATUS[report_mod.TIMEOUT], "warning")
        self.assertEqual(ci_mod.LEVEL_BY_STATUS[report_mod.UNKNOWN], "warning")

    def test_invalid_inputs_are_config_errors(self):
        with self.assertRaises(ConfigError):
            ci_mod.report_exit({"steps": []})
        with self.assertRaises(ConfigError):
            ci_mod.report_exit({"steps": [{"name": "a", "status": "PASS"}],
                                "exit_code": 9})
        with self.assertRaises(ConfigError):
            ci_mod.validate_signoff({"kind": "rtllink.signoff"})


class JUnitTests(unittest.TestCase):
    def test_fixture_generates_parseable_standard_junit(self):
        report = fixture_report()
        xml = ci_mod.build_junit(report)
        root = ET.fromstring(xml)
        self.assertEqual(root.tag, "testsuites")
        self.assertEqual(root.get("name"), "rtllink")
        suite = root.find("testsuite")
        self.assertIsNotNone(suite)
        self.assertEqual(suite.get("package"), "demo")
        cases = suite.findall("testcase")
        self.assertEqual(int(suite.get("tests")), len(cases))
        self.assertEqual(int(root.get("tests")), len(cases))
        classnames = {case.get("classname") for case in cases}
        for rule, domain in (("RTL0001", "control-fsm"), ("RTL0002", "handshake"),
                             ("RTL0003", "cdc-boundary"), ("RTL0004", "x-optimism")):
            self.assertIn(f"rtllink.{rule}.{domain}", classnames)
        subjects = {case.get("name") for case in cases}
        self.assertTrue({"inventory", "gen", "crosscheck", "audit",
                         "audit/vacuity", "audit/mutants", "audit/axioms", "xcheck"}
                        .issubset(subjects))
        for case in cases:
            self.assertTrue(case.find("properties") is not None)
            for prop in case.find("properties").findall("property"):
                self.assertIsInstance(prop.get("name"), str)
                self.assertIsInstance(prop.get("value"), str)
        self.assertEqual(xml, ci_mod.build_junit(report))  # deterministic

    def test_fail_error_unresolved_and_skip_map_to_distinct_nodes(self):
        report = status_report(report_mod.TIMEOUT)
        cases = {case.get("name"): case for case in ET.fromstring(
            ci_mod.build_junit(report)).iter("testcase")}
        self.assertIsNotNone(cases["audit"].find("failure"))
        self.assertEqual(cases["audit"].find("failure").get("type"),
                         "rtllink.failure.TIMEOUT")
        self.assertIsNotNone(cases["xcheck"].find("skipped"))
        self.assertIsNone(cases["inventory"].find("failure"))

        report = status_report(report_mod.FAIL)
        cases = {case.get("name"): case for case in ET.fromstring(
            ci_mod.build_junit(report)).iter("testcase")}
        self.assertIsNotNone(cases["audit"].find("failure"))
        self.assertEqual(ci_mod.report_exit(report), 1)

        report["steps"][-1] = report_mod.StepResult(
            "xcheck", report_mod.ERROR, detail={}, message="boom").as_dict()
        cases = {case.get("name"): case for case in ET.fromstring(
            ci_mod.build_junit(report)).iter("testcase")}
        self.assertIsNotNone(cases["xcheck"].find("error"))

    def test_messages_are_xml_escaped_and_control_chars_removed(self):
        report = fixture_report()
        report["steps"][0]["status"] = report_mod.FAIL
        report["exit_code"] = 1
        report["steps"][0]["message"] = "bad <tag> & \"quote\" \x01 ok"
        report["steps"][0]["detail"]["failures"] = ["x < y & z \x02"]
        root = ET.fromstring(ci_mod.build_junit(report))
        text = " ".join(
            [node.text or "" for node in root.iter()]
            + [value for node in root.iter() for value in node.attrib.values()])
        self.assertIn("bad <tag> & \"quote\"", text)
        self.assertNotIn("\x01", text)
        self.assertNotIn("\x02", text)

    def test_crosscheck_failures_become_named_testcases(self):
        report = fixture_report()
        report["steps"][2]["status"] = report_mod.FAIL
        report["steps"][2]["detail"]["failures"] = ["mux4 .x case1", "mux4 .x case2"]
        cases = {case.get("name"): case for case in ET.fromstring(
            ci_mod.build_junit(report)).iter("testcase")}
        self.assertIn("crosscheck/failure:1", cases)
        self.assertIn("crosscheck/failure:2", cases)
        self.assertIsNotNone(cases["crosscheck/failure:1"].find("failure"))


class SarifTests(unittest.TestCase):
    def test_fixture_generates_parseable_sarif_2_1_0(self):
        report = fixture_report()
        doc = ci_mod.build_sarif(report)
        self.assertEqual(doc["version"], "2.1.0")
        self.assertEqual(doc["$schema"], ci_mod.SARIF_SCHEMA)
        self.assertEqual(len(doc["runs"]), 1)
        run = doc["runs"][0]
        self.assertEqual(run["tool"]["driver"]["name"], "rtllink")
        rules = run["tool"]["driver"]["rules"]
        self.assertEqual({rule["id"] for rule in rules},
                         {"RTL0000", "RTL0001", "RTL0002", "RTL0003", "RTL0004"})
        results = run["results"]
        self.assertTrue(results)
        for result in results:
            self.assertIn(result["ruleId"], {rule["id"] for rule in rules})
            self.assertIn(result["level"], ("none", "note", "warning", "error"))
            self.assertTrue(result["message"]["text"])
            self.assertTrue(result["locations"][0]["physicalLocation"]
                            ["artifactLocation"]["uri"])
            self.assertTrue(result["partialFingerprints"]["rtllinkFindingId"])
            self.assertTrue(result["properties"]["advisory"])
            self.assertIn("domain", result["properties"])
        self.assertTrue(any(r["ruleId"] == "RTL0003" for r in results))
        self.assertTrue(any(r["ruleId"] == "RTL0004" for r in results))
        self.assertEqual(json.dumps(doc), json.dumps(ci_mod.build_sarif(report)))

    def test_levels_reflect_status_and_triage(self):
        report = status_report(report_mod.TIMEOUT)
        doc = ci_mod.build_sarif(report)
        audit = next(r for r in doc["runs"][0]["results"]
                     if r["properties"]["subject"] == "audit")
        self.assertEqual(audit["level"], "warning")
        skipped = next(r for r in doc["runs"][0]["results"]
                       if r["properties"]["subject"] == "xcheck")
        self.assertEqual(skipped["level"], "note")
        fail = ci_mod.build_sarif(status_report(report_mod.FAIL))
        self.assertEqual(next(r for r in fail["runs"][0]["results"]
                              if r["properties"]["subject"] == "audit")["level"],
                         "error")

        # A signoff triage record turns a conservative witness into a reviewed
        # note; an unreviewed one stays a warning; a defect is an error.
        report = fixture_report()
        witness = report["steps"][4]["detail"]["counterexample"]
        cid = ci_mod._witness_id(witness)
        for status, level in (("accepted", "note"), ("real-defect", "error"),
                              ("missing", "warning")):
            with self.subTest(status=status):
                signoff = triage_signoff(cid, status, witness) if status != "missing" \
                    else {"kind": "rtllink.signoff", "body": {"triage": {
                        "entries": [], "counterexamples": [{"id": cid,
                        "witness": witness}]}}}
                doc = ci_mod.build_sarif(report, signoff)
                result = next(r for r in doc["runs"][0]["results"]
                              if r["properties"].get("counterexample") == cid)
                self.assertEqual(result["level"], level)
                self.assertEqual(sum(r["properties"].get("counterexample") == cid
                                     for r in doc["runs"][0]["results"]), 1)

    def test_signoff_digest_mismatch_is_visible_but_not_a_gate(self):
        report = fixture_report()
        signoff = triage_signoff("cx-test", witness={"kind": "stateful-x"})
        signoff["digest"] = "0" * 64
        report_before = copy.deepcopy(report)
        signoff_before = copy.deepcopy(signoff)
        doc = ci_mod.build_sarif(report, signoff)
        result = next(r for r in doc["runs"][0]["results"]
                      if r["properties"]["subject"] == "signoff/digest")
        self.assertEqual(result["level"], "error")
        self.assertTrue(result["properties"]["advisory"])
        # The source documents stay untouched (compare snapshots, not a
        # regenerated fixture whose timestamp can cross a second boundary).
        self.assertEqual(report, report_before)
        self.assertEqual(signoff, signoff_before)

    def test_sarif_is_independent_of_report_timestamp_and_inputs_unmodified(self):
        report = fixture_report()
        report["timestamp"] = "2000-01-01T00:00:00+00:00"
        shifted = copy.deepcopy(report)
        shifted["timestamp"] = "2099-12-31T23:59:59+00:00"
        before = copy.deepcopy(report)
        first = ci_mod.build_sarif(report)
        second = ci_mod.build_sarif(shifted)
        self.assertEqual(json.dumps(first), json.dumps(second))
        self.assertEqual(report, before)

    def test_valid_signoff_digest_is_a_pass_not_an_error(self):
        report = fixture_report()
        signoff = triage_signoff("cx-test", witness={"kind": "stateful-x"})
        digest = hashlib.sha256(
            signoff_mod.canonical(signoff["body"]).encode("utf-8")).hexdigest()
        self.assertEqual(digest, signoff["digest"])
        found = ci_mod.findings(report, signoff)
        item = next(f for f in found if f.subject == "signoff/digest")
        self.assertEqual(item.status, report_mod.PASS)
        doc = ci_mod.build_sarif(report, signoff)
        result = next(r for r in doc["runs"][0]["results"]
                      if r["properties"]["subject"] == "signoff/digest")
        self.assertEqual(result["level"], "note")
        root = ET.fromstring(ci_mod.build_junit(report, signoff))
        cases = {case.get("name"): case for case in root.iter("testcase")}
        self.assertIsNone(cases["signoff/digest"].find("failure"))
        self.assertIsNone(cases["signoff/digest"].find("error"))

    def test_partial_triage_keeps_fresh_report_counterexample(self):
        """A triage only hides the exact ids it knows about."""
        report = fixture_report()
        x_witness = report["steps"][4]["detail"]["counterexample"]
        cdc_witness = report["steps"][5]["detail"]["counterexample"]
        xid = ci_mod._witness_id(x_witness)
        cid = ci_mod._witness_id(cdc_witness)
        signoff = triage_signoff(xid, "accepted", x_witness)  # partial triage

        doc = ci_mod.build_sarif(report, signoff)
        results = doc["runs"][0]["results"]
        x_results = [r for r in results
                     if r["properties"].get("counterexample") == xid]
        cdc_results = [r for r in results
                       if r["properties"].get("counterexample") == cid]
        self.assertEqual(len(x_results), 1)
        self.assertEqual(x_results[0]["level"], "note")
        self.assertEqual(x_results[0]["properties"]["source"], "signoff.json")
        self.assertEqual(len(cdc_results), 1)
        self.assertEqual(cdc_results[0]["level"], "warning")
        self.assertEqual(cdc_results[0]["properties"]["source"], "report.json")
        self.assertEqual(cdc_results[0]["properties"]["review"], "unreviewed")
        root = ET.fromstring(ci_mod.build_junit(report, signoff))
        cases = {case.get("name"): case for case in root.iter("testcase")}
        self.assertIsNotNone(cases[f"xcheck/counterexample:{cid}"].find("failure"))
        # The reviewed id is represented only by the signoff-side note.
        self.assertNotIn(f"xcheck/counterexample:{xid}", cases)
        self.assertIsNone(cases[f"signoff/triage:{xid}"].find("failure"))

    def test_audit_mutants_inherit_unresolved_step_status(self):
        report = status_report(report_mod.TIMEOUT)
        report["steps"][3]["detail"].update({
            "mutants_killed": 5, "mutants_total": 5,
            "mutants_evaluated": 5, "mutants_unknown": 0,
        })
        item = next(f for f in ci_mod.findings(report)
                    if f.subject == "audit/mutants")
        self.assertEqual(item.status, report_mod.TIMEOUT)
        doc = ci_mod.build_sarif(report)
        result = next(r for r in doc["runs"][0]["results"]
                      if r["properties"]["subject"] == "audit/mutants")
        self.assertEqual(result["level"], "warning")
        root = ET.fromstring(ci_mod.build_junit(report))
        cases = {case.get("name"): case for case in root.iter("testcase")}
        self.assertIsNotNone(cases["audit/mutants"].find("failure"))

    def test_stale_triage_entry_is_a_warning(self):
        report = fixture_report()
        signoff = triage_signoff("cx-old", "accepted", {"kind": "stateful-x"})
        signoff["body"]["triage"]["counterexamples"] = []
        signoff["digest"] = signoff_mod.canonical_hash(signoff["body"])
        item = next(f for f in ci_mod.findings(report, signoff)
                    if f.subject == "signoff/triage:cx-old")
        self.assertEqual(item.status, report_mod.UNKNOWN)
        doc = ci_mod.build_sarif(report, signoff)
        result = next(r for r in doc["runs"][0]["results"]
                      if r["properties"].get("counterexample") == "cx-old")
        self.assertEqual(result["level"], "warning")


class CliTests(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="rtllink-issue74-"))
        self.addCleanup(shutil.rmtree, self.tmp, ignore_errors=True)
        self.design = self.tmp / "design"
        self.design.mkdir()
        shutil.copy2(DESIGN, self.design / "design.toml")
        self.report = fixture_report()
        self.report_path = self.design / "report.json"
        self.report_path.write_text(json.dumps(self.report, indent=2) + "\n",
                                    encoding="utf-8")

    def test_json_channel_writes_both_formats_and_echoes_exit(self):
        junit, sarif = self.design / "out.junit.xml", self.design / "out.sarif"
        code, out, err = run_cli("report", self.design / "design.toml",
                                 "--junit", junit, "--sarif", sarif, "--json")
        self.assertEqual((code, err), (0, ""), err)
        payload = json.loads(out)  # exactly one JSON object
        self.assertEqual(payload["exit_code"], 0)
        self.assertTrue(payload["advisory"])
        self.assertEqual(payload["junit"]["format"], "junit")
        self.assertEqual(payload["sarif"]["version"], "2.1.0")
        self.assertGreater(payload["counts"]["tests"], 0)
        self.assertIn("warnings", payload)
        root = ET.fromstring(junit.read_text(encoding="utf-8"))
        self.assertEqual(root.get("tests"), str(payload["counts"]["tests"]))
        doc = json.loads(sarif.read_text(encoding="utf-8"))
        self.assertEqual(len(doc["runs"][0]["results"]), payload["counts"]["tests"])

    def test_exit_codes_are_echoed_and_single_json_keeps_one_object(self):
        for status, expected in ((report_mod.FAIL, 1), (report_mod.TIMEOUT, 3)):
            with self.subTest(status=status):
                report = status_report(status)
                self.report_path.write_text(json.dumps(report) + "\n",
                                            encoding="utf-8")
                code, out, err = run_cli(
                    "report", self.design / "design.toml",
                    "--junit", self.tmp / "j.xml", "--sarif", self.tmp / "s.sarif",
                    "--json")
                self.assertEqual((code, err), (expected, ""), err)
                self.assertEqual(json.loads(out)["exit_code"], expected)

    def test_human_mode_has_no_json_on_stdout(self):
        code, out, err = run_cli("report", self.design / "design.toml",
                                 "--junit", self.tmp / "j.xml")
        self.assertEqual(code, 0)
        self.assertTrue(out.startswith("report demo: exit=0 "))
        self.assertNotIn("{", out)

    def test_bad_input_is_exit_2_with_empty_json_channel(self):
        self.report_path.write_text("{not json}\n", encoding="utf-8")
        code, out, err = run_cli("report", self.design / "design.toml", "--json")
        self.assertEqual(code, 2)
        self.assertEqual(out, "")
        self.assertIn("error:", err)
        code, out, err = run_cli("report", self.design / "design.toml",
                                 "--from", str(self.tmp / "absent.json"), "--json")
        self.assertEqual((code, out), (2, ""), err)

    def test_invalid_signoff_document_is_exit_2(self):
        signoff = triage_signoff("cx-test", witness={"kind": "stateful-x"})
        signoff["body"]["triage"]["entries"][0]["id"] = 7  # mixed-type id
        path = self.tmp / "bad-signoff.json"
        path.write_text(json.dumps(signoff), encoding="utf-8")
        code, out, err = run_cli("report", self.design / "design.toml",
                                 "--signoff", path, "--json")
        self.assertEqual((code, out), (2, ""), err)
        self.assertIn("error: invalid signoff", err)

        signoff["kind"] = "not-a-signoff"
        path.write_text(json.dumps(signoff), encoding="utf-8")
        code, out, err = run_cli("report", self.design / "design.toml",
                                 "--signoff", path, "--json")
        self.assertEqual((code, out), (2, ""), err)

    def test_stdin_report_needs_no_sibling_report_json(self):
        self.report_path.unlink()
        raw = (json.dumps(self.report) + "\n").encode("utf-8")
        with mock.patch.object(sys, "stdin", SimpleNamespace(buffer=io.BytesIO(raw))):
            code, out, err = run_cli(
                "report", self.design / "design.toml", "--from", "-",
                "--junit", self.tmp / "j.xml", "--json")
        self.assertEqual((code, err), (0, ""), err)
        self.assertEqual(json.loads(out)["report"], "<stdin>")

    def test_generation_does_not_modify_source_documents(self):
        signoff = triage_signoff("cx-test", witness={"kind": "stateful-x"})
        (self.design / "signoff.json").write_text(
            json.dumps(signoff, indent=2) + "\n", encoding="utf-8")
        before = ((self.report_path.read_bytes(),
                   (self.design / "signoff.json").read_bytes()))
        code, _, err = run_cli("report", self.design / "design.toml",
                               "--junit", self.tmp / "j.xml",
                               "--sarif", self.tmp / "s.sarif", "--json")
        self.assertEqual((code, err), (0, ""), err)
        after = ((self.report_path.read_bytes(),
                  (self.design / "signoff.json").read_bytes()))
        self.assertEqual(before, after)


class AdvisoryInputsTests(unittest.TestCase):
    def test_dashboard_exports_are_not_signoff_inputs(self):
        for rel in ("examples/demo/report.sarif", "examples/demo/out.sarif",
                    "examples/demo/report.junit.xml", "examples/demo/report.json"):
            with self.subTest(rel=rel):
                self.assertTrue(signoff_mod._is_generated_rel(rel))
        self.assertFalse(signoff_mod._is_generated_rel("examples/demo/rtl/a.sv"))

        with tempfile.TemporaryDirectory(prefix="rtllink-issue74-inputs-") as tmp:
            root = Path(tmp)
            rtl = root / "rtl"
            rtl.mkdir()
            (rtl / "a.sv").write_text("module a; endmodule\n", encoding="utf-8")
            (root / "report.sarif").write_text("{}", encoding="utf-8")
            (root / "report.junit.xml").write_text("<testsuites/>", encoding="utf-8")
            cfg = SimpleNamespace(sources=["rtl/a.sv"], shims=(),
                                  include_dirs=["rtl"], path=root / "design.toml",
                                  contract=root / "contract.json", example_dir=root)
            inputs = signoff_mod.project_inputs(cfg, {}, root)
            paths = [item["path"] for item in inputs["files"]]
            self.assertEqual(paths, ["rtl/a.sv"])


if __name__ == "__main__":
    unittest.main()
