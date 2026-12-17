"""Issue #165 item 1: opt-in aligned Lean/SMT2 interface split PoC tests.

Lightweight tests need only Python and the pinned repository files; Yosys/z3
are opt-in and skipped when unavailable.  Existing default workflows and
report.json are never touched.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue165_ir_split -v
"""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(ROOT / "cli"))

import issue165_ir_split as split  # noqa: E402
from rtllink.signoff import canonical_hash  # noqa: E402

SCRIPT = ROOT / "scripts" / "issue165_ir_split.py"
EXAMPLE = ROOT / "examples" / "issue101_counter"
CONFIG = EXAMPLE / "design.toml"
OBLIGATIONS = ROOT / "tests" / "fixtures" / "issue165_ir_split" / "counter_obligations.json"
DOGFOOD_JSON = ROOT / "tests" / "fixtures" / "dogfood" / "corpus123" / "arbiter" / "netlist.json"

JSON_SHA = "23c3e5f2faff7113541dfa8f47277b13b19fa07eed64234ebef0a347d562ca60"
LEAN_SHA = "866ec3dddac6c0a71b3c0d3554d7de34e32c5c1b935f4fd14ef7f71d1a21704b"

CLEAN_ENV = {"RTLLINK_IR_SPLIT_SMT2": "", "RTLLINK_IR_SPLIT_SOLVER": ""}


def run_script(*args: str, env: dict[str, str] | None = None):
    return subprocess.run(
        [sys.executable, str(SCRIPT), *args],
        cwd=ROOT, capture_output=True, text=True, timeout=180,
        env={**os.environ, **CLEAN_ENV, **(env or {})})


def build_light(*args: str, **kwargs):
    with mock.patch.dict(os.environ, CLEAN_ENV):
        return split.build_manifest(CONFIG, *args, **kwargs)


def copy_example(dest: Path) -> Path:
    shutil.copytree(EXAMPLE, dest, dirs_exist_ok=True)
    return dest / "design.toml"


def report_snapshot(directory: Path) -> dict[str, str | None]:
    snapshot: dict[str, str | None] = {}
    for name in ("report.json", "report.md"):
        path = directory / name
        snapshot[name] = split.sha256_file(path) if path.is_file() else None
    return snapshot


def make_sva_design(tmp: Path) -> tuple[Path, Path]:
    (tmp / "data").mkdir(parents=True)
    shutil.copy2(DOGFOOD_JSON, tmp / "data" / "net.json")
    digest = split.sha256_file(tmp / "data" / "net.json")
    (tmp / "design.toml").write_text(f"""[design]
name = "axi_arbiter_wrap"
emitter = "generic"
top = "axi_arbiter_wrap"
sources = []
include_dirs = []
defines = {{}}
params = {{}}
frontend = "yosys"
shims = []
blackbox = []

[clock]
ports = ["clk_i"]

[reset]
port = "rst_ni"
active_low = true

[lean]
spec = "Spec.lean"
model = "gen/Model.lean"
backend = "decide"

[netlist]
image = "data/net.json"
module = "axi_arbiter_wrap"
sha256 = "{digest}"
yosys = "test"
pipeline = "test"

[gen]
out = "gen/Model.lean"

[ir_split]
sva = "spec.sva"
assertions = [{{ id = "contract_req_ready", sva_label = "assert_req_ready", lean = {{ kind = "sva_theorem" }} }}]
""", encoding="utf-8")
    sva = tmp / "spec.sva"
    sva.write_text("""module spec;
  assume_req_sel: assume property (sel_i |-> req_i);
  assert_req_ready: assert property (req_i |-> ready_i);
  cover_req: cover property (req_i);
endmodule
""", encoding="utf-8")
    return tmp / "design.toml", sva


class LightweightManifestTests(unittest.TestCase):
    def test_issue101_manifest_interface_lean_and_schema(self):
        with mock.patch.dict(os.environ, CLEAN_ENV):
            manifest, artifact = split.build_manifest(CONFIG)
        self.assertIsNone(artifact)
        self.assertEqual(manifest["schema_version"], 1)
        self.assertEqual(manifest["kind"], "rtllink.ir-split")
        self.assertEqual(manifest["status"], "pass")
        self.assertEqual(manifest["design"]["module"], "counter")
        self.assertEqual(manifest["interface"]["top"], "counter")
        self.assertEqual(
            [(p["name"], p["direction"], p["width"], p["lean_field"])
             for p in manifest["interface"]["ports"]],
            [("clk", "input", 1, "clk"),
             ("en", "input", 1, "en"),
             ("q", "output", 4, "q"),
             ("rst_n", "input", 1, "rst_n")])
        self.assertEqual(manifest["interface"]["state"],
                         [{"field": "r_q", "width": 4}])
        self.assertEqual(manifest["source"]["image"]["sha256"], JSON_SHA)
        self.assertTrue(manifest["source"]["image"]["match"])
        self.assertEqual(manifest["lean"]["emitted_sha256"], LEAN_SHA)
        self.assertTrue(manifest["lean"]["existing"])
        self.assertTrue(all(item["matches_emitted"]
                            for item in manifest["lean"]["existing"]))
        self.assertEqual(manifest["smt2"]["status"], "skipped")
        self.assertIn("opt-in", manifest["smt2"]["reason"])
        self.assertEqual(manifest["solver"]["status"], "skipped")
        self.assertEqual(manifest["obligations"], [])
        self.assertTrue(manifest["checks"]["obligations"]["ok"])
        self.assertTrue(manifest["non_claims"])
        body = dict(manifest)
        digest = body.pop("sha256")
        self.assertEqual(canonical_hash(body), digest)

    def test_manifest_and_artifacts_are_deterministic_and_no_report(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-165-ir-") as tmp:
            design = copy_example(Path(tmp) / "design")
            before = report_snapshot(design.parent)
            out1 = Path(tmp) / "out1"
            out2 = Path(tmp) / "out2"
            with mock.patch.dict(os.environ, CLEAN_ENV):
                first, art1 = split.build_manifest(
                    design, out_dir=out1,
                    obligations_file=OBLIGATIONS)
                second, art2 = split.build_manifest(
                    design, out_dir=out2,
                    obligations_file=OBLIGATIONS)
            self.assertEqual(json.dumps(first, sort_keys=True),
                             json.dumps(second, sort_keys=True))
            self.assertNotEqual(art1, art2)
            self.assertEqual(
                (out1 / "ir-split.json").read_bytes(),
                (out2 / "ir-split.json").read_bytes())
            self.assertEqual(
                (out1 / "lean" / "CounterYosys.lean").read_bytes(),
                (out2 / "lean" / "CounterYosys.lean").read_bytes())
            self.assertEqual(
                split.sha256_file(out1 / "lean" / "CounterYosys.lean"),
                LEAN_SHA)
            self.assertEqual(report_snapshot(design.parent), before)
            self.assertFalse((out1 / "report.json").exists())
            self.assertFalse((out1 / "report.md").exists())

    def test_report_files_preserved_with_and_without_existing_report(self):
        for existing in (False, True):
            with self.subTest(existing_report=existing):
                with tempfile.TemporaryDirectory(
                        prefix="rtllink-165-report-") as tmp:
                    design = copy_example(Path(tmp) / "design")
                    for name in ("report.json", "report.md"):
                        path = design.parent / name
                        if existing:
                            path.write_text(
                                '{"sentinel": "report.json"}\n' if name.endswith(".json")
                                else "# sentinel report\n", encoding="utf-8")
                        else:
                            path.unlink(missing_ok=True)
                    before = report_snapshot(design.parent)
                    out = Path(tmp) / "out"
                    proc = run_script(
                        "--config", str(design),
                        "--obligations", str(OBLIGATIONS),
                        "--out", str(out))
                    self.assertEqual(proc.returncode, 0, proc.stderr)
                    after = report_snapshot(design.parent)
                    self.assertEqual(after, before)
                    self.assertEqual(after["report.json"],
                                     before["report.json"])
                    self.assertFalse((out / "report.json").exists())
                    self.assertFalse((out / "report.md").exists())

    def test_cli_single_json_and_out(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-165-ir-cli-") as tmp:
            design = copy_example(Path(tmp) / "design")
            before = report_snapshot(design.parent)
            out = Path(tmp) / "out"
            proc = run_script(
                "--config", str(design),
                "--obligations", str(OBLIGATIONS),
                "--out", str(out))
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertEqual(proc.stderr, "")
            payload = json.loads(proc.stdout)
            self.assertEqual(payload["status"], "pass")
            self.assertEqual(payload["checks"]["obligations"]["count"], 3)
            self.assertTrue((out / "ir-split.json").is_file())
            self.assertTrue((out / "lean" / "CounterYosys.lean").is_file())
            self.assertFalse((out / "smt2").exists())
            self.assertEqual(report_snapshot(design.parent), before)

    def test_opt_in_smt2_missing_tool_fails_closed(self):
        proc = run_script(
            "--config", str(CONFIG), "--run-smt2",
            "--yosys", "/nonexistent/rtllink-yosys")
        self.assertEqual(proc.returncode, 2)
        self.assertEqual(proc.stdout, "")
        self.assertIn("tool not found", proc.stderr)

    def test_unpinned_design_and_non_executable_tool_fail_closed(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-165-err-") as tmp:
            design = copy_example(Path(tmp) / "design")
            text = design.read_text(encoding="utf-8")
            design.write_text(
                text.replace(
                    f'sha256 = "{JSON_SHA}"', 'sha256 = "unpinned"'),
                encoding="utf-8")
            proc = run_script("--config", str(design))
            self.assertEqual(proc.returncode, 2)
            self.assertEqual(proc.stdout, "")
            self.assertEqual(len(proc.stderr.strip().splitlines()), 1)
            self.assertTrue(proc.stderr.startswith("error: "), proc.stderr)
            self.assertNotIn("Traceback", proc.stderr)

            not_exec = Path(tmp) / "yosys-not-exec"
            not_exec.write_text("#!/bin/sh\nexit 0\n", encoding="utf-8")
            not_exec.chmod(0o644)
            proc = run_script(
                "--config", str(CONFIG), "--run-smt2",
                "--yosys", str(not_exec))
            self.assertEqual(proc.returncode, 2)
            self.assertEqual(proc.stdout, "")
            self.assertEqual(len(proc.stderr.strip().splitlines()), 1)
            self.assertIn("not executable", proc.stderr)
            self.assertNotIn("Traceback", proc.stderr)

    def test_env_opt_in_and_missing_solver_tools_fail_closed(self):
        proc = run_script(
            "--config", str(CONFIG),
            env={"RTLLINK_IR_SPLIT_SMT2": "1",
                 "RTLLINK_YOSYS": "/nonexistent/rtllink-yosys"})
        self.assertEqual(proc.returncode, 2)
        self.assertEqual(proc.stdout, "")
        self.assertEqual(len(proc.stderr.strip().splitlines()), 1)
        self.assertIn("tool not found", proc.stderr)

        proc = run_script(
            "--config", str(CONFIG), "--run-solver",
            "--yosys", "/nonexistent/rtllink-yosys",
            "--z3", "/nonexistent/rtllink-z3")
        self.assertEqual(proc.returncode, 2)
        self.assertEqual(proc.stdout, "")
        self.assertEqual(len(proc.stderr.strip().splitlines()), 1)
        self.assertIn("tool not found", proc.stderr)

        # SMT2 generation mocked so the missing z3 path is reached in a
        # lightweight run (no real Yosys needed).
        minimal_smt2 = "\n".join([
            "; yosys-smt2-module counter",
            "(declare-sort |counter_s| 0)",
            "; yosys-smt2-input clk 1",
            "; yosys-smt2-input en 1",
            "; yosys-smt2-input rst_n 1",
            "; yosys-smt2-output q 4",
            "; yosys-smt2-register q 4",
            "(define-fun |counter_n clk| ((state |counter_s|)) Bool true)",
            "(define-fun |counter_n en| ((state |counter_s|)) Bool true)",
            "(define-fun |counter_n rst_n| ((state |counter_s|)) Bool true)",
            "(define-fun |counter_n q| ((state |counter_s|)) (_ BitVec 4) #b0000)",
            "(define-fun |counter_t| ((state |counter_s|) (next_state |counter_s|)) Bool true)",
        ])
        with mock.patch.dict(
                os.environ,
                {**CLEAN_ENV, "RTLLINK_IR_SPLIT_SOLVER": "1",
                 "RTLLINK_YOSYS": sys.executable,
                 "RTLLINK_Z3": "/nonexistent/rtllink-z3"}), \
                mock.patch.object(split, "generate_smt2",
                                  return_value=minimal_smt2), \
                mock.patch.object(split, "yosys_version",
                                  return_value="fake-yosys"):
            with self.assertRaisesRegex(split.SplitError, "tool not found"):
                split.build_manifest(CONFIG, obligations_file=OBLIGATIONS)


class ObligationValidationTests(unittest.TestCase):
    def _run_with_obligations(self, doc: dict, *, design: Path = CONFIG):
        with tempfile.TemporaryDirectory(prefix="rtllink-165-ob-") as tmp:
            path = Path(tmp) / "obligations.json"
            path.write_text(json.dumps(doc), encoding="utf-8")
            with mock.patch.dict(os.environ, CLEAN_ENV):
                manifest, _ = split.build_manifest(
                    design, obligations_file=path)
        return manifest

    def test_fixture_obligations_map_lean_none_and_smt2_expression(self):
        with mock.patch.dict(os.environ, CLEAN_ENV):
            manifest, _ = split.build_manifest(
                CONFIG, obligations_file=OBLIGATIONS)
        self.assertEqual(manifest["status"], "pass")
        by_id = {item["id"]: item for item in manifest["obligations"]}
        self.assertEqual(set(by_id), {
            "assume_reset_released",
            "assert_increment_when_enabled",
            "assert_hold_when_disabled"})
        self.assertEqual(by_id["assume_reset_released"]["kind"], "assume")
        self.assertEqual(by_id["assert_hold_when_disabled"]["smt2"]["kind"],
                         "expression")
        self.assertEqual(by_id["assert_hold_when_disabled"]["signals"],
                         ["en", "q"])
        self.assertIsNone(by_id["assert_hold_when_disabled"]["resolution"]["lean"])
        self.assertTrue(by_id["assert_hold_when_disabled"]["resolution"]["smt2"])

    def test_unknown_signal_and_width_mismatch_fail_closed(self):
        bad_signal = {
            "assertions": [{
                "id": "bad_signal",
                "smt2": {"kind": "expression", "expr": {
                    "op": "eq", "args": [
                        {"signal": "nope", "state": "current"},
                        {"const": 0, "width": 1}]}},
            }]
        }
        manifest = self._run_with_obligations(bad_signal)
        self.assertEqual(manifest["status"], "fail")
        self.assertFalse(manifest["checks"]["obligations"]["ok"])
        self.assertTrue(any("unknown signal" in msg for msg in
                            manifest["checks"]["obligations"]["errors"]))

        bad_width = {
            "assertions": [{
                "id": "bad_width",
                "smt2": {"kind": "expression", "expr": {
                    "op": "eq", "args": [
                        {"signal": "q", "state": "current"},
                        {"const": 0, "width": 1}]}},
            }]
        }
        manifest = self._run_with_obligations(bad_width)
        self.assertEqual(manifest["status"], "fail")
        self.assertTrue(any("width mismatch" in msg for msg in
                            manifest["checks"]["obligations"]["errors"]))

    def test_invalid_next_input_duplicate_id_and_unknown_label(self):
        bad_expr = {
            "assertions": [{
                "id": "bad_next_input",
                "smt2": {"kind": "expression", "expr": {
                    "op": "eq", "args": [
                        {"signal": "en", "state": "next"},
                        {"const": 0, "width": 1}]}},
            }]
        }
        manifest = self._run_with_obligations(bad_expr)
        self.assertEqual(manifest["status"], "fail")
        self.assertTrue(any("cannot be read in next state" in msg for msg in
                            manifest["checks"]["obligations"]["errors"]))

        duplicate = {
            "assumptions": [{"id": "same"}],
            "assertions": [{"id": "same"}],
        }
        manifest = self._run_with_obligations(duplicate)
        self.assertEqual(manifest["status"], "fail")
        self.assertTrue(any("duplicate obligation id" in msg for msg in
                            manifest["checks"]["obligations"]["errors"]))

        no_sva = {
            "assertions": [{"id": "link", "sva_label": "missing"}],
        }
        manifest = self._run_with_obligations(no_sva)
        self.assertEqual(manifest["status"], "fail")
        self.assertTrue(any("no SVA source" in msg for msg in
                            manifest["checks"]["obligations"]["errors"]))

    def test_lean_theorem_resolution_and_missing_declaration(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-165-lean-") as tmp:
            design = copy_example(Path(tmp) / "design")
            doc = {
                "assertions": [{
                    "id": "linked",
                    "lean": {"kind": "lean_theorem",
                             "file": "Spec.lean",
                             "theorem": "counter_safe"},
                }]
            }
            path = Path(tmp) / "ob.json"
            path.write_text(json.dumps(doc), encoding="utf-8")
            with mock.patch.dict(os.environ, CLEAN_ENV):
                missing, _ = split.build_manifest(
                    design, obligations_file=path)
            self.assertEqual(missing["status"], "fail")
            self.assertTrue(any("not found" in msg for msg in
                                missing["checks"]["obligations"]["errors"]))
            (design.parent / "Spec.lean").write_text(
                "theorem counter_safe : True := trivial\n", encoding="utf-8")
            with mock.patch.dict(os.environ, CLEAN_ENV):
                found, _ = split.build_manifest(
                    design, obligations_file=path)
            self.assertEqual(found["status"], "pass")
            item = found["obligations"][0]
            self.assertTrue(item["resolution"]["lean"])
            self.assertEqual(item["lean"]["file"], "Spec.lean")

    def test_design_toml_and_sva_label_mapping(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-165-sva-") as tmp:
            design, _sva = make_sva_design(Path(tmp))
            with mock.patch.dict(os.environ, CLEAN_ENV):
                manifest, _ = split.build_manifest(design)
            self.assertEqual(manifest["status"], "pass")
            self.assertEqual(manifest["sva"]["status"], "parsed")
            self.assertEqual(manifest["sva"]["signal_map"],
                             {"ready_i": "ready", "req_i": "req",
                              "sel_i": "sel"})
            by_id = {item["id"]: item for item in manifest["obligations"]}
            # Explicit design.toml obligation linked by SVA label.
            linked = by_id["contract_req_ready"]
            self.assertEqual(linked["source"], "design")
            self.assertEqual(linked["sva"]["label"], "assert_req_ready")
            self.assertEqual(linked["sva"]["directive"], "assert")
            self.assertTrue(linked["resolution"]["lean"])
            self.assertEqual(linked["lean"]["theorem"],
                             "sva_req_imply_ready_witness")
            # Unreferenced SVA assume is auto-mapped; its SMT2 side is
            # explicitly unlinked and the cover is not an obligation.
            self.assertIn("assume_req_sel", by_id)
            self.assertEqual(by_id["assume_req_sel"]["kind"], "assume")
            self.assertEqual(by_id["assume_req_sel"]["source"], "sva")
            self.assertEqual(by_id["assume_req_sel"]["smt2"]["kind"], "none")
            self.assertNotIn("cover_req", by_id)
            self.assertEqual(len(by_id), 2)

    def test_sva_label_directive_mismatch_fails(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-165-sva-bad-") as tmp:
            design, _sva = make_sva_design(Path(tmp))
            doc = {"assertions": [{
                "id": "wrong_kind",
                "sva_label": "assume_req_sel",
                "lean": {"kind": "sva_theorem"},
            }]}
            path = Path(tmp) / "bad.json"
            path.write_text(json.dumps(doc), encoding="utf-8")
            with mock.patch.dict(os.environ, CLEAN_ENV):
                manifest, _ = split.build_manifest(
                    design, obligations_file=path)
            self.assertEqual(manifest["status"], "fail")
            self.assertTrue(any("is assume, expected assert" in msg for msg in
                                manifest["checks"]["obligations"]["errors"]))

    def test_explicit_sva_theorem_directive_mismatch_fails(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-165-sva-thm-") as tmp:
            design, _sva = make_sva_design(Path(tmp))
            doc = {"assertions": [{
                "id": "wrong_theorem",
                "lean": {"kind": "sva_theorem",
                         "theorem": "sva_sel_imply_req_witness"},
            }]}
            path = Path(tmp) / "bad.json"
            path.write_text(json.dumps(doc), encoding="utf-8")
            with mock.patch.dict(os.environ, CLEAN_ENV):
                manifest, _ = split.build_manifest(
                    design, obligations_file=path)
            self.assertEqual(manifest["status"], "fail")
            by_id = {item["id"]: item for item in manifest["obligations"]}
            self.assertFalse(by_id["wrong_theorem"]["resolution"]["lean"])
            self.assertEqual(by_id["wrong_theorem"]["lean"]["directive"],
                             "assume")
            self.assertTrue(any(
                "is assume, expected assert" in msg for msg in
                manifest["checks"]["obligations"]["errors"]))

            good = {"assertions": [{
                "id": "right_theorem",
                "lean": {"kind": "sva_theorem",
                         "theorem": "sva_req_imply_ready_witness"},
            }]}
            path.write_text(json.dumps(good), encoding="utf-8")
            with mock.patch.dict(os.environ, CLEAN_ENV):
                manifest, _ = split.build_manifest(
                    design, obligations_file=path)
            self.assertEqual(manifest["status"], "pass", manifest)
            by_id = {item["id"]: item for item in manifest["obligations"]}
            self.assertTrue(by_id["right_theorem"]["resolution"]["lean"])

    def test_contract_json_ir_split_route(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-165-contract-") as tmp:
            design = copy_example(Path(tmp) / "design")
            contract_path = design.parent / "contract.json"
            contract = json.loads(contract_path.read_text(encoding="utf-8"))
            contract["ir_split"] = {
                "assumptions": [{
                    "id": "contract_assume",
                    "lean": {"kind": "none"},
                    "smt2": {"kind": "expression", "expr": {
                        "op": "eq", "args": [
                            {"signal": "rst_n", "state": "current"},
                            {"const": 1, "width": 1}]}},
                }],
                "assertions": [{
                    "id": "contract_assert",
                    "lean": {"kind": "none"},
                    "smt2": {"kind": "expression", "expr": {
                        "op": "eq", "args": [
                            {"signal": "q", "state": "current"},
                            {"signal": "q", "state": "current"}]}},
                }],
            }
            contract_path.write_text(
                json.dumps(contract, indent=2) + "\n", encoding="utf-8")
            with mock.patch.dict(os.environ, CLEAN_ENV):
                manifest, _ = split.build_manifest(design)
            self.assertEqual(manifest["status"], "pass")
            self.assertEqual(
                manifest["source"]["contract"]["sha256"],
                split.sha256_file(contract_path))
            by_id = {item["id"]: item for item in manifest["obligations"]}
            self.assertEqual(set(by_id),
                             {"contract_assume", "contract_assert"})
            self.assertEqual(by_id["contract_assume"]["source"], "contract")
            self.assertEqual(by_id["contract_assert"]["kind"], "assert")
            self.assertTrue(by_id["contract_assert"]["resolution"]["smt2"])

    def test_python_fallback_toml_parses_inline_ir_split(self):
        from rtllink import _toml as fallback_toml
        with tempfile.TemporaryDirectory(prefix="rtllink-165-toml-") as tmp:
            design, _sva = make_sva_design(Path(tmp))
            raw = fallback_toml.loads(design.read_text(encoding="utf-8"))
            self.assertEqual(
                raw["ir_split"]["assertions"][0]["id"],
                "contract_req_ready")
            with mock.patch.dict(os.environ, CLEAN_ENV), \
                    mock.patch.object(split, "tomllib", fallback_toml):
                manifest, _ = split.build_manifest(design)
            self.assertEqual(manifest["status"], "pass", manifest)
            by_id = {item["id"]: item for item in manifest["obligations"]}
            self.assertTrue(by_id["contract_req_ready"]["resolution"]["lean"])


class OptInToolTests(unittest.TestCase):
    @classmethod
    def _tools(cls):
        yosys = os.environ.get("RTLLINK_YOSYS") or shutil.which("yosys")
        z3 = os.environ.get("RTLLINK_Z3") or shutil.which("z3")
        if not yosys or not z3:
            raise unittest.SkipTest(
                "opt-in: yosys/z3 not available (set RTLLINK_YOSYS/RTLLINK_Z3)")
        return yosys, z3

    def test_counter_smt2_agreement_and_solver_pass(self):
        yosys, z3 = self._tools()
        with tempfile.TemporaryDirectory(prefix="rtllink-165-e2e-") as tmp:
            out = Path(tmp) / "out"
            proc = run_script(
                "--config", str(CONFIG),
                "--obligations", str(OBLIGATIONS),
                "--run-solver", "--yosys", yosys, "--z3", z3,
                "--out", str(out))
            self.assertEqual(proc.returncode, 0, proc.stderr)
            self.assertEqual(proc.stderr, "")
            manifest = json.loads(proc.stdout)
            self.assertEqual(manifest["status"], "pass")
            smt2 = manifest["smt2"]
            self.assertEqual(smt2["status"], "generated")
            self.assertTrue(smt2["agreement"]["ok"])
            self.assertEqual(smt2["agreement"]["modules_in_smt2"], ["counter"])
            self.assertEqual(smt2["artifact"], "smt2/counter.smt2")
            self.assertTrue((out / "smt2" / "counter.smt2").is_file())
            solver = manifest["solver"]
            self.assertEqual(solver["status"], "pass")
            self.assertEqual(len(solver["results"]), 2)
            self.assertTrue(all(item["actual"] == "unsat" and item["ok"]
                                for item in solver["results"]))
            self.assertEqual(solver["assumptions"],
                             ["assume_reset_released"])

    def test_solver_detects_a_false_assertion(self):
        yosys, z3 = self._tools()
        doc = json.loads(OBLIGATIONS.read_text(encoding="utf-8"))
        # Under en=0 this claims q increments, which is false -> sat.
        expr = doc["assertions"][0]["smt2"]["expr"]
        expr["args"][0]["args"][1]["const"] = 0
        doc["assertions"][1]["smt2"]["expr"] = expr
        doc["assertions"][1]["id"] = "assert_bad_hold"
        with tempfile.TemporaryDirectory(prefix="rtllink-165-e2e-bad-") as tmp:
            path = Path(tmp) / "bad.json"
            path.write_text(json.dumps(doc), encoding="utf-8")
            proc = run_script(
                "--config", str(CONFIG),
                "--obligations", str(path),
                "--run-solver", "--yosys", yosys, "--z3", z3)
            self.assertEqual(proc.returncode, 1, proc.stderr)
            manifest = json.loads(proc.stdout)
            self.assertEqual(manifest["status"], "fail")
            by_id = {item["id"]: item for item in manifest["solver"]["results"]}
            self.assertEqual(by_id["assert_bad_hold"]["actual"], "sat")
            self.assertFalse(by_id["assert_bad_hold"]["ok"])


class DocsAndBoundaryTests(unittest.TestCase):
    def test_plan_doc_documents_design_evidence_schema_and_limits(self):
        plan = ROOT / "docs" / "plans" / "issue-165-ir-split.md"
        self.assertTrue(plan.is_file())
        text = plan.read_text(encoding="utf-8")
        for token in (
                "issuecomment-7794125071",
                "scripts/issue165_ir_split.py",
                "rtllink.ir-split",
                "write_smt2",
                "0.71+164",
                "0.48+80",
                "4.15.5",
                "4.13.4",
                "assert_increment_when_enabled",
                "assert_hold_when_disabled",
                "unsat",
                "non-claim",
                "BTOR2",
                "--run-smt2",
                "--run-solver",
                "future integration",
        ):
            self.assertIn(token, text)

    def test_default_version_and_frozen_digests_unchanged(self):
        import tomllib
        pyproject = tomllib.loads(
            (ROOT / "pyproject.toml").read_text(encoding="utf-8"))
        self.assertEqual(pyproject["project"]["version"], "0.5.12")
        self.assertEqual(
            split.sha256_file(EXAMPLE / "data" / "counter_yosys.json"),
            JSON_SHA)
        self.assertEqual(
            split.sha256_file(EXAMPLE / "gen" / "CounterYosys.lean"),
            LEAN_SHA)
        # Default check/report path is untouched by this standalone script.
        self.assertNotIn("issue165_ir_split",
                         (ROOT / "cli" / "rtllink" / "cli.py").read_text(
                             encoding="utf-8"))


if __name__ == "__main__":
    unittest.main()
