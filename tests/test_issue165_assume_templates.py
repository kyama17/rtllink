"""Issue #165 item 3: reusable boundary environment assumption templates.

Templates are deterministic expansions into the existing single-clock,
two-valued SVA subset; they go through the ordinary parser/lowering and keep
template-free outputs/digests byte-identical.  These tests pin exact expansion
semantics, config/CLI reuse, manifest recording, Lean typecheck/mutant killing
(when ``lean`` is available), fail-closed exit 2 with no writes, and report
non-pollution.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue165_assume_templates -v
"""

from __future__ import annotations

from dataclasses import replace
import io
import json
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
EXAMPLE = ROOT / "examples" / "prim_fifo_sync"
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import audit as audit_mod          # noqa: E402
from rtllink import cli as cli_mod              # noqa: E402
from rtllink import crosscheck as crosscheck_mod  # noqa: E402
from rtllink import ir as ir_mod                # noqa: E402
from rtllink import report as report_mod        # noqa: E402
from rtllink import signoff as signoff_mod      # noqa: E402
from rtllink import sva as sva_mod              # noqa: E402
from rtllink import sva_templates               # noqa: E402
from rtllink import xcheck as xcheck_mod        # noqa: E402
from rtllink.config import ConfigError, load_config  # noqa: E402

BASE_SVA = """// issue #165 item 3 boundary fixture
module boundary;
  cover property (req_i);
  assert property (req_i |-> ready_i);
endmodule
"""


def lean_binary() -> str | None:
    lean = shutil.which("lean")
    if lean is None:
        lean = str(Path.home() / ".elan" / "bin" / "lean")
    return lean if Path(lean).is_file() else None


def run_cli(*argv: str) -> tuple[int, str, str]:
    out, err = io.StringIO(), io.StringIO()
    with mock.patch("sys.stdout", out), mock.patch("sys.stderr", err):
        code = cli_mod.main(list(argv))
    return code, out.getvalue(), err.getvalue()


def make_design(tmp: Path, *, backend: str = "bv_decide") -> Path:
    """A self-contained design dir with a pinned image and a small contract."""
    design = tmp / "design"
    design.mkdir()
    (design / "data").mkdir()
    shutil.copy2(EXAMPLE / "data" / "prim_fifo_d2_w8.json",
                 design / "data" / "prim_fifo_d2_w8.json")
    contract = {
        "task_id": "issue165_assume_templates", "title": "SVA templates fixture",
        "nl_spec": "A fixture with a pinned Yosys image, one SVA file and "
                   "automatically generated mux/compare/mask/reset mutants.",
        "formal": {"statement": "theorem fixture : 1 = 1", "theorem": "fixture"},
        "acceptance": {"build": True}, "budget": {"max_rounds": 1},
    }
    (design / "contract.json").write_text(
        json.dumps(contract, indent=2) + "\n", encoding="utf-8")
    mutants_dir = design / "audit" / "mutants"
    mutants_dir.mkdir(parents=True)
    for path in (EXAMPLE / "audit" / "mutants").glob("indep_*.lean"):
        shutil.copy2(path, mutants_dir / path.name)
    shutil.copy2(EXAMPLE / "audit" / "vacuity.lean",
                 design / "audit" / "vacuity.lean")
    text = (EXAMPLE / "design.toml").read_text(encoding="utf-8")
    text = text.replace('backend = "decide"', f'backend = "{backend}"')
    text = text.replace("model = \"../../lean/RTLLink/Spec/Gen/PrimFifoD2.lean\"",
                        'model = "Spec.lean"')
    text = text.replace('[crosscheck]\nsimulator = "python"',
                        '[crosscheck]\ntarget = "none"\nsimulator = "python"')
    (design / "design.toml").write_text(text, encoding="utf-8")
    for name in ("lean-toolchain", "pyproject.toml", "lakefile.toml"):
        shutil.copy2(ROOT / name, tmp / name)
    return design


def fake_lean(path: Path, ctx, timeout_s, repo_root):
    """Vacuity passes; every mutant fails (the audit kills it)."""
    rc = 0 if path.name == "vacuity.lean" else 1
    return rc, 0.01, "" if rc == 0 else "error: unsolved goals"


class Issue165AssumeTemplateTests(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="rtllink-165-tpl-"))
        self.addCleanup(shutil.rmtree, self.tmp, ignore_errors=True)
        self.design = make_design(self.tmp)
        self.sva = self.design / "spec.sva"
        self.sva.write_text(BASE_SVA, encoding="utf-8")
        self.cfg_path = self.design / "design.toml"
        self.lean = lean_binary()

    def spec(self, *extra: str, text: str | None = None,
             source_name: str = "spec.sva") -> dict:
        source = self.design / source_name
        source.write_text(text if text is not None else BASE_SVA,
                          encoding="utf-8")
        code, out, err = run_cli("spec", "--sva", str(source),
                                 "--config", str(self.cfg_path), "--json",
                                 *extra)
        self.assertEqual((code, err), (0, ""), err)
        payload = json.loads(out)
        record = json.loads((self.design / "audit" / "sva.json").read_text())
        self.assertEqual(record["sha256"], signoff_mod.canonical_hash(
            {k: v for k, v in record.items() if k != "sha256"}))
        return payload

    def typecheck(self, path: Path) -> tuple[int, str]:
        proc = subprocess.run([self.lean, str(path)], capture_output=True,
                              text=True)
        return proc.returncode, (proc.stdout + proc.stderr).strip()

    # -- expansion / manifest / determinism --------------------------------

    def test_cli_templates_expand_record_and_are_deterministic(self):
        args = (
            "--assume-template", "stall_stable(req_i, ready_i)",
            "--assume-template", "bounded_response(req_i, ready_i, 2)",
            "--assume-template", "fault_recovery_bounded(req_i, ready_i, 0)",
        )
        first = self.spec(*args)
        first_bytes = {
            item["path"]: (self.design / item["path"]).read_bytes()
            for item in first["generated"]
        }
        self.assertEqual([item["name"] for item in first["templates"]],
                         ["stall_stable", "bounded_response",
                          "fault_recovery_bounded"])
        self.assertEqual(
            [item["expanded"] for item in first["templates"]],
            ["!ready_i || $stable(req_i)",
             "req_i |-> ##2 ready_i",
             "$rose(req_i) |-> ##0 ready_i"])
        self.assertTrue(all(item["directive"] == "assume"
                            for item in first["templates"]))
        self.assertTrue(all(item["theorem"].startswith("sva_")
                            for item in first["templates"]))
        templated = [p for p in first["properties"] if "template" in p]
        self.assertEqual([p["template"]["name"] for p in templated],
                         ["stall_stable", "bounded_response",
                          "fault_recovery_bounded"])
        self.assertTrue(all(p["directive"] == "assume" for p in templated))
        self.assertEqual([p["template"]["instantiation"] for p in templated],
                         [item["instantiation"] for item in first["templates"]])
        written = [item["path"] for item in first["generated"]]
        self.assertEqual(len([p for p in written if "/mutants/sva_" in p]),
                         len([p for p in first["properties"]
                              if p["directive"] != "cover"
                              or p["kind"] != "cover_atom"]))
        spec_text = (self.design / "Spec.lean").read_text()
        for name in ("sva_ready_not_or_req_stable",
                     "sva_req_imply_ready_delay2",
                     "sva_req_rose_imply_ready_delay0"):
            self.assertIn(f"def {name} (tr : Trace) (t : Nat) : Prop", spec_text)
        # Same arguments on a clean manifest produce byte-identical artifacts.
        second = self.spec(*args)
        self.assertEqual(first["templates"], second["templates"])
        self.assertEqual(
            {item["path"]: (self.design / item["path"]).read_bytes()
             for item in second["generated"]},
            first_bytes)

    def test_exact_template_semantics_and_cycle_boundaries(self):
        doc = sva_mod.parse_text(
            BASE_SVA,
            assume_templates=[
                "stall_stable(req_i, ready_i)",
                "bounded_response(sel_i, ready_i, 8)",
                "bounded_response(req_i, ready_i, 0)",
                "fault_recovery_bounded(sel_i, req_chk_i, 0)",
            ])
        entries = doc["entries"][2:]
        stall, rsp8, rsp0, fault = entries
        # stall_stable: !ready || $stable(hold) -> readiness implies stability.
        self.assertEqual(stall["directive"], "assume")
        self.assertEqual(stall["kind"], "not_or")
        self.assertEqual(stall["antecedent"], "ready_i")
        self.assertEqual(stall["consequent"], "req_i")
        self.assertEqual(stall["consequent_expr"], "$stable(req_i)")
        self.assertEqual((stall["delay_min"], stall["delay_max"]), (0, 0))
        self.assertFalse(stall["consecutive"])
        # bounded_response: exact fixed delay, not a range/eventually.
        self.assertEqual(rsp8["kind"], "implies_delay")
        self.assertEqual((rsp8["delay_min"], rsp8["delay_max"]), (8, 8))
        self.assertEqual(rsp8["antecedent_expr"], "sel_i")
        self.assertEqual(rsp8["consequent_expr"], "ready_i")
        self.assertEqual((rsp0["delay_min"], rsp0["delay_max"]), (0, 0))
        self.assertEqual(rsp0["text"], "req_i |-> ##0 ready_i")
        # fault_recovery_bounded: $rose edge on antecedent, bounded delay.
        self.assertEqual(fault["kind"], "implies_delay")
        self.assertEqual(fault["antecedent_operand"]["op"], "rose")
        self.assertEqual(fault["antecedent_expr"], "$rose(sel_i)")
        self.assertEqual((fault["delay_min"], fault["delay_max"]), (0, 0))
        self.assertEqual([t["expanded"] for t in doc["templates"]],
                         ["!ready_i || $stable(req_i)",
                          "sel_i |-> ##8 ready_i",
                          "req_i |-> ##0 ready_i",
                          "$rose(sel_i) |-> ##0 req_chk_i"])

    def test_template_free_outputs_and_digest_are_unchanged(self):
        manifest = self.spec()
        self.assertNotIn("templates", manifest)
        self.assertTrue(all("template" not in item
                            for item in manifest["properties"]))
        record = json.loads((self.design / "audit" / "sva.json").read_text())
        self.assertNotIn("templates", record)
        self.assertEqual(
            set(record),
            {"schema_version", "kind", "generator", "module", "source",
             "source_sha256", "subset", "signal_map", "properties",
             "generated", "sha256"})
        hashes = {item["path"]: item["sha256"] for item in manifest["generated"]}
        # Pinned bytes from the pre-template lowering for BASE_SVA.
        self.assertEqual(hashes["Spec.lean"],
                         "2911997505b7440ae179fbd92f3ea92a17c3a668cb5e3bb7c6bd22cee20f1076")
        self.assertEqual(
            hashes["audit/vacuity.lean"],
            "dd80c07a05c653ed8b44a8decfa3e8f5cbb9a15d287a2c2e386d2019a52e1435")

    # -- config reuse -------------------------------------------------------

    def test_design_sva_assume_templates_declare_and_cli_appends(self):
        text = self.cfg_path.read_text(encoding="utf-8")
        text += ('\n[sva]\nassume_templates = ["stall_stable(req_i, ready_i)"]\n')
        self.cfg_path.write_text(text, encoding="utf-8")
        cfg = load_config(self.cfg_path)
        self.assertEqual(cfg.assume_templates,
                         ("stall_stable(req_i, ready_i)",))
        self.assertEqual(cfg.warnings, ())
        only_cfg = self.spec()
        self.assertEqual([t["name"] for t in only_cfg["templates"]],
                         ["stall_stable"])
        combined = self.spec("--assume-template",
                             "bounded_response(req_i, ready_i, 1)")
        self.assertEqual([t["name"] for t in combined["templates"]],
                         ["stall_stable", "bounded_response"])
        self.assertEqual([t["instantiation"] for t in combined["templates"]],
                         ["stall_stable(req_i, ready_i)",
                          "bounded_response(req_i, ready_i, 1)"])

    def test_invalid_config_declaration_is_exit_2_before_writes(self):
        text = self.cfg_path.read_text(encoding="utf-8")
        self.cfg_path.write_text(
            text + '\n[sva]\nassume_templates = "stall_stable(req_i, ready_i)"\n',
            encoding="utf-8")
        original = self.cfg_path.read_text(encoding="utf-8")
        with self.assertRaises(ConfigError):
            load_config(self.cfg_path)
        code, out, err = run_cli("spec", "--sva", str(self.sva),
                                 "--config", str(self.cfg_path), "--json")
        self.assertEqual(code, 2)
        self.assertEqual(out, "")
        self.assertIn("error:", err)
        self.assertEqual(self.cfg_path.read_text(encoding="utf-8"), original)
        self.assertFalse((self.design / "Spec.lean").exists())
        self.assertFalse((self.design / "audit" / "sva.json").exists())

    # -- fail closed --------------------------------------------------------

    def test_rejections_fail_closed_without_writing_anything(self):
        fresh_root = Path(tempfile.mkdtemp(prefix="rtllink-165-tpl-bad-"))
        self.addCleanup(shutil.rmtree, fresh_root, ignore_errors=True)
        design = make_design(fresh_root, backend="decide")
        source = design / "spec.sva"
        source.write_text(BASE_SVA, encoding="utf-8")
        cfg_path = design / "design.toml"
        original_cfg = cfg_path.read_text(encoding="utf-8")
        cases = [
            ("stall_stable", "malformed"),
            ("stall_stable()", "expects 2"),
            ("stall_stable(req_i)", "expects 2"),
            ("stall_stable(req_i, ready_i, sel_i)", "expects 2"),
            ("stall_stable(req_i, req_i)", "distinct"),
            ("unknown_template(req_i, ready_i)", "unknown assume template"),
            ("stall_stable(valid_i, ready_i)", "outside the two-valued"),
            ("stall_stable(data_i[0], ready_i)", "single-bit fixture port"),
            ("bounded_response(req_i, ready_i, 9)", "bounded delay limit"),
            ("bounded_response(req_i, ready_i, -1)", "non-negative decimal"),
            ("bounded_response(req_i, ready_i, 1.5)", "non-negative decimal"),
            ("bounded_response(req_i, ready_i, x)", "non-negative decimal"),
            ("fault_recovery_bounded(req_i, ready_i)", "expects 3"),
            ("eventually_response(req_i, ready_i)", "SBY + --sva-evidence"),
            ("fair_ready(ready_i)", "SBY + --sva-evidence"),
            ("liveness_response(req_i, ready_i)", "SBY + --sva-evidence"),
        ]
        # Verify the rejection cases in one fresh directory that is never
        # written to (backend is "decide", so a leak would also rewrite it).
        for spec, needle in cases:
            with self.subTest(template=spec):
                code, out, err = run_cli(
                    "spec", "--sva", str(source), "--config", str(cfg_path),
                    "--json", "--assume-template", spec)
                self.assertEqual(code, 2)
                self.assertEqual(out, "")
                self.assertIn("error:", err)
                self.assertIn(needle, err)
                self.assertEqual(cfg_path.read_text(encoding="utf-8"),
                                 original_cfg)
                self.assertFalse((design / "Spec.lean").exists())
                self.assertFalse((design / "audit" / "sva.json").exists())
        # Duplicate instantiations and collisions with a file property fail too.
        for args, needle in (
            (["--assume-template", "stall_stable(req_i, ready_i)",
              "--assume-template", "stall_stable(req_i, ready_i)"],
             "duplicate SVA property"),
        ):
            code, out, err = run_cli(
                "spec", "--sva", str(source), "--config", str(cfg_path),
                "--json", *args)
            self.assertEqual(code, 2)
            self.assertEqual(out, "")
            self.assertIn("error:", err)
            self.assertIn(needle, err)
            self.assertEqual(cfg_path.read_text(encoding="utf-8"), original_cfg)
            self.assertFalse((design / "Spec.lean").exists())

    # -- Lean / audit integration -------------------------------------------

    @unittest.skipUnless(lean_binary(), "lean binary is unavailable")
    def test_generated_lean_typechecks_and_mutants_are_killed(self):
        manifest = self.spec(
            "--assume-template", "stall_stable(req_i, ready_i)",
            "--assume-template", "bounded_response(req_i, ready_i, 2)",
            "--assume-template", "fault_recovery_bounded(req_i, ready_i, 1)")
        code, err = self.typecheck(self.design / "Spec.lean")
        self.assertEqual(code, 0, err)
        code, err = self.typecheck(self.design / "audit" / "vacuity.lean")
        self.assertEqual(code, 0, err)
        mutants = [self.design / item["path"]
                   for item in manifest["generated"]
                   if "/mutants/sva_" in item["path"]]
        self.assertEqual(len(mutants), 4)  # assert + 3 template assumes
        for mutant in mutants:
            code, _ = self.typecheck(mutant)
            self.assertNotEqual(code, 0, mutant.name)

    def test_audit_end_to_end_with_templates_and_no_report_preservation(self):
        self.spec("--assume-template", "stall_stable(req_i, ready_i)",
                  "--assume-template", "bounded_response(req_i, ready_i, 2)")
        with mock.patch.object(audit_mod, "resolve_lean_env",
                               return_value=audit_mod.LeanContext("lean", {}, 0.0)), \
             mock.patch.object(audit_mod, "run_lean_direct", side_effect=fake_lean):
            code, out, err = run_cli("audit", str(self.cfg_path), "--json")
        self.assertEqual((code, err), (0, ""), err)
        result = json.loads(out)
        self.assertEqual(result["status"], report_mod.PASS)
        self.assertEqual(result["mutants_killed"], result["mutants_evaluated"])
        # `spec` never writes report files; `check --no-report` likewise leaves
        # existing report.json/report.md untouched (guard against doc-number
        # pollution and accidental overwrite).
        existing_json = self.design / "report.json"
        existing_md = self.design / "report.md"
        existing_json.write_text('{"sentinel": true}\n', encoding="utf-8")
        existing_md.write_text("sentinel report\n", encoding="utf-8")
        self.spec("--assume-template", "bounded_response(req_i, ready_i, 1)")
        self.assertEqual(existing_json.read_text(encoding="utf-8"),
                         '{"sentinel": true}\n')
        self.assertEqual(existing_md.read_text(encoding="utf-8"),
                         "sentinel report\n")
        cfg = load_config(self.cfg_path)
        temp_cfg = replace(cfg, example_dir=self.design)
        args = SimpleNamespace(
            config=str(self.cfg_path), json=True, no_write=True,
            no_report=True, skip_crosscheck=False, audit_backend=None,
            lean_timeout=None, audit_jobs=None)
        with mock.patch.object(cli_mod, "_load", return_value=temp_cfg), \
             mock.patch.object(ir_mod, "inventory",
                               return_value={"pass": True, "cells": 1}), \
             mock.patch.object(cli_mod, "_run_gen",
                               return_value={"ok": True, "pass": True,
                                             "checks": 1}), \
             mock.patch.object(crosscheck_mod, "run",
                               return_value={"pass": True, "checks": 1}), \
             mock.patch.object(audit_mod, "run",
                               return_value={"pass": True, "ok": True,
                                             "checks": 1}), \
             mock.patch.object(xcheck_mod, "run",
                               return_value={"pass": True, "checks": 1}), \
             mock.patch("sys.stdout", io.StringIO()), \
             mock.patch("sys.stderr", io.StringIO()):
            code = cli_mod.cmd_check(args)
        self.assertEqual(code, 0)
        self.assertEqual(existing_json.read_text(encoding="utf-8"),
                         '{"sentinel": true}\n')
        self.assertEqual(existing_md.read_text(encoding="utf-8"),
                         "sentinel report\n")

    def test_registry_lists_documented_templates(self):
        self.assertEqual(sva_templates.available_template_names(),
                         ("bounded_response", "fault_recovery_bounded",
                          "stall_stable"))
        for name in ("eventually_response", "fair_ready", "stall_fair"):
            self.assertTrue(sva_templates.is_liveness_template(name))


if __name__ == "__main__":
    unittest.main()
