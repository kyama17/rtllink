"""issue #87: contract worksheet in ``init`` and actionable signoff hints.

The init scaffold now declares signoff steps / skips / independent mutants and
non-claims as TODOs, and the README stage table continues through signoff.
FAIL hints are display-only: reasons, exit codes and digests stay unchanged.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue87 -v
"""

from __future__ import annotations

import copy
import io
import json
import shutil
import sys
import tempfile
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
EXAMPLE = ROOT / "examples" / "prim_fifo_sync"
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import audit as audit_mod          # noqa: E402
from rtllink import cli as cli_mod              # noqa: E402
from rtllink import signoff as signoff_mod      # noqa: E402
from tests.test_signoff import fixture_report   # noqa: E402


def run_cli(argv: list[str], stdin: str = "") -> tuple[int, str, str]:
    out, err = io.StringIO(), io.StringIO()
    fake_stdin = io.TextIOWrapper(io.BytesIO(stdin.encode("utf-8")))
    with mock.patch("sys.stdout", out), mock.patch("sys.stderr", err), \
            mock.patch("sys.stdin", fake_stdin):
        code = cli_mod.main(argv)
    return code, out.getvalue(), err.getvalue()


def _strip_issue145_gate(contract_path: Path) -> None:
    if not contract_path.is_file():
        return
    contract = json.loads(contract_path.read_text(encoding="utf-8"))
    for key in list(contract.get("signoff", {})):
        if key.startswith("lean_equivalence_"):
            del contract["signoff"][key]
    contract_path.write_text(json.dumps(contract, indent=2) + "\n",
                             encoding="utf-8")


class InitTemplateTests(unittest.TestCase):
    def test_init_contract_declares_the_signoff_worksheet(self):
        tmp = Path(tempfile.mkdtemp(prefix="rtllink-issue87-"))
        self.addCleanup(shutil.rmtree, tmp, ignore_errors=True)
        target = tmp / "sat_cnt"
        code, out, err = run_cli(["init", str(target), "--top", "sat_cnt"])
        self.assertEqual((code, err), (0, ""), err)

        contract = json.loads((target / "contract.json").read_text(encoding="utf-8"))
        self.assertEqual(audit_mod.lint_contract(target / "contract.json"), [])
        declared = contract["signoff"]
        self.assertEqual(declared["required_steps"],
                         ["inventory", "gen", "crosscheck", "audit"])
        self.assertEqual(declared["required_independent_mutants"], 1)
        self.assertEqual([item["step"] for item in declared["skipped_steps"]],
                         ["xcheck"])
        self.assertEqual(declared["skipped_steps"][0]["status"], "SKIP")
        self.assertTrue(declared["skipped_steps"][0]["reason"].startswith("TODO"))
        self.assertEqual(len(contract["non_claims"]), 1)
        self.assertTrue(contract["non_claims"][0].startswith("TODO"))

    def test_existing_contract_is_never_overwritten(self):
        tmp = Path(tempfile.mkdtemp(prefix="rtllink-issue87-"))
        self.addCleanup(shutil.rmtree, tmp, ignore_errors=True)
        target = tmp / "sat_cnt"
        run_cli(["init", str(target)])
        path = target / "contract.json"
        path.write_text('{"user": true}\n', encoding="utf-8")
        code, out, err = run_cli(["init", str(target), "--force"])
        self.assertEqual(code, 0)
        self.assertIn("kept existing", out)
        self.assertEqual(path.read_text(encoding="utf-8"), '{"user": true}\n')


class GateHintTests(unittest.TestCase):
    def test_hints_name_the_required_keys_and_files(self):
        reasons = ["mutants_independent_missing", "non_claims_empty",
                   "undeclared_skip:xcheck", "required_step_missing:audit",
                   "bv_decide_not_allowed", "unknown_reason"]
        hints = signoff_mod.gate_hints(reasons)
        joined = "\n".join(hints)
        self.assertIn("contract.json", joined)
        self.assertIn("signoff.required_independent_mutants", joined)
        self.assertIn("indep_*.lean", joined)
        self.assertIn("non_claims[]", joined)
        self.assertIn("signoff.skipped_steps[]", joined)
        self.assertIn("signoff.required_steps[]", joined)
        self.assertIn("[lean] backend", joined)
        self.assertEqual(len(hints), 5)
        self.assertEqual(signoff_mod.gate_hints([]), [])
        self.assertEqual(signoff_mod.gate_hints(None), [])

    def test_config_reason_gets_an_inputs_root_hint(self):
        hints = signoff_mod.gate_hints(["config:input_hash_mismatch"])
        self.assertIn("[signoff] inputs_root", hints[0])

    def test_placeholder_reasons_get_actionable_hints(self):
        hints = signoff_mod.gate_hints(
            ["non_claims_placeholder", "skip_reason_placeholder:xcheck"])
        joined = "\n".join(hints)
        self.assertIn("non_claims[]", joined)
        self.assertIn("signoff.skipped_steps[]", joined)
        self.assertIn("TODO", joined)


class SignoffCliHintTests(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="rtllink-issue87-signoff-"))
        self.addCleanup(shutil.rmtree, self.tmp, ignore_errors=True)
        self.design = self.tmp / "sat_cnt"
        self.design.mkdir()
        (self.design / "data").mkdir()
        shutil.copy2(EXAMPLE / "data" / "prim_fifo_d2_w8.json",
                     self.design / "data" / "prim_fifo_d2_w8.json")
        for name in ("rtl", "shims"):
            shutil.copytree(EXAMPLE / name, self.design / name)
        text = (EXAMPLE / "design.toml").read_text(encoding="utf-8")
        self.config = self.design / "design.toml"
        self.config.write_text(text, encoding="utf-8")
        # A fresh contract with the typical stage-9 gaps: no non-claims, no
        # declared xcheck SKIP and more independent mutants than provided.
        contract = {
            "task_id": "issue87_fixture",
            "title": "Signoff hints fixture",
            "nl_spec": "A fixture that leaves the signoff worksheet unfinished "
                       "so the gate reports the three common contract gaps.",
            "formal": {"statement": "theorem fixture : 1 = 1"},
            "acceptance": {"build": True},
            "budget": {"max_rounds": 1},
            "signoff": {
                "required_steps": ["inventory", "gen", "crosscheck", "audit"],
                "required_independent_mutants": 3,
            },
        }
        (self.design / "contract.json").write_text(
            json.dumps(contract, indent=2) + "\n", encoding="utf-8")
        self.cfg = cli_mod._load(self.config)
        self.report = fixture_report(self.cfg)
        self.raw = signoff_mod.canonical(self.report) + "\n"
        signoff_mod._git_info.cache_clear()
        signoff_mod._lean_info.cache_clear()
        signoff_mod._mathlib_info.cache_clear()

    def test_json_hints_are_display_only_and_exit_stays_a_gate_fail(self):
        code, out, err = run_cli(
            ["signoff", str(self.config), "--from", "-", "--gate", "--json"],
            self.raw)
        self.assertEqual(code, 1)
        payload = json.loads(out)  # still exactly one JSON object
        reasons = payload["assessment"]["reasons"]
        for reason in ("mutants_independent_missing", "non_claims_empty",
                       "undeclared_skip:xcheck"):
            self.assertIn(reason, reasons)
        self.assertNotIn("hints", payload["assessment"])
        joined = "\n".join(payload["hints"])
        self.assertIn("indep_*.lean", joined)
        self.assertIn("non_claims[]", joined)
        self.assertIn("signoff.skipped_steps[]", joined)
        # The manifest on disk and its digest are untouched by display hints.
        disk = json.loads((self.design / "signoff.json").read_text(encoding="utf-8"))
        self.assertEqual(disk["digest"], payload["digest"])
        self.assertNotIn("hints", disk)

    def test_human_output_prints_hint_lines(self):
        code, out, err = run_cli(
            ["signoff", str(self.config), "--from", "-", "--gate"], self.raw)
        self.assertEqual(code, 1)
        self.assertIn("  hint: ", out)
        self.assertIn("indep_*.lean", out)
        self.assertIn("non_claims[]", out)

    def test_verify_signoff_json_carries_hints_without_changing_assessment(self):
        run_cli(["signoff", str(self.config), "--from", "-", "--gate"], self.raw)
        path = self.design / "signoff.json"
        code, out, err = run_cli(["verify-signoff", str(path), "--json"])
        self.assertEqual(code, 1)
        payload = json.loads(out)
        self.assertTrue(payload["hints"])
        self.assertIn("non_claims[]", "\n".join(payload["hints"]))
        self.assertNotIn("hints", payload["assessment"])


class StageTableTests(unittest.TestCase):
    def test_readme_documents_stages_eight_to_ten(self):
        text = (ROOT / "README.md").read_text(encoding="utf-8")
        for fragment in ("| 8 | `audit --auto-mutants design.toml`",
                         "| 9 | edit `contract.json`",
                         "| 10 | `check --json --no-report",
                         "indep_*.lean", "[signoff] inputs_root"):
            self.assertIn(fragment, text)


class PlaceholderTests(unittest.TestCase):
    """Issue #87 review: a scaffold TODO is not a filled-in non-goal / skip."""

    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="rtllink-issue87-todo-"))
        self.addCleanup(shutil.rmtree, self.tmp, ignore_errors=True)
        self.design = self.tmp / "sat_cnt"
        self.design.mkdir()
        (self.design / "data").mkdir()
        shutil.copy2(EXAMPLE / "data" / "prim_fifo_d2_w8.json",
                     self.design / "data" / "prim_fifo_d2_w8.json")
        for name in ("rtl", "shims"):
            shutil.copytree(EXAMPLE / name, self.design / name)
        shutil.copy2(EXAMPLE / "design.toml", self.design / "design.toml")
        _strip_issue145_gate(self.design / "contract.json")
        scaffold = self.tmp / "scaffold"
        code, out, err = run_cli(["init", str(scaffold)])
        self.assertEqual((code, err), (0, ""), err)
        shutil.copy2(scaffold / "contract.json", self.design / "contract.json")
        self.cfg = cli_mod._load(self.design / "design.toml")
        self.report = fixture_report(self.cfg)
        signoff_mod._git_info.cache_clear()

    def test_todo_contract_cannot_pass_with_only_an_independent_mutant(self):
        raw = signoff_mod.canonical(self.report)
        manifest = signoff_mod.build_manifest(
            self.cfg, self.report,
            report_sha256=signoff_mod.bytes_sha256(raw.encode("utf-8")))
        reasons = manifest["assessment"]["reasons"]
        self.assertIn("non_claims_empty", reasons)
        self.assertIn("skip_reason_placeholder:xcheck", reasons)
        self.assertNotIn("mutants_independent_missing", reasons)
        self.assertEqual(reasons,
                         signoff_mod.evaluate_gate(manifest["body"])["reasons"])

        (self.design / "report.json").write_text(raw, encoding="utf-8")
        (self.design / "signoff.json").write_text(
            json.dumps(manifest, indent=2) + "\n", encoding="utf-8")
        verified = signoff_mod.verify(self.design / "signoff.json")
        self.assertIn("non_claims_empty", verified["reasons"])
        self.assertIn("skip_reason_placeholder:xcheck", verified["reasons"])

    def test_bundled_contracts_have_no_todo_placeholders(self):
        for name in ("prim_fifo_sync", "prim_fifo_async", "prim_arbiter_ppc",
                     "prim_arbiter_wide", "skid_buffer_x"):
            with self.subTest(example=name):
                contract = json.loads(
                    (ROOT / "examples" / name / "contract.json").read_text())
                claims = contract.get("non_claims") or []
                self.assertFalse(any(isinstance(item, str)
                                     and item.strip().lower().startswith("todo:")
                                     for item in claims))
                for entry in (contract.get("signoff") or {}).get("skipped_steps") or []:
                    self.assertFalse(str(entry.get("reason", "")).strip().lower()
                                     .startswith("todo:"))


if __name__ == "__main__":
    unittest.main()
