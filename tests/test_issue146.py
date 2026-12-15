"""issue #146: pin the measured ``#print axioms`` evidence for PrimFifoSyncPartial.

The checked-in partial-proof evidence previously recorded only
``["propext", "Quot.sound"]`` while the pinned Lean 4.36.0 toolchain actually
reports three axioms (including ``Classical.choice``).  These tests pin the
corrected JSON values and the committed measured output in ``axioms.txt``.
No Lean binary is needed by default; an opt-in re-execution test runs only
when ``RTLLINK_LEAN_EVIDENCE_E2E=1`` is set (it takes about 4-5 minutes and
therefore stays out of the default CI path).  No CLI command is invoked here,
so ``examples/prim_fifo_sync/report.json`` is never written.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue146 -v
"""

from __future__ import annotations

import hashlib
import json
import os
import subprocess
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EVIDENCE_DIR = ROOT / "examples" / "prim_fifo_sync" / "evidence" / "lean"
EVIDENCE = EVIDENCE_DIR / "independent_partial.json"
PROOF = EVIDENCE_DIR / "PrimFifoSyncPartial.lean"
AXIOMS_TXT = EVIDENCE_DIR / "axioms.txt"

PROOF_SHA = "96a963eacd4a98c46cff7a5b9d2cf34e347335c97040547630d1184e5f84b287"
AXIOMS_TXT_SHA = "72042f82b5ae8817a1fcf167332efeded35ba8a3de9e4ee5f933cf2235810080"
MEASURED_AXIOMS = ["propext", "Classical.choice", "Quot.sound"]
THEOREM = "primfifo_step_eq_case"
QUALIFIED_THEOREM = (
    "'RTLLink.Spec.Gen.PrimFifoSyncPartialEquiv.primfifo_step_eq_case'"
)
EXACT_STDOUT = (
    f"{QUALIFIED_THEOREM} depends on axioms: [propext,\n"
    " Classical.choice,\n"
    " Quot.sound]\n"
)


def sha256(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


class MeasuredAxiomsEvidenceTests(unittest.TestCase):
    def test_json_axioms_observed_matches_measured_three_axioms(self):
        doc = json.loads(EVIDENCE.read_text(encoding="utf-8"))
        proof = doc["proof"]
        self.assertEqual(proof["axioms_observed"], MEASURED_AXIOMS)
        self.assertEqual(proof["axiom_whitelist"], MEASURED_AXIOMS)
        self.assertIn("Classical.choice", proof["axioms_observed"])
        self.assertTrue(set(proof["axioms_observed"]) <=
                        set(proof["axiom_whitelist"]))
        self.assertEqual([a for a in proof["axioms_observed"]
                          if a not in proof["axiom_whitelist"]], [])
        self.assertIs(proof["no_new_axiom"], True)
        self.assertIs(proof["kernel_checked"], True)
        self.assertIs(proof["native_decide"], False)
        # The partial proof was regenerated against the #145 native models.
        self.assertEqual(proof["sha256"], PROOF_SHA)
        self.assertEqual(sha256(PROOF), PROOF_SHA)

    def test_axioms_txt_is_pinned_and_contains_exact_measured_output(self):
        self.assertTrue(AXIOMS_TXT.is_file())
        self.assertEqual(sha256(AXIOMS_TXT), AXIOMS_TXT_SHA)
        text = AXIOMS_TXT.read_text(encoding="utf-8")
        self.assertIn(EXACT_STDOUT, text)
        self.assertIn("[propext, Classical.choice, Quot.sound]", text)
        self.assertIn(THEOREM, text)
        self.assertIn("leanprover/lean4:v4.36.0", text)
        self.assertIn(
            "lake env lean "
            "examples/prim_fifo_sync/evidence/lean/PrimFifoSyncPartial.lean",
            text,
        )
        self.assertIn(PROOF_SHA, text)
        self.assertIn("PrimFifoSyncEquiv.primfifo_step_eq", text)
        self.assertNotIn("sorryAx", text.replace("no sorryAx", ""))
        self.assertNotIn("native_decide certificate", text)

    @unittest.skipUnless(
        os.environ.get("RTLLINK_LEAN_EVIDENCE_E2E") == "1",
        "opt-in Lean re-execution (~5 min); set RTLLINK_LEAN_EVIDENCE_E2E=1",
    )
    def test_lean_reexecution_reports_three_axioms_opt_in(self):
        env = dict(os.environ)
        elan = str(Path.home() / ".elan" / "bin")
        if elan not in env.get("PATH", ""):
            env["PATH"] = f"{elan}:{env.get('PATH', '')}"
        env["LAKE_JOBS"] = "1"
        result = subprocess.run(
            ["lake", "env", "lean", str(PROOF)],
            cwd=ROOT, env=env, capture_output=True, text=True, timeout=600,
        )
        self.assertEqual(result.returncode, 0,
                         result.stdout + result.stderr)
        normalized = " ".join(result.stdout.split())
        self.assertIn(
            f"{QUALIFIED_THEOREM} depends on axioms: "
            "[propext, Classical.choice, Quot.sound]",
            normalized,
        )


if __name__ == "__main__":
    unittest.main()
