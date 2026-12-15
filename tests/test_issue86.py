"""issue #86: ``spec --sva`` must keep design.toml's backend in sync.

The generated Spec.lean uses bv_decide, so an ``init`` default of
``backend = "decide"`` makes the audit axiom scan FAIL.  ``spec`` now updates
the config surgically (or warns with --no-update-config / no --config), while
the generated manifest digest and the CLI exit contract stay unchanged.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue86 -v
"""

from __future__ import annotations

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

from rtllink import cli as cli_mod              # noqa: E402
from rtllink import signoff as signoff_mod      # noqa: E402

SVA = """// issue #86 fixture
module demo;
  cover property (req_i);
  assert property (req_i |-> ready_i);
endmodule
"""
BAD_SVA = "module bad; assert property ($past(req_i, 3) |-> ready_i); endmodule\n"


def run_cli(*argv: str) -> tuple[int, str, str]:
    out, err = io.StringIO(), io.StringIO()
    with mock.patch("sys.stdout", out), mock.patch("sys.stderr", err):
        code = cli_mod.main(list(argv))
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


class BackendSyncTests(unittest.TestCase):
    def setUp(self):
        self.tmp = Path(tempfile.mkdtemp(prefix="rtllink-issue86-"))
        self.addCleanup(shutil.rmtree, self.tmp, ignore_errors=True)
        self.design = self.tmp / "sat_cnt"
        self.design.mkdir()
        (self.design / "data").mkdir()
        shutil.copy2(EXAMPLE / "data" / "prim_fifo_d2_w8.json",
                     self.design / "data" / "prim_fifo_d2_w8.json")
        shutil.copy2(EXAMPLE / "contract.json", self.design / "contract.json")
        _strip_issue145_gate(self.design / "contract.json")
        text = (EXAMPLE / "design.toml").read_text(encoding="utf-8")
        text = text.replace(
            'model = "../../lean/RTLLink/Spec/Gen/PrimFifoD2.lean"',
            'model = "Spec.lean"')
        self.config = self.design / "design.toml"
        self.config.write_text(text, encoding="utf-8")
        self.original = text
        self.sva = self.design / "spec.sva"
        self.sva.write_text(SVA, encoding="utf-8")

    def backend(self) -> str | None:
        for line in self.config.read_text(encoding="utf-8").splitlines():
            if line.strip().startswith("backend"):
                return line.split("=", 1)[1].strip().strip('"')
        return None

    def test_spec_auto_updates_backend_after_successful_generation(self):
        code, out, err = run_cli("spec", "--sva", str(self.sva),
                                 "--config", str(self.config))
        self.assertEqual((code, err), (0, ""), err)
        self.assertIn("spec:", out)
        self.assertEqual(self.backend(), "bv_decide")
        self.assertEqual(cli_mod._load(self.config).backend, "bv_decide")
        self.assertTrue((self.design / "Spec.lean").is_file())
        self.assertIn("bv_decide", (self.design / "Spec.lean").read_text())

    def test_no_update_config_leaves_config_and_warns(self):
        code, out, err = run_cli("spec", "--sva", str(self.sva),
                                 "--config", str(self.config),
                                 "--no-update-config")
        self.assertEqual(code, 0)
        self.assertEqual(self.config.read_text(encoding="utf-8"), self.original)
        self.assertIn("warning:", err)
        self.assertIn('backend = "bv_decide"', err)
        self.assertTrue((self.design / "Spec.lean").is_file())

    def test_without_config_the_warning_is_still_emitted(self):
        out_dir = self.tmp / "standalone"
        code, out, err = run_cli("spec", "--sva", str(self.sva),
                                 "--out", str(out_dir), "--json")
        self.assertEqual(code, 0)
        payload = json.loads(out)
        self.assertTrue(any("bv_decide" in item for item in payload["warnings"]))
        self.assertIn("warning:", err)
        self.assertEqual(self.config.read_text(encoding="utf-8"), self.original)
        self.assertTrue((out_dir / "Spec.lean").is_file())

    def test_json_stays_one_object_and_manifest_digest_is_unchanged(self):
        code, out, err = run_cli("spec", "--sva", str(self.sva),
                                 "--config", str(self.config), "--json")
        self.assertEqual((code, err), (0, ""), err)
        payload = json.loads(out)  # no extra stdout
        self.assertEqual(payload["kind"], "rtllink.sva-spec")
        self.assertEqual(payload["warnings"], [])
        record = json.loads((self.design / "audit" / "sva.json").read_text())
        self.assertEqual(record["sha256"], signoff_mod.canonical_hash(
            {key: value for key, value in record.items() if key != "sha256"}))

        # Restore the init default: the first run above updated the config.
        self.config.write_text(self.original, encoding="utf-8")
        code, out, err = run_cli("spec", "--sva", str(self.sva),
                                 "--config", str(self.config), "--json",
                                 "--no-update-config")
        self.assertEqual(code, 0)
        payload = json.loads(out)
        self.assertTrue(any("bv_decide" in item for item in payload["warnings"]))

    def test_already_bv_decide_is_a_byte_identical_noop(self):
        patched = self.original.replace('backend = "decide"',
                                        'backend = "bv_decide"')
        self.config.write_text(patched, encoding="utf-8")
        code, out, err = run_cli("spec", "--sva", str(self.sva),
                                 "--config", str(self.config))
        self.assertEqual((code, err), (0, ""), err)
        self.assertEqual(self.config.read_text(encoding="utf-8"), patched)

    def test_invalid_sva_never_rewrites_the_config(self):
        bad = self.design / "bad.sva"
        bad.write_text(BAD_SVA, encoding="utf-8")
        code, out, err = run_cli("spec", "--sva", str(bad),
                                 "--config", str(self.config))
        self.assertEqual(code, 2)
        self.assertEqual(out, "")
        self.assertIn("outside the subset", err)
        self.assertEqual(self.config.read_text(encoding="utf-8"), self.original)


if __name__ == "__main__":
    unittest.main()
