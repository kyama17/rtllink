"""issue #130 stages 3+4: honest blocker record for prim_fifo_sync.

This example is deliberately NOT graduated.  The tests below pin the one real
image that does come out of byte-unmodified OpenTitan RTL (read_slang) and fix
the three independently verified reasons the "two unmodified images + generic
emitter + kernel decide" plan stops.  No Lean is run; a Yosys binary is only
needed to re-run ``scripts/build-prim-fifo-sync-independent.sh``, not here.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue130_grad -v
"""

from __future__ import annotations

import collections
import json
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import cell_semantics                # noqa: E402
from rtllink.emit_generic import GenericImage      # noqa: E402
from rtllink.emit_lean import Refusal              # noqa: E402

EXAMPLE = ROOT / "examples" / "prim_fifo_sync"
UPSTREAM = ROOT / "external" / "opentitan" / "upstream" / "hw" / "ip" / "prim" / "rtl"
SLANG_IMAGE = EXAMPLE / "data" / "prim_fifo_sync_slang_unmodified.json"
FROZEN_IMAGE = EXAMPLE / "data" / "prim_fifo_d2_w8.json"
YOSYS_LOG = EXAMPLE / "evidence" / "independent" / "read_verilog_unmodified.log"
SLANG_LOG = EXAMPLE / "evidence" / "independent" / "read_slang.log"
SCRIPT = ROOT / "scripts" / "build-prim-fifo-sync-independent.sh"

SHA_SLANG = "3329472a20db4574a1b48e34fe8484b8b73d9ad4aab973fb97f09936a7ec9cea"
SHA_FROZEN = "7be1fd1f3ab16d52ac13b35cd8a83d20008d99c84f945019eda8b2f3e3da74b6"
UNSUPPORTED = ("$aldff", "$bwmux", "$bmux", "$demux")


def sha256(path: Path) -> str:
    import hashlib
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Issue130GradBlockerTests(unittest.TestCase):
    def test_real_slang_image_from_unmodified_rtl_is_pinned(self):
        self.assertEqual(sha256(SLANG_IMAGE), SHA_SLANG)
        self.assertTrue(SLANG_IMAGE.is_file())
        cells = json.loads(SLANG_IMAGE.read_text(encoding="utf-8"))
        census = collections.Counter(
            cell["type"] for cell in cells["modules"]["prim_fifo_sync"]["cells"].values())
        self.assertEqual(sum(census.values()), 53)
        # The frozen adapted-netlist image stays byte-identical and distinct.
        self.assertEqual(sha256(FROZEN_IMAGE), SHA_FROZEN)
        self.assertNotEqual(sha256(SLANG_IMAGE), sha256(FROZEN_IMAGE))

    def test_sources_are_byte_unmodified_and_script_never_patches(self):
        # The checked-in example RTL is the unmodified upstream blob; the only
        # shim is used by the frozen flow, never by the independent build.
        for name in ("prim_fifo_sync.sv", "prim_fifo_sync_cnt.sv"):
            self.assertEqual((EXAMPLE / "rtl" / name).read_bytes(),
                             (UPSTREAM / name).read_bytes(), name)
        upstream_pkg = (UPSTREAM / "prim_util_pkg.sv").read_text(encoding="utf-8")
        self.assertIn("return result;", upstream_pkg)
        self.assertIn("return (value == 1) ? 1 : $clog2(value);", upstream_pkg)
        script = SCRIPT.read_text(encoding="utf-8")
        self.assertNotIn("patch -p1", script)
        self.assertNotIn("external/opentitan/shim", script)
        self.assertNotIn("shims/prim_util_pkg.sv", script)
        self.assertIn("setundef -zero", script)
        self.assertIn("-D SYNTHESIS", script)

    def test_blocker_one_yosys_verilog_frontend_rejects_return(self):
        text = YOSYS_LOG.read_text(encoding="utf-8")
        self.assertIn("prim_util_pkg.sv:37", text)
        self.assertIn("syntax error, unexpected TOK_ID", text)
        self.assertIn("read_verilog", text)
        slang = SLANG_LOG.read_text(encoding="utf-8")
        self.assertIn("read_slang", slang)
        self.assertNotIn("ERROR:", slang)

    def test_blocker_two_resolved_by_issue_135_emitter_accepts_unmodified_cells(self):
        # Issue #135 resolved this blocker: the four cells are now declared in
        # the single source and the 53-cell unmodified slang image lowers.
        # Stage 3+4 is still NOT graduated (blockers 1 and 3 remain).
        census = collections.Counter(
            cell["type"] for cell in
            json.loads(SLANG_IMAGE.read_text(encoding="utf-8"))
            ["modules"]["prim_fifo_sync"]["cells"].values())
        for ctype in UNSUPPORTED:
            self.assertIn(ctype, census)
            self.assertIn(ctype, cell_semantics.ACCEPTED_CELLS)
        im = GenericImage(SLANG_IMAGE, module="prim_fifo_sync")
        self.assertEqual(sum(im.census.values()), 53)

    def test_blocker_three_resolved_by_issue_145_full_proof_evidence(self):
        contract = json.loads((EXAMPLE / "contract.json").read_text(encoding="utf-8"))
        gates = contract.get("signoff", {})
        self.assertIs(gates.get("lean_equivalence_required"), True)
        self.assertIs(
            gates.get("lean_equivalence_independent_image_required"), True)
        evidence = EXAMPLE / "evidence" / "lean" / "independent.json"
        self.assertTrue(evidence.is_file())
        doc = json.loads(evidence.read_text(encoding="utf-8"))
        self.assertEqual(doc["proof_kind"], "independent-image")
        self.assertTrue(doc["kernel_checked"])
        config = (EXAMPLE / "design.toml").read_text(encoding="utf-8")
        self.assertIn('emitter = "fifo_d2"', config)
        self.assertIn("data/prim_fifo_d2_w8.json", config)

    def test_docs_record_graduation_with_non_claims(self):
        for rel in ("docs/SIGNOFF.md", "README.md", "docs/index.md"):
            text = (ROOT / rel).read_text(encoding="utf-8")
            self.assertIn("prim_fifo_sync", text)
            self.assertIn("stage 3+4", text, rel)
            self.assertIn("independent-image", text, rel)
            self.assertIn("flow-level", text.lower(), rel)


if __name__ == "__main__":
    unittest.main()
