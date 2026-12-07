"""Issue #2 §4 / issue #3: opt-in hybrid crosscheck (no Lean needed).

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_hybrid -v
"""

from __future__ import annotations

import io
import itertools
import json
import os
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

from rtllink import audit as audit_mod            # noqa: E402
from rtllink import cli as cli_mod                # noqa: E402
from rtllink import config as config_mod          # noqa: E402
from rtllink import crosscheck as cc              # noqa: E402
from rtllink import ir as ir_mod                  # noqa: E402
from rtllink import report as report_mod          # noqa: E402
from rtllink import xcheck as xcheck_mod          # noqa: E402

WIDE = ROOT / "examples" / "prim_arbiter_wide"
FIFO = ROOT / "examples" / "prim_fifo_sync"
WIDE_CFG = {"repo_root": ROOT, "example_dir": WIDE, "target": "prim_arbiter_wide"}
FIFO_CFG = {
    "repo_root": ROOT, "example_dir": FIFO, "target": "prim_fifo_sync",
    "netlist": FIFO / "data" / "prim_fifo_d2_w8.json",
}
ARB_CFG = {
    "repo_root": ROOT, "target": "prim_arbiter_ppc",
    "netlist": ROOT / "examples" / "prim_arbiter_ppc" / "data"
               / "prim_arbiter_ppc_n4_edp0.json",
}
SEQUENTIAL = {"RTLLINK_CROSSCHECK_JOBS": "1"}


def _sandbox(base: Path, *, crosscheck_lines: str = "",
             replace: tuple[tuple[str, str], ...] = ()):
    """A temporary design with copied pinned data, never touching examples/."""
    tmp = tempfile.TemporaryDirectory(prefix="rtllink-hybrid-")
    target = Path(tmp.name)
    shutil.copytree(base / "data", target / "data")
    text = (base / "design.toml").read_text(encoding="utf-8")
    for old, new in replace:
        text = text.replace(old, new)
    if crosscheck_lines:
        text = text.replace("[crosscheck]\n",
                            "[crosscheck]\n" + crosscheck_lines, 1)
    (target / "design.toml").write_text(text, encoding="utf-8")
    return tmp, target / "design.toml"


class ConfigTests(unittest.TestCase):
    def test_default_examples_stay_exhaustive(self):
        for path in sorted((ROOT / "examples").glob("*/design.toml")):
            with self.subTest(example=path.parent.name):
                cfg = config_mod.load_config(path)
                self.assertIsNone(cfg.exhaustive_limit)
                self.assertIn("exhaustive_limit", cfg.module_dict())
                self.assertIsNone(cfg.module_dict()["exhaustive_limit"])
                self.assertEqual(cfg.warnings, ())

    def test_limit_is_parsed_and_passed_through(self):
        tmp, design = _sandbox(FIFO, crosscheck_lines="exhaustive_limit = 128\n")
        with tmp:
            cfg = config_mod.load_config(design)
            self.assertEqual(cfg.exhaustive_limit, 128)
            self.assertEqual(cfg.module_dict()["exhaustive_limit"], 128)

    def test_invalid_limit_is_a_config_error(self):
        for value in ("0", "-1", "true"):
            with self.subTest(value=value):
                tmp, design = _sandbox(
                    FIFO, crosscheck_lines=f"exhaustive_limit = {value}\n")
                with tmp, self.assertRaises(config_mod.ConfigError):
                    config_mod.load_config(design)

    def test_vectors_seed_warnings_only_without_a_limit(self):
        changed = (("vectors = 2000", "vectors = 10"), ("seed = 1", "seed = 7"))
        tmp, design = _sandbox(FIFO, replace=changed)
        with tmp:
            warnings = config_mod.load_config(design).warnings
            self.assertEqual(len(warnings), 2)
            self.assertTrue(all("in exhaustive mode" in w for w in warnings))
        tmp2, design2 = _sandbox(
            FIFO, crosscheck_lines="exhaustive_limit = 64\n", replace=changed)
        with tmp2:
            self.assertEqual(config_mod.load_config(design2).warnings, ())


class SelectionTests(unittest.TestCase):
    def test_exhaustive_path_keeps_product_order_and_has_no_meta(self):
        dims = [[0, 1, 2], [False, True]]
        vectors, meta = cc.vector_selection(dims, exhaustive_limit=None)
        self.assertIsNone(meta)
        self.assertEqual(list(vectors), list(itertools.product(*dims)))
        vectors, meta = cc.vector_selection(dims, exhaustive_limit=6)
        self.assertIsNone(meta)
        self.assertEqual(list(vectors), list(itertools.product(*dims)))

    def test_lcg_sequence_is_pinned(self):
        want = []
        x = 1
        for _ in range(6):
            x = (1103515245 * x + 12345) & 0xFFFFFFFF
            want.append(x)
        self.assertEqual(list(itertools.islice(cc._lcg(1), 6)), want)
        self.assertNotEqual(list(itertools.islice(cc._lcg(2), 6)), want)

    def test_hybrid_uses_vectors_seed_and_reports_meta(self):
        dims = [list(range(64)), [False, True]]
        a, ma = cc.vector_selection(dims, exhaustive_limit=1, vectors=8, seed=1)
        b, mb = cc.vector_selection(dims, exhaustive_limit=1, vectors=8, seed=2)
        self.assertEqual(set(ma), set(cc.HYBRID_META_KEYS))
        self.assertEqual((ma["mode"], ma["space"], ma["exhaustive_limit"],
                          ma["vectors"], ma["seed"], ma["exhaustive"]),
                         ("hybrid", 128, 1, 8, 1, False))
        self.assertEqual((mb["space"], mb["vectors"], mb["seed"]), (128, 8, 2))
        self.assertEqual(ma["boundary_count"], mb["boundary_count"])
        self.assertGreater(ma["boundary_count"], 0)
        self.assertGreater(len(list(a)), ma["boundary_count"])
        self.assertNotEqual(list(a), list(b))
        # Draw count vs. actually selected vectors (PR #38 review item 1).
        self.assertEqual(len(a), ma["selected"])
        self.assertEqual(ma["selected"],
                         ma["boundary_count"] + ma["random_selected"])
        self.assertLessEqual(ma["random_selected"], ma["vectors"])
        self.assertEqual(mb["selected"],
                         mb["boundary_count"] + mb["random_selected"])

    def test_boundary_values_include_frozen_witnesses(self):
        masks = cc._wide_reachable(4) + [1, 3]
        witnesses = [(0, 3, True), (1, 1, False), (0, 8, True),
                     (0, 1, True)]
        vectors, meta = cc.vector_selection(
            [masks, list(range(16)), [False, True]],
            exhaustive_limit=1, vectors=0, seed=1, witnesses=witnesses,
        )
        selected = list(vectors)
        self.assertEqual(meta["boundary_count"], len(selected))
        for witness in witnesses:
            self.assertIn(witness, selected)
        self.assertIn((masks[-1], 15, True), selected)  # all-ones request
        self.assertIn((masks[0], 1, True), selected)

    def test_vectors_is_draw_count_not_unique_count(self):
        dims = [list(range(64)), [False, True]]
        selected, meta = cc.vector_selection(
            dims, exhaustive_limit=1, vectors=2000, seed=1)
        chosen = list(selected)
        self.assertEqual(meta["vectors"], 2000)
        self.assertEqual(meta["selected"], len(chosen))
        self.assertEqual(meta["selected"],
                         meta["boundary_count"] + meta["random_selected"])
        self.assertLess(meta["random_selected"], 2000)
        self.assertLessEqual(meta["selected"], meta["space"])

    def test_boundary_bit_patterns_are_int_dimensions_only(self):
        ints = cc._boundary_values([0, 1, 2, 3])
        self.assertEqual(ints[:2], [0, 3])
        self.assertIn(1, ints)  # an interior int value gets a bit pattern
        self.assertEqual(cc._boundary_values([False, True]), [False, True])
        opaque = [(0, 0), (0, 1), (2, 0), (3, 3)]
        self.assertEqual(cc._boundary_values(opaque),
                         [opaque[0], opaque[-1], opaque[1]])

    def test_frozen_witnesses_may_extend_beyond_the_declared_domain(self):
        payloads = [0x00, 0x5A, 0xFF]  # 0x3C is outside this domain
        dims = [list(range(4)), list(range(4)), [0, 1], [0, 1],
                [0, 1], payloads]
        witnesses = [(3, 0, 1, 1, 1, 0x3C), (0, 0, 1, 1, 0, 0x3C),
                     (0, 3, 0, 0, 1, 0x00)]
        selected, meta = cc.vector_selection(
            dims, exhaustive_limit=128, vectors=0, seed=1,
            witnesses=witnesses)
        chosen = list(selected)
        for witness in witnesses:
            self.assertIn(witness, chosen)
        self.assertNotIn(0x3C, payloads)
        self.assertEqual((meta["space"], meta["vectors"],
                          meta["random_selected"]), (384, 0, 0))
        self.assertEqual(meta["selected"], len(chosen))
        self.assertEqual(meta["selected"], meta["boundary_count"])
        # An out-of-domain witness can make selected exceed space.
        tiny, tiny_meta = cc.vector_selection(
            [[0, 1], [False, True]], exhaustive_limit=1, vectors=0, seed=1,
            witnesses=[(0, False), (0, True), (1, True), (2, False)])
        self.assertGreater(tiny_meta["selected"], tiny_meta["space"])
        self.assertIn((2, False), list(tiny))


class CrosscheckTests(unittest.TestCase):
    def test_exact_exhaustive_counts_and_no_hybrid_keys(self):
        cases = {
            "prim_fifo_sync": (FIFO_CFG, 3884),
            "prim_arbiter_ppc": (ARB_CFG, 38270),
            "prim_fifo_async": ({"repo_root": ROOT, "target": "prim_fifo_async"}, 598),
            "skid_buffer_x": ({"repo_root": ROOT, "example_dir": ROOT / "examples"
                               / "skid_buffer_x", "target": "skid_buffer_x"}, 7344),
            "prim_arbiter_wide": (WIDE_CFG, 62744),
        }
        for name, (cfg, checks) in cases.items():
            with self.subTest(target=name):
                with mock.patch.dict(os.environ, SEQUENTIAL):
                    result = cc.run(dict(cfg))
                self.assertEqual(result["checks"], checks)
                self.assertTrue(result["pass"])
                self.assertEqual(result["failures"], [])
                for key in cc.HYBRID_META_KEYS:
                    self.assertNotIn(key, result)
                self.assertNotIn("notes", result)
                with mock.patch.dict(os.environ, SEQUENTIAL):
                    with_limit = cc.run(dict(cfg, exhaustive_limit=1 << 14,
                                             vectors=9, seed=3))
                self.assertEqual(with_limit, result)

    def test_hybrid_metadata_on_all_product_targets(self):
        for cfg in (FIFO_CFG, ARB_CFG, WIDE_CFG):
            with self.subTest(target=cfg["target"]), \
                 mock.patch.dict(os.environ, SEQUENTIAL):
                baseline = cc.run(dict(cfg))
                result = cc.run(dict(cfg, exhaustive_limit=64,
                                     vectors=16, seed=7))
            self.assertTrue(result["pass"], result["failures"][:3])
            self.assertEqual(result["failures"], [])
            self.assertEqual(result["mode"], "hybrid")
            self.assertIs(result["exhaustive"], False)
            self.assertEqual(result["exhaustive_limit"], 64)
            self.assertEqual(result["vectors"], 16)
            self.assertEqual(result["seed"], 7)
            self.assertGreater(result["space"], 64)
            self.assertGreater(result["boundary_count"], 0)
            self.assertLess(result["checks"], baseline["checks"])
            self.assertEqual(set(result),
                             set(baseline) | set(cc.HYBRID_META_KEYS) | {"notes"})
            self.assertEqual(result["selected"],
                             result["boundary_count"] + result["random_selected"])
            self.assertLessEqual(result["random_selected"], 16)
            self.assertTrue(any("LCG draws" in note
                                for note in result["notes"]))
            self.assertTrue(any("int dimensions" in note
                                for note in result["notes"]))

    def test_sabotage_still_detected_in_hybrid_mode(self):
        paths = {
            "n4_edp0_dw32": ROOT / "examples" / "prim_arbiter_ppc" / "data"
                            / "prim_arbiter_ppc_n4_edp0.json",
            "n4_edp1_dw8": WIDE / "data" / "prim_arbiter_ppc_n4_edp1_dw8.json",
            "n8_edp0_dw32": WIDE / "data" / "prim_arbiter_ppc_n8_edp0_dw32.json",
        }
        selection = {"exhaustive_limit": 64, "vectors": 8, "seed": 7}
        key = "n4_edp1_dw8"
        clean = cc.Checker("clean", quiet=True)
        meta = cc._wide_run_image(clean, key, paths, selection=selection)
        self.assertEqual(clean.failures, [])
        self.assertEqual(meta["mode"], "hybrid")
        sabotage = cc.Checker("sabotage", quiet=True)
        cc._wide_run_image(sabotage, key, paths, sabotage=True,
                           selection=selection)
        self.assertTrue(sabotage.failures)

    def test_boundary_killing_witnesses_are_still_killing(self):
        path = WIDE / "data" / "prim_arbiter_ppc_n4_edp1_dw8.json"
        key = "n4_edp1_dw8"
        net = cc._WideNet(path, key, cc.Checker("net", quiet=True))
        patterns = [
            (0, 1, True, d) for d in (0, 1, 2, 4, 8, 0xFF)
        ] + [(0, 8, True, 0), (0, 3, True, 1), (1, 1, False, 0),
             (3, 1, True, 0)]
        correct = cc.Checker("correct", quiet=True)
        cc._wide_scalar_chunk(correct, net, key, patterns, False)
        self.assertEqual(correct.failures, [])
        mutant = cc.Checker("mutant", quiet=True)
        cc._wide_scalar_chunk(mutant, net, key, patterns, True)
        self.assertTrue(mutant.failures)

    def test_real_pool_keeps_hybrid_metadata(self):
        with mock.patch.dict(os.environ, {"RTLLINK_CROSSCHECK_JOBS": "4"}):
            result = cc.run(dict(WIDE_CFG, exhaustive_limit=64,
                                 vectors=8, seed=7))
        self.assertTrue(result["pass"], result["failures"][:3])
        self.assertEqual(result["space"], 5632)
        self.assertEqual(result["mode"], "hybrid")


class CliAndReportTests(unittest.TestCase):
    def test_crosscheck_json_is_one_object_with_hybrid_meta(self):
        tmp, design = _sandbox(FIFO,
                               crosscheck_lines=(
                                   "target = \"prim_fifo_sync\"\n"
                                   "exhaustive_limit = 64\n"),
                               replace=(("vectors = 2000", "vectors = 8"),
                                        ("seed = 1", "seed = 7")))
        with tmp:
            out, err = io.StringIO(), io.StringIO()
            with redirect_stdout(out), redirect_stderr(err):
                code = cli_mod.main(["crosscheck", str(design), "--json"])
        self.assertEqual(code, 0, err.getvalue())
        self.assertEqual(err.getvalue(), "")
        payload = json.loads(out.getvalue())  # one JSON object, nothing else
        self.assertTrue(payload["pass"])
        for key in cc.HYBRID_META_KEYS:
            self.assertIn(key, payload)
        self.assertEqual(payload["warnings"], [])
        # Two clarifying notes: draw count vs. selected, and boundary scope.
        self.assertEqual(len(payload["notes"]), 2)
        self.assertEqual(payload["selected"],
                         payload["boundary_count"] + payload["random_selected"])

    def test_check_json_reports_hybrid_step_without_extra_output(self):
        tmp, design = _sandbox(FIFO,
                               crosscheck_lines=(
                                   "target = \"prim_fifo_sync\"\n"
                                   "exhaustive_limit = 64\n"),
                               replace=(("vectors = 2000", "vectors = 8"),
                                        ("seed = 1", "seed = 7")))
        with tmp, ExitStack() as stack:
            stack.enter_context(mock.patch.object(
                ir_mod, "inventory", return_value={"cells": 49}))
            stack.enter_context(mock.patch.object(
                cli_mod, "_run_gen", return_value={"cells": 49}))
            stack.enter_context(mock.patch.object(
                audit_mod, "run", return_value={
                    "status": report_mod.PASS, "pass": True, "ok": True,
                    "message": "audit PASS"}))
            stack.enter_context(mock.patch.object(
                xcheck_mod, "run", return_value={"pass": True, "checks": 1}))
            out, err = io.StringIO(), io.StringIO()
            with redirect_stdout(out), redirect_stderr(err):
                code = cli_mod.main(["check", str(design), "--json",
                                     "--no-write"])
            md = (design.parent / "report.md").read_text(encoding="utf-8")
        self.assertEqual(code, 0, err.getvalue())
        self.assertEqual(err.getvalue(), "")
        report = json.loads(out.getvalue())
        step = next(s for s in report["steps"] if s["name"] == "crosscheck")
        self.assertEqual(step["status"], report_mod.PASS)
        self.assertEqual(step["detail"]["mode"], "hybrid")
        self.assertIs(step["detail"]["exhaustive"], False)
        self.assertEqual(step["detail"]["space"], 384)
        self.assertEqual(step["detail"]["vectors"], 8)
        self.assertEqual(step["detail"]["selected"],
                         step["detail"]["boundary_count"]
                         + step["detail"]["random_selected"])
        self.assertEqual(report["warnings"], [])
        # report.md is rendered from the same step detail: notes + metadata.
        self.assertIn("bv_decide", md)
        self.assertIn("pass=true covers only the selected vectors", md)
        self.assertEqual(len(step["detail"]["notes"]), 3)
        self.assertTrue(any("LCG draws" in note
                            for note in step["detail"]["notes"]))
        self.assertTrue(any("opaque dimensions" in note
                            for note in step["detail"]["notes"]))
        for key in cc.HYBRID_META_KEYS:
            self.assertIn(f"{key}=", md)

    def test_report_md_renders_crosscheck_notes(self):
        note = ("Exhaustiveness rests on the Lean `bv_decide` proof "
                "(SAT + LRAT, kernel-checked); pass=true covers only the "
                "selected vectors (mode=hybrid, space=384, seed=7).")
        with tempfile.TemporaryDirectory(prefix="rtllink-hybrid-report-") as tmp:
            cfg = SimpleNamespace(example_dir=Path(tmp), name="probe",
                                  top="probe", warnings=())
            step = report_mod.StepResult(
                "crosscheck", report_mod.PASS,
                detail={"checks": 541, "notes": [note]}, message="541 checks")
            report_mod.write_report(cfg, [step])
            text = (Path(tmp) / "report.md").read_text(encoding="utf-8")
        self.assertIn(note, text)

    def test_unpinned_config_is_still_refused(self):
        tmp, design = _sandbox(
            FIFO, replace=(("sha256 = \"7be1fd1f3ab16d52ac13b35cd8a83d20008d99c84f945019eda8b2f3e3da74b6\"",
                            "sha256 = \"unpinned\""),),
            crosscheck_lines="exhaustive_limit = 64\n")
        with tmp:
            out, err = io.StringIO(), io.StringIO()
            with redirect_stdout(out), redirect_stderr(err):
                code = cli_mod.main(["crosscheck", str(design), "--json"])
        self.assertEqual(code, 2)
        self.assertEqual(out.getvalue(), "")
        self.assertIn("unpinned", err.getvalue())

    def test_skip_crosscheck_shape_is_unchanged(self):
        result = cc.skipped_result()
        self.assertEqual(result["status"], "SKIP")
        self.assertIs(result["ran"], False)
        self.assertIsNone(result["pass"])
        for key in cc.HYBRID_META_KEYS:
            self.assertNotIn(key, result)
        self.assertNotIn("notes", result)
        out = io.StringIO()
        with redirect_stdout(out), self.assertRaises(SystemExit):
            cli_mod.build_parser().parse_args(["check", "--help"])
        self.assertIn("--skip-crosscheck", out.getvalue())


if __name__ == "__main__":
    unittest.main()
