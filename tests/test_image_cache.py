"""Issue #3 follow-up: JSON image cache and wide-crosscheck ProcessPool.

stdlib unittest only (no Lean).  Run with:
    PYTHONPATH=cli python3 -m unittest tests.test_image_cache -v
"""

from __future__ import annotations

import hashlib
import json
import os
import pickle
import subprocess
import sys
import tempfile
import unittest
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import crosscheck as cc                # noqa: E402
from rtllink import emit_lean as el                 # noqa: E402
from rtllink import image_cache                     # noqa: E402
from rtllink import ir                              # noqa: E402
from rtllink.config import ConfigError, load_config  # noqa: E402
from rtllink.emit_lean import Refusal                # noqa: E402
from tests.test_cli_errors import assert_one_line, broken_image, cli  # noqa: E402
from tests.test_issue7 import sandbox                # noqa: E402

WIDE_IMAGE = (ROOT / "examples" / "prim_arbiter_wide" / "data"
              / "prim_arbiter_ppc_n4_edp1_dw8.json")
WIDE_DESIGN = ROOT / "examples" / "prim_arbiter_wide" / "design.toml"
WIDE_CFG = {"name": "prim_arbiter_wide", "repo_root": ROOT,
            "example_dir": ROOT / "examples" / "prim_arbiter_wide"}
WIDE_SHAS = cc.WIDE_SHAS


class ImageCacheTests(unittest.TestCase):
    def setUp(self) -> None:
        image_cache.clear()

    def tearDown(self) -> None:
        image_cache.clear()

    def _temp_json(self, tmp: Path, payload: dict) -> Path:
        path = tmp / "image.json"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(payload), encoding="utf-8")
        return path

    def test_load_reuses_one_parse_and_one_blob(self):
        path = self._temp_json(Path(tempfile.mkdtemp(prefix="rtllink-cache-")),
                               {"modules": {"m": {"cells": {}}}})
        real_loads = json.loads
        parses = mock.Mock(side_effect=real_loads)
        with mock.patch.object(image_cache, "json",
                               SimpleNamespace(loads=parses)):
            blobs = [image_cache.load(path) for _ in range(10)]
            payloads = [b.json() for b in blobs]
        self.assertEqual(parses.call_count, 1)
        self.assertTrue(all(b is blobs[0] for b in blobs))
        self.assertTrue(all(p is payloads[0] for p in payloads))
        self.assertEqual(blobs[0].sha256,
                         hashlib.sha256(path.read_bytes()).hexdigest())

    def test_rewrite_invalidates_the_payload_and_the_sha(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-cache-") as tmp:
            path = self._temp_json(Path(tmp), {"modules": {"m": {"cells": {}}}})
            first = image_cache.load(path)
            self.assertEqual(first.json()["modules"]["m"]["cells"], {})
            original = path.read_bytes()

            path.write_text(json.dumps({"modules": {"m": {"cells": {"x": 1}}}}),
                            encoding="utf-8")
            second = image_cache.load(path)
            self.assertIsNot(second, first)
            self.assertNotEqual(second.sha256, first.sha256)
            self.assertEqual(second.json()["modules"]["m"]["cells"], {"x": 1})
            self.assertEqual(first.json()["modules"]["m"]["cells"], {})

            path.write_bytes(original)
            third = image_cache.load(path)
            self.assertEqual(third.sha256, first.sha256)
            self.assertEqual(third.json(), first.json())

    def test_broken_bytes_are_not_cached(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-cache-") as tmp:
            path = self._temp_json(Path(tmp), {"modules": {}})
            path.write_bytes(b"{not json\n")
            for _ in range(2):
                blob = image_cache.load(path)
                with self.assertRaises(json.JSONDecodeError):
                    blob.json()
            self.assertNotIn(path.resolve(), image_cache._CACHE)

            path.write_text(json.dumps({"modules": {"ok": 1}}), encoding="utf-8")
            self.assertEqual(image_cache.load(path).json()["modules"], {"ok": 1})

    def test_clear_separates_loaded_blobs(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-cache-") as tmp:
            path = self._temp_json(Path(tmp), {"modules": {"m": 1}})
            before = image_cache.load(path)
            before.json()
            image_cache.clear()
            after = image_cache.load(path)
            self.assertIsNot(after, before)
            self.assertEqual(after.json(), before.json())

    def test_cache_is_fifo_with_eight_entries(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-cache-") as tmp:
            paths = [self._temp_json(Path(tmp) / str(i), {"i": i})
                     for i in range(10)]
            for path in paths:
                image_cache.load(path)
            self.assertEqual(len(image_cache._CACHE), 8)
            self.assertNotIn(paths[0].resolve(), image_cache._CACHE)
            self.assertIn(paths[-1].resolve(), image_cache._CACHE)
            # A cache hit does not renew the insertion order.
            image_cache.load(paths[2])
            image_cache.load(paths[9])
            extra = self._temp_json(Path(tmp) / "extra", {"i": 10})
            image_cache.load(extra)
            self.assertNotIn(paths[2].resolve(), image_cache._CACHE)
            self.assertIn(paths[9].resolve(), image_cache._CACHE)
            self.assertIn(extra.resolve(), image_cache._CACHE)

    def test_parallel_loads_are_safe(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-cache-") as tmp:
            path = self._temp_json(Path(tmp), {"modules": {"m": 1}})
            with ThreadPoolExecutor(max_workers=8) as pool:
                blobs = list(pool.map(lambda _: image_cache.load(path), range(16)))
            self.assertTrue(all(b is blobs[0] for b in blobs))
            blobs[0].json()
            self.assertEqual(len(image_cache._CACHE), 1)

    def test_one_parse_across_ir_emitter_and_crosscheck_read_sites(self):
        parses = mock.Mock(side_effect=json.loads)
        with mock.patch.object(image_cache, "json",
                               SimpleNamespace(loads=parses)):
            ir.inventory(WIDE_IMAGE, module="prim_arbiter_wide")
            el.wide_key(WIDE_IMAGE)
            el.PpcLargeImage("n4_edp1_dw8", WIDE_IMAGE)
            c = cc.Checker("probe", quiet=True)
            cc._WideNet(WIDE_IMAGE, "n4_edp1_dw8", c)
        self.assertEqual(parses.call_count, 1)
        self.assertEqual(image_cache.load(WIDE_IMAGE).sha256, WIDE_SHAS["n4_edp1_dw8"])
        self.assertEqual(c.failures, [])

    def _assert_inventory_rejects_twice(self, design: Path):
        cfg = load_config(design / "design.toml")
        with self.assertRaises((ConfigError, Refusal)) as first:
            ir.inventory(cfg.netlist_image, module="prim_fifo_sync",
                         emitter="fifo_d2", sha256=cfg.netlist_sha256)
        with self.assertRaises((ConfigError, Refusal)) as second:
            ir.inventory(cfg.netlist_image, module="prim_fifo_sync",
                         emitter="fifo_d2", sha256=cfg.netlist_sha256)
        self.assertEqual(str(first.exception), str(second.exception))

    def test_broken_json_keeps_config_error_with_cache_enabled(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-cache-errors-") as tmp:
            base = Path(tmp)
            wrong_pin = sandbox(base / "pin", sha=None)
            image = wrong_pin / "data" / "prim_fifo_d2_w8.json"
            image.write_bytes(b"\xff\xfe not json\n")
            digest = hashlib.sha256(image.read_bytes()).hexdigest()
            self._assert_inventory_rejects_twice(wrong_pin)
            for command in ("inventory", "gen"):
                with self.subTest(command=command):
                    line = assert_one_line(self, cli(command, wrong_pin / "design.toml"), 2)
                    self.assertIn(f"image sha256 is {digest}", line)

            garbage = broken_image(base / "garbage", mode="garbage")
            self._assert_inventory_rejects_twice(garbage)
            line = assert_one_line(self, cli("inventory", garbage / "design.toml"), 2)
            self.assertTrue("not a Yosys JSON" in line or "sha256" in line, line)

    def test_wrong_sha_and_missing_image_keep_exit_two(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-cache-errors-") as tmp:
            base = Path(tmp)
            wrong_sha = sandbox(base / "sha")
            image = wrong_sha / "data" / "prim_fifo_d2_w8.json"
            image.write_bytes(b"{}")
            self._assert_inventory_rejects_twice(wrong_sha)
            line = assert_one_line(self, cli("inventory", wrong_sha / "design.toml"), 2)
            self.assertIn("sha256", line)

            missing = sandbox(base / "missing", copy_image=False)
            line = assert_one_line(
                self, cli("inventory", missing / "design.toml"), 2)
            self.assertIn("netlist image not found", line)


class WidePoolTests(unittest.TestCase):
    def _sequential(self) -> dict:
        with mock.patch.dict(os.environ, {"RTLLINK_CROSSCHECK_JOBS": "1"}):
            return cc.run(dict(WIDE_CFG))

    def test_tasks_are_picklable_and_submitted_in_fixed_order(self):
        seen: list[tuple] = []

        class Future:
            def __init__(self, value):
                self.value = value

            def result(self):
                return self.value

        class Pool:
            def __init__(self, max_workers):
                self.max_workers = max_workers

            def __enter__(self):
                return self

            def __exit__(self, *_exc):
                return False

            def submit(self, fn, *args):
                seen.append((fn, args))
                for value in args:
                    pickle.dumps(value)  # no Checker / Path / payload crosses
                    self.assert_types(value)
                idx = len(seen) - 1
                return Future({
                    "key": args[0], "sabotage": args[2],
                    "checks": 100 + idx,
                    "failures": [] if args[2] else [f"failure-{idx}"],
                    "detected": True,
                })

            @staticmethod
            def assert_types(value):
                unittest.TestCase().assertIsInstance(value, (str, bool))

        with mock.patch.object(cc, "ProcessPoolExecutor", Pool), \
             mock.patch.dict(os.environ, {"RTLLINK_CROSSCHECK_JOBS": "4"}):
            result = cc.run(dict(WIDE_CFG))
        self.assertEqual([args[0] for _, args in seen], [
            "n4_edp0_dw32", "n4_edp1_dw8", "n8_edp0_dw32", "n4_edp1_dw8"])
        self.assertEqual([args[2] for _, args in seen],
                         [False, False, False, True])
        self.assertTrue(all(fn is cc._wide_image_task for fn, _ in seen))
        # 100 + 0..2 image checks + 3 mutants + 103 sabotage + 1 detected.
        self.assertEqual(result["checks"], 410)
        self.assertEqual(result["failures"], ["failure-0", "failure-1", "failure-2"])
        self.assertFalse(result["pass"])

    def test_futures_are_read_in_submission_order(self):
        order: list[int] = []

        class Future:
            def __init__(self, value, index):
                self.value, self.index = value, index

            def result(self):
                order.append(self.index)
                return self.value

        class Pool:
            def __init__(self, max_workers):
                self.next = 0

            def __enter__(self):
                return self

            def __exit__(self, *_exc):
                return False

            def submit(self, fn, *args):
                idx = self.next
                self.next += 1
                return Future({
                    "key": args[0], "sabotage": args[2],
                    "checks": 10 + idx,
                    "failures": [] if args[2] else [f"failure-{idx}"],
                    "detected": True,
                }, idx)

        with mock.patch.object(cc, "ProcessPoolExecutor", Pool), \
             mock.patch.dict(os.environ, {"RTLLINK_CROSSCHECK_JOBS": "4"}):
            result = cc.run(dict(WIDE_CFG))
        self.assertEqual(order, [0, 1, 2, 3])
        # 10 + 11 + 12 image checks, 3 mutants, 13 sabotage checks, 1 verdict.
        self.assertEqual(result["checks"], 50)
        self.assertEqual(result["failures"], ["failure-0", "failure-1", "failure-2"])

    def test_jobs_env_sequential_fallback(self):
        baseline = self._sequential()
        for value in ("1", "0", "-3", "nonsense", ""):
            with self.subTest(value=value), \
                 mock.patch.object(cc, "ProcessPoolExecutor",
                                   side_effect=AssertionError("pool created")), \
                 mock.patch.dict(os.environ, {"RTLLINK_CROSSCHECK_JOBS": value}):
                self.assertEqual(cc.run(dict(WIDE_CFG)), baseline)

    def test_real_pool_matches_sequential(self):
        baseline = self._sequential()
        with mock.patch.dict(os.environ, {"RTLLINK_CROSSCHECK_JOBS": "4"}):
            parallel = cc.run(dict(WIDE_CFG))
        self.assertEqual(parallel, baseline)
        self.assertEqual(parallel["checks"], 62744)
        self.assertEqual(parallel["failures"], [])

    def test_worker_exception_becomes_crosscheck_error(self):
        with mock.patch.object(cc, "_wide_run_image",
                               side_effect=RuntimeError("worker exploded")), \
             mock.patch.dict(os.environ, {"RTLLINK_CROSSCHECK_JOBS": "1"}):
            result = cc.run(dict(WIDE_CFG))
        self.assertFalse(result["pass"])
        self.assertEqual(len(result["failures"]), 4)
        for failure in result["failures"]:
            self.assertTrue(failure.startswith("crosscheck error: RuntimeError: "),
                            failure)

    def test_broken_pool_falls_back_to_sequential(self):
        baseline = self._sequential()

        class BrokenPool:
            def __init__(self, max_workers):
                pass

            def __enter__(self):
                raise cc.BrokenProcessPool("broken")

            def __exit__(self, *_exc):
                return False

        with mock.patch.object(cc, "ProcessPoolExecutor", BrokenPool), \
             mock.patch.dict(os.environ, {"RTLLINK_CROSSCHECK_JOBS": "4"}):
            result = cc.run(dict(WIDE_CFG))
        self.assertEqual(result, baseline)
        self.assertTrue(result["pass"])

    def test_spawn_worker_does_not_restart_the_cli(self):
        code = """
import json, multiprocessing, sys
multiprocessing.set_start_method("spawn")
sys.path.insert(0, "cli")
from rtllink import crosscheck as cc
r = cc.run({"name": "prim_arbiter_wide"})
print(json.dumps(r))
"""
        proc = subprocess.run(
            [sys.executable, "-c", code], cwd=ROOT,
            env={**os.environ, "PYTHONPATH": str(ROOT / "cli"),
                 "RTLLINK_CROSSCHECK_JOBS": "4"},
            capture_output=True, text=True, timeout=180,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr[-1000:])
        report = json.loads(proc.stdout)  # one JSON object, no CLI restart
        self.assertEqual(report["checks"], 62744)
        self.assertEqual(report["failures"], [])

    def test_crosscheck_json_channel_is_unchanged(self):
        proc = subprocess.run(
            [sys.executable, str(ROOT / "rtllink"), "crosscheck",
             str(WIDE_DESIGN), "--json"],
            cwd=ROOT,
            env={**os.environ, "PYTHONPATH": str(ROOT / "cli"),
                 "RTLLINK_CROSSCHECK_JOBS": "4"},
            capture_output=True, text=True, timeout=180,
        )
        self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
        self.assertEqual(proc.stderr, "")
        report = json.loads(proc.stdout)  # exactly one object
        self.assertEqual(report["checks"], 62744)
        self.assertEqual(report["warnings"], [])


if __name__ == "__main__":
    unittest.main()
