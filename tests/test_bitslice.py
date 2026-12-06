"""Bit-slicing regression tests for the wide crosscheck (issue #3, PR2).

The contract here is deliberately exact: the slice evaluator may be used
internally, but ``run()`` must keep the same check counts, pass/fail result
and failure labels as the original per-pattern evaluator.
"""

from __future__ import annotations

import hashlib
import json
import os
import random
import subprocess
import sys
import unittest
from pathlib import Path
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import bitslice as bs  # noqa: E402
from rtllink import crosscheck as cc  # noqa: E402


def _wide_paths() -> dict[str, Path]:
    wide = ROOT / "examples" / "prim_arbiter_wide"
    return {
        "n4_edp0_dw32": ROOT / "examples" / "prim_arbiter_ppc" / "data"
                        / "prim_arbiter_ppc_n4_edp0.json",
        "n4_edp1_dw8": wide / "data" / "prim_arbiter_ppc_n4_edp1_dw8.json",
        "n8_edp0_dw32": wide / "data" / "prim_arbiter_ppc_n8_edp0_dw32.json",
    }


def _patterns(net: cc._WideNet) -> list[tuple]:
    masks = cc._wide_reachable(net.n) + [1, 3]
    data_patterns = ([0, 1, 2, 4, 8, 0xff] if net.edp else [0xffffffff])
    return [(mask, req, ready, data)
            for mask in masks
            for req in range(1 << net.n)
            for ready in (False, True)
            for data in data_patterns]


class SlicePrimitivesTests(unittest.TestCase):
    def test_pack_unpack_roundtrip(self):
        rng = random.Random(3)
        for count in (1, 7, 8, 9, 64, bs.CHUNK, bs.CHUNK + 1):
            for width in (1, 2, 9, 32):
                with self.subTest(count=count, width=width):
                    values = [rng.randrange(1 << width) for _ in range(count)]
                    slices = bs.pack(values, width, count)
                    self.assertEqual(len(slices), width)
                    self.assertEqual(bs.unpack(slices, count), values)
                    # lanes beyond `count` must not leak into the slices
                    self.assertEqual(slices[0] & ~bs.ones(count), 0)

    def test_ones_and_popcount(self):
        self.assertEqual(bs.ones(0), 0)
        self.assertEqual(bs.ones(9), 0b111111111)
        self.assertEqual(bs.popcount(0b101100), 3)
        self.assertEqual(bs.popcount(bs.ones(bs.CHUNK)), bs.CHUNK)

    def test_boolean_ops_are_lane_wise(self):
        rng = random.Random(11)
        count = 37
        allbits = bs.ones(count)
        a = [rng.randrange(2) for _ in range(count)]
        b = [rng.randrange(2) for _ in range(count)]
        s = [rng.randrange(2) for _ in range(count)]
        sa, sb, ss = (bs.pack(v, 1, count)[0] for v in (a, b, s))
        self.assertEqual(bs.unpack([bs.and_(sa, sb)], count),
                         [x & y for x, y in zip(a, b)])
        self.assertEqual(bs.unpack([bs.or_(sa, sb)], count),
                         [x | y for x, y in zip(a, b)])
        self.assertEqual(bs.unpack([bs.xor(sa, sb)], count),
                         [x ^ y for x, y in zip(a, b)])
        self.assertEqual(bs.unpack([bs.not_(sa, allbits)], count),
                         [1 - x for x in a])
        self.assertEqual(bs.unpack([bs.logic_and(sa, sb)], count),
                         [x & y for x, y in zip(a, b)])
        self.assertEqual(bs.unpack([bs.logic_not([sa, sb], allbits)], count),
                         [int(not (x or y)) for x, y in zip(a, b)])
        self.assertEqual(bs.unpack([bs.reduce_or([sa, sb, ss])], count),
                         [int(any(t)) for t in zip(a, b, s)])
        self.assertEqual(bs.unpack([bs.mux(ss, sa, sb, allbits)], count),
                         [y if q else x for x, y, q in zip(a, b, s)])

    def test_word_shift_is_not_a_pattern_shift(self):
        words = [0b101, 0b011, 0b110]
        slices = bs.pack(words, 3, len(words))
        shifted = bs.word_shift(slices, 1)
        self.assertEqual(bs.unpack(shifted, len(words)),
                         [(w << 1) & 0b111 for w in words])
        self.assertEqual(bs.unpack(bs.word_shift(slices, 2), len(words)),
                         [(w << 2) & 0b111 for w in words])
        # A slice-int shift would move bits between *patterns* instead.
        self.assertNotEqual(shifted, [s << 1 for s in slices])


class WideSliceTests(unittest.TestCase):
    def test_slice_eval_matches_scalar(self):
        paths = _wide_paths()
        for key in paths:
            c = cc.Checker("probe", quiet=True)
            net = cc._WideNet(paths[key], key, c)
            patterns = _patterns(net)
            # All n4 patterns, a deterministic spread of the 5632 n8 ones.
            indices = (list(range(len(patterns))) if net.n == 4
                       else list(range(0, len(patterns), 37)))
            with self.subTest(key=key):
                count = len(indices)
                sampled = [patterns[j] for j in indices]
                allbits = bs.ones(count)
                mask = bs.pack([p[0] for p in sampled], net.n, count)
                req = bs.pack([p[1] for p in sampled], net.n, count)
                ready = bs.pack([int(p[2]) for p in sampled], 1, count)[0]
                data = bs.pack([p[3] for p in sampled], net.dw, count)
                for sabotage in (False, True):
                    got = net.observe_slice(mask, req, ready, data, allbits)
                    want = cc._wide_closed_slice(net, mask, req, ready, data,
                                                 allbits, sabotage)
                    ugot = {f: bs.unpack(v, count) for f, v in got.items()}
                    uwant = {f: bs.unpack(v, count) for f, v in want.items()}
                    for t, pattern in enumerate(sampled):
                        scalar_got = net.observe(*pattern)
                        scalar_want = cc._wide_closed(net, *pattern,
                                                      sabotage=sabotage)
                        for field in scalar_got:
                            self.assertEqual(ugot[field][t], scalar_got[field])
                            self.assertEqual(uwant[field][t], scalar_want[field])

    def test_normal_images_are_bulk_evaluated(self):
        paths = _wide_paths()
        expected = {"n4_edp0_dw32": 1717, "n4_edp1_dw8": 10287,
                    "n8_edp0_dw32": 44013}
        with mock.patch.object(cc, "_wide_scalar_chunk",
                               side_effect=AssertionError("scalar fallback used")):
            for key, checks in expected.items():
                c = cc.Checker("probe", quiet=True)
                cc._wide_run_image(c, key, paths)
                self.assertEqual(c.checks, checks)
                self.assertEqual(c.failures, [])

    def test_wide_run_contract(self):
        result = cc.run({"name": "prim_arbiter_wide"})
        self.assertEqual(result["checks"], 62744)
        self.assertTrue(result["pass"])
        self.assertEqual(result["failures"], [])
        self.assertEqual(result["script"], "crosscheck/model-reduce-bench")

    def test_sabotage_is_detected_with_frozen_labels(self):
        paths = _wide_paths()
        c = cc.Checker("sabotage", quiet=True)
        cc._wide_run_image(c, "n4_edp1_dw8", paths, sabotage=True)
        self.assertEqual(c.checks, 6723)
        self.assertTrue(c.failures)
        self.assertEqual(len(c.failures), 2260)
        self.assertEqual(c.failures[:12], [
            "n4_edp1_dw8 mask=0 req=1 ready=False data=0: mask: got 15, want 1",
            "n4_edp1_dw8 mask=0 req=1 ready=False data=0: idx: got 0, want 1",
            "n4_edp1_dw8 mask=0 req=1 ready=False data=1: mask: got 15, want 1",
            "n4_edp1_dw8 mask=0 req=1 ready=False data=1: idx: got 0, want 1",
            "n4_edp1_dw8 mask=0 req=1 ready=False data=1: data_o: got 1, want 0",
            "n4_edp1_dw8 mask=0 req=1 ready=False data=2: mask: got 15, want 1",
            "n4_edp1_dw8 mask=0 req=1 ready=False data=2: idx: got 0, want 1",
            "n4_edp1_dw8 mask=0 req=1 ready=False data=2: data_o: got 0, want 1",
            "n4_edp1_dw8 mask=0 req=1 ready=False data=4: mask: got 15, want 1",
            "n4_edp1_dw8 mask=0 req=1 ready=False data=4: idx: got 0, want 1",
            "n4_edp1_dw8 mask=0 req=1 ready=False data=8: mask: got 15, want 1",
            "n4_edp1_dw8 mask=0 req=1 ready=False data=8: idx: got 0, want 1",
        ])
        digest = hashlib.sha256("\n".join(c.failures).encode()).hexdigest()
        self.assertEqual(digest,
                         "6ca4184764744ab15a664c814722ca0cf38cf58e554e8c8773c272727b960527")

    def test_dispatch_check_counts_unchanged(self):
        wide = ROOT / "examples" / "prim_arbiter_wide"
        cfgs = {
            "prim_fifo_sync": {"name": "prim_fifo_sync", "repo_root": ROOT,
                               "example_dir": ROOT / "examples" / "prim_fifo_sync",
                               "netlist": ROOT / "examples" / "prim_fifo_sync"
                                          / "data" / "prim_fifo_d2_w8.json"},
            "prim_arbiter_ppc": {"name": "prim_arbiter_ppc", "repo_root": ROOT,
                                 "netlist": ROOT / "examples" / "prim_arbiter_ppc"
                                            / "data" / "prim_arbiter_ppc_n4_edp0.json"},
            "prim_fifo_async": {"name": "prim_fifo_async", "repo_root": ROOT},
            "skid_buffer_x": {"name": "skid_buffer_x", "repo_root": ROOT,
                              "example_dir": ROOT / "examples" / "skid_buffer_x"},
            "prim_arbiter_wide": {"name": "prim_arbiter_wide", "repo_root": ROOT,
                                  "example_dir": wide},
        }
        expected = {"prim_fifo_sync": 3884, "prim_arbiter_ppc": 38270,
                    "prim_fifo_async": 598, "skid_buffer_x": 7344,
                    "prim_arbiter_wide": 62744}
        for name, checks in expected.items():
            with self.subTest(name=name):
                result = cc.run(cfgs[name])
                self.assertEqual(result["checks"], checks)
                self.assertTrue(result["pass"])
                self.assertEqual(result["failures"], [])

    def test_legacy_json_line(self):
        proc = subprocess.run(
            [sys.executable, "-m", "rtllink.crosscheck"], cwd=ROOT,
            env={**os.environ, "PYTHONPATH": str(ROOT / "cli")},
            capture_output=True, text=True, timeout=120,
        )
        self.assertEqual(proc.returncode, 0, proc.stderr[-800:])
        report = json.loads(proc.stdout.strip().splitlines()[-1])
        self.assertEqual(report, {"task_id": "opentitan-fifo", "checks": 3884,
                                  "failures": [], "pass": True})


if __name__ == "__main__":
    unittest.main()
