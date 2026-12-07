"""issue #2 scale bench: determinism and SHA pins for the synthetic generator.

Only ``scripts/bench_scale.py`` (stdlib only) is exercised.  The generator is
opt-in: it never invokes ``rtllink check``, Lean, Yosys or the emitter, and no
existing file may change as a side effect of running it.
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts" / "bench_scale.py"
sys.path.insert(0, str(ROOT / "scripts"))

import bench_scale as bs  # noqa: E402

# Pinned canonical-JSON digests.  A change to netlist shape or naming must be
# reviewed and the pins updated deliberately, never silently.
SHAS = {
    8: "218ad3e27a44e1904d7744971f68f60095c7d96e2b6d5c95e324dd850d719578",
    16: "cf7042a24d7d8180d762158e02686047afbd0ad5bd518bc9a40e331c29c8a83d",
    32: "f58fc4fc2291ac70e95c98ab372c19dd451010b404daa38f6050c8a158149baa",
    64: "d10312e95bfec0c1f41002cbbe3b453d3eba0de65ddd19c0812b5cab2a420617",
    128: "0900365ec3c4cd9ad535a076c8f919716cf8c1456b6668cb3fa1cd4035209023",
}
STATS = {
    8: (80, 17, 18942, {"$mux": 63, "$or": 17}),
    16: (184, 25, 9568254, {"$mux": 135, "$or": 49}),
    32: (408, 41, 1245540515838, {"$mux": 279, "$or": 129}),
    64: (888, 73, 10662218074604120834046, {"$mux": 567, "$or": 321}),
    128: (1912, 137, 392685851426762986836734296976260516020222,
          {"$mux": 1143, "$or": 769}),
}


def run_cli(*args: str, env_extra: dict | None = None):
    return subprocess.run(
        [sys.executable, str(SCRIPT), *args], cwd=ROOT,
        capture_output=True, text=True, timeout=120,
        env={**os.environ, **(env_extra or {})},
    )


def sha(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


class PinTests(unittest.TestCase):
    def test_sha_pins(self):
        for n, want in SHAS.items():
            with self.subTest(n=n):
                blob = bs.canonical_bytes(bs.build_image(n))
                self.assertEqual(sha(blob), want)
                self.assertEqual(bs.report(n)["sha256"], want)

    def test_aggregate_pins(self):
        for n, (cells, cones, checks, census) in STATS.items():
            with self.subTest(n=n):
                r = bs.report(n)
                self.assertEqual(r["cells"], cells)
                self.assertEqual(r["cones"], cones)
                self.assertEqual(r["checks"], checks)
                self.assertEqual(r["cell_census"], census)
                self.assertEqual(r["dw"], bs.PAYLOAD_WIDTH)
                self.assertEqual(r["select_width"], n.bit_length() - 1)
                self.assertEqual(r["control_cones"], n + 1)
                self.assertEqual(r["data_cones"], bs.PAYLOAD_WIDTH)
                self.assertEqual(
                    r["vector_space"], 1 << (n + r["select_width"] + n * r["dw"]))

    def test_checks_formula(self):
        # prefix bit i sees req[0..i]; mux/data see N req/data atoms + S selects.
        for n in SHAS:
            s = n.bit_length() - 1
            want = sum(1 << i for i in range(1, n + 1)) + (1 << (n + s)) * (
                1 + bs.PAYLOAD_WIDTH)
            with self.subTest(n=n):
                self.assertEqual(bs.report(n)["checks"], want)

    def test_scope_is_pinned(self):
        self.assertEqual(bs.SCALE_NS, (8, 16, 32, 64, 128))
        self.assertEqual(bs.PAYLOAD_WIDTH, 8)
        self.assertEqual(bs.MODULE, "scale_bench")


class DeterminismTests(unittest.TestCase):
    def test_repeated_builds_are_byte_identical(self):
        for n in bs.SCALE_NS:
            with self.subTest(n=n):
                first = bs.canonical_bytes(bs.build_image(n))
                self.assertEqual(first, bs.canonical_bytes(bs.build_image(n)))
                self.assertEqual(json.dumps(bs.report(n), sort_keys=True),
                                 json.dumps(bs.report(n), sort_keys=True))

    def test_hash_seed_independent_cli(self):
        runs = [run_cli("--all", "--json",
                        env_extra={"PYTHONHASHSEED": seed}) for seed in ("0", "1")]
        for proc in runs:
            self.assertEqual(proc.returncode, 0, proc.stderr[-500:])
        self.assertEqual(runs[0].stdout, runs[1].stdout)
        payload = json.loads(runs[0].stdout)
        self.assertEqual([r["sha256"] for r in payload],
                         [SHAS[n] for n in bs.SCALE_NS])


class StructureTests(unittest.TestCase):
    def test_netlist_shape(self):
        image = bs.build_image(8)
        module = image["modules"][bs.MODULE]
        self.assertEqual(set(module["ports"]),
                         {"req_i", "sel_i", "data_i", "prefix_o", "mux_o", "data_o"})
        widths = {name: len(entry["bits"])
                  for name, entry in module["ports"].items()}
        self.assertEqual(widths, {"req_i": 8, "sel_i": 3, "data_i": 64,
                                  "prefix_o": 8, "mux_o": 1, "data_o": 8})
        self.assertTrue(all(c["type"] in {"$or", "$mux"}
                            for c in module["cells"].values()))
        self.assertEqual(len(bs._producers(module)),
                         8 + 3 + 64 + len(module["cells"]))

    def test_cones_keep_control_and_data_disjoint(self):
        for n in (8, 16):
            with self.subTest(n=n):
                cones = bs.cone_inventory(bs.build_image(n))
                s = n.bit_length() - 1
                prefix = cones[:n]
                self.assertEqual([c["name"] for c in prefix],
                                 [f"prefix_o[{i}]" for i in range(n)])
                for i, cone in enumerate(prefix):
                    self.assertEqual(cone["atom_width"], i + 1)
                    self.assertEqual(cone["cases"], 1 << (i + 1))
                    self.assertEqual(cone["control_atoms"], i + 1)
                    self.assertEqual(cone["data_atoms"], 0)
                    self.assertEqual(cone["cells"], i)
                mux = cones[n]
                self.assertEqual(mux["name"], "mux_o[0]")
                self.assertEqual(mux["atom_width"], n + s)
                self.assertEqual(mux["data_atoms"], 0)
                payload = cones[n + 1:]
                self.assertEqual(len(payload), bs.PAYLOAD_WIDTH)
                for lane, cone in enumerate(payload):
                    self.assertEqual(cone["name"], f"data_o[{lane}]")
                    self.assertEqual(cone["atom_width"], n + s)
                    self.assertEqual(cone["control_atoms"], s)
                    self.assertEqual(cone["data_atoms"], n)
                self.assertEqual(sum(c["cases"] for c in cones),
                                 bs.report(n)["checks"])

    def test_bad_widths_refused(self):
        for n in (0, 7, 100, 256):
            with self.subTest(n=n), self.assertRaises(ValueError):
                bs.build_image(n)


class CliTests(unittest.TestCase):
    def test_n8_summary(self):
        proc = run_cli("--n", "8")
        self.assertEqual(proc.returncode, 0, proc.stderr[-500:])
        self.assertRegex(proc.stdout, r"N=\s*8 cells=\s*80 cones=\s*17 "
                                     r"checks=18942 sha256=")
        self.assertIn(SHAS[8], proc.stdout)

    def test_all_and_json(self):
        proc = run_cli("--all")
        self.assertEqual(proc.returncode, 0, proc.stderr[-500:])
        self.assertEqual(len(proc.stdout.splitlines()), 5)
        for n in bs.SCALE_NS:
            self.assertIn(SHAS[n], proc.stdout)
        proc = run_cli("--json")
        self.assertEqual(proc.returncode, 0, proc.stderr[-500:])
        self.assertEqual(json.loads(proc.stdout)["sha256"], SHAS[8])

    def test_out_writes_pinned_json(self):
        with tempfile.TemporaryDirectory() as tmp:
            proc = run_cli("--all", "--out", tmp)
            self.assertEqual(proc.returncode, 0, proc.stderr[-500:])
            for n in bs.SCALE_NS:
                path = Path(tmp) / f"n{n}.json"
                self.assertTrue(path.is_file())
                self.assertEqual(sha(path.read_bytes()), SHAS[n])
            first = {n: sha((Path(tmp) / f"n{n}.json").read_bytes())
                     for n in bs.SCALE_NS}
            proc = run_cli("--all", "--out", tmp)
            self.assertEqual(proc.returncode, 0, proc.stderr[-500:])
            self.assertEqual(first,
                             {n: sha((Path(tmp) / f"n{n}.json").read_bytes())
                              for n in bs.SCALE_NS})

    def test_unsupported_n_exits_two(self):
        proc = run_cli("--n", "7")
        self.assertEqual(proc.returncode, 2)
        self.assertIn("invalid choice", proc.stderr)


class MeasureTests(unittest.TestCase):
    def test_measure_runs_all_scale_points(self):
        for n in bs.SCALE_NS:
            with self.subTest(n=n):
                m = bs.measure(n, vectors=4)
                self.assertEqual(m["n"], n)
                self.assertEqual(m["sha256"], SHAS[n])
                self.assertEqual(m["cells"], STATS[n][0])
                self.assertEqual(m["cones"], STATS[n][1])
                self.assertEqual(m["projected_checks"], bs.report(n)["checks"])
                self.assertEqual(m["measured_checks"], 4 * STATS[n][1])
                self.assertEqual(m["input_bits"],
                                 n + n.bit_length() - 1 + n * bs.PAYLOAD_WIDTH)
                self.assertEqual(m["mismatches"], 0)
                self.assertGreater(m["wall_s"], 0)
                self.assertGreater(m["peak_rss_kib"], 0)
                self.assertGreaterEqual(m["rss_delta_kib"], 0)

    def test_measure_is_deterministic_in_counts(self):
        for n in (8, 128):
            with self.subTest(n=n):
                first = bs.measure(n, vectors=4, seed=7)
                second = bs.measure(n, vectors=4, seed=7)
                for key in ("measured_checks", "mismatches", "sha256",
                            "vectors", "seed", "input_bits"):
                    self.assertEqual(first[key], second[key])

    def test_evaluator_detects_a_sabotaged_cell(self):
        image = bs.build_image(8)
        module = image["modules"][bs.MODULE]
        module["cells"]["mux.s0.b0"]["connections"]["A"] = ["0"]
        vector = bs._boundary_vector(8, 3, bs.PAYLOAD_WIDTH, 3)
        env = {
            "req_i": vector[:8],
            "sel_i": vector[8:11],
            "data_i": vector[11:],
        }
        got = bs.NetlistEvaluator(module).run(env)
        want = bs.expected_outputs(8, bs.PAYLOAD_WIDTH, env)
        self.assertEqual(want["mux_o"], [1])
        self.assertNotEqual(got["mux_o"], want["mux_o"])

    def test_bad_measure_arguments(self):
        with self.assertRaises(ValueError):
            bs.measure(8, vectors=0)
        with self.assertRaises(ValueError):
            bs.measure(7)

    def test_cli_measure_json(self):
        proc = run_cli("--n", "8", "--measure", "--vectors", "4", "--json")
        self.assertEqual(proc.returncode, 0, proc.stderr[-500:])
        payload = json.loads(proc.stdout)
        self.assertEqual(payload["sha256"], SHAS[8])
        sample = payload["measured"]
        self.assertEqual(sample["measured_checks"], 4 * STATS[8][1])
        self.assertEqual(sample["mismatches"], 0)
        self.assertEqual(sample["vectors"], 4)
        self.assertGreater(sample["peak_rss_kib"], 0)

    def test_cli_measure_markdown_out(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "bench.md"
            proc = run_cli("--all", "--measure", "--vectors", "4",
                           "--out", str(path))
            self.assertEqual(proc.returncode, 0, proc.stderr[-500:])
            text = path.read_text()
            self.assertIn("# Scale bench (opt-in reference measurement)", text)
            self.assertIn("projected checks", text)
            self.assertIn("peak RSS (KiB)", text)
            for n in bs.SCALE_NS:
                self.assertIn(f"| {n} |", text)
                self.assertIn(SHAS[n], text)
            # The last column before sha256 is the mismatch count.
            mismatches = re.findall(r"\| (\d+) \| [0-9a-f]{64} \|", text)
            self.assertEqual(len(mismatches), len(bs.SCALE_NS))
            self.assertEqual(set(mismatches), {"0"})
            self.assertIn(f"wrote {path}", proc.stdout)


class NonInterferenceTests(unittest.TestCase):
    def test_generator_is_standalone(self):
        source = SCRIPT.read_text(encoding="utf-8")
        self.assertNotIn("import rtllink", source)
        self.assertNotIn("from rtllink", source)
        self.assertNotIn("subprocess", source)
        self.assertNotIn("import lake", source)

    def test_existing_files_are_untouched(self):
        watched = [ROOT / "cli" / "rtllink" / "emit_lean.py",
                   ROOT / "cli" / "rtllink" / "crosscheck.py",
                   ROOT / "docs" / "DESIGN.md", ROOT / "README.md",
                   ROOT / "examples" / "prim_arbiter_wide" / "data" /
                   "prim_arbiter_ppc_n8_edp0_dw32.json"]
        before = {p: sha(p.read_bytes()) for p in watched}
        for n in bs.SCALE_NS:
            bs.report(n)
        tempdir = tempfile.mkdtemp()
        try:
            self.assertEqual(run_cli("--all", "--out", tempdir).returncode, 0)
        finally:
            for path in Path(tempdir).glob("n*.json"):
                path.unlink()
            Path(tempdir).rmdir()
        self.assertEqual({p: sha(p.read_bytes()) for p in watched}, before)


if __name__ == "__main__":
    unittest.main()
