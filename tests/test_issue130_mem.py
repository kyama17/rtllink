"""Issue #130 stage 1: Yosys memory cells as abstract port bundles.

The pinned ``axi_fifo`` corpus image (``$memrd`` / ``$memwr_v2``) used to be a
documented refusal.  With ``design.memory_blackbox = ["mem"]`` it now passes
``gen`` + ``check --no-write``; the read-data word is an abstract input and
**held-value equivalence is not claimed**.  Undeclared memory stays
fail-closed in all three consumers (emitter / independent evaluator /
inventory), preserving the #123 single-source contract.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue130_mem -v
"""

from __future__ import annotations

import json
import os
import shutil
import subprocess
import sys
import tempfile
import tomllib
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import cell_semantics as cs  # noqa: E402
from rtllink import emit_generic  # noqa: E402
from rtllink import generic_xcheck  # noqa: E402
from rtllink import ir  # noqa: E402
from rtllink import yosys as yosys_mod  # noqa: E402
from rtllink.emit_lean import Refusal  # noqa: E402

CORPUS = ROOT / "tests/fixtures/dogfood/corpus123"
DOGFOOD = ROOT / "tests/fixtures/dogfood"

GOLDEN_MEMORY_CELLS = frozenset({
    "$mem", "$meminit", "$memrd", "$memrd_v2", "$memwr", "$memwr_v2",
})


def sha256(path: Path) -> str:
    import hashlib
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def cli(*args: object, env: dict[str, str] | None = None,
        timeout: int = 900) -> subprocess.CompletedProcess:
    child = dict(os.environ, PYTHONPATH=str(ROOT / "cli"), LAKE_JOBS="1")
    elan = str(Path.home() / ".elan" / "bin")
    if elan not in child.get("PATH", ""):
        child["PATH"] = f"{elan}:{child.get('PATH', '')}"
    if env:
        child.update(env)
    return subprocess.run(
        [sys.executable, str(ROOT / "rtllink"), *map(str, args)],
        cwd=ROOT, env=child, capture_output=True, text=True, timeout=timeout,
    )


def _bin(value: int, width: int = 32) -> str:
    return format(value, f"0{width}b")


def synthetic_image(ctype: str = "$memrd") -> dict:
    """A minimal one-clock netlist with one DFF and one memory read port.

    The memory DATA word drives both the DFF input and the module output, so
    the model has real logic around the abstract read data without claiming
    anything about memory contents.
    """
    params = {
        "MEMID": "\\mem",
        "ABITS": _bin(2),
        "WIDTH": _bin(4),
        "CLK_ENABLE": _bin(0),
        "CLK_POLARITY": _bin(0),
        "TRANSPARENT": _bin(0),
    }
    con = {
        "ADDR": [2, 3], "CLK": ["0"], "DATA": [20, 21, 22, 23], "EN": ["0"],
    }
    if ctype == "$memrd_v2":
        params["ARST"] = _bin(0)
        params["ARST_POLARITY"] = _bin(0)
        con["ARST"] = ["0"]
    return {
        "modules": {
            "mem_top": {
                "attributes": {},
                "ports": {
                    "clk": {"direction": "input", "bits": [0]},
                    "rst": {"direction": "input", "bits": [1]},
                    "addr": {"direction": "input", "bits": [2, 3]},
                    "out": {"direction": "output", "bits": [20, 21, 22, 23]},
                },
                "netnames": {},
                "cells": {
                    "r0": {
                        "type": "$dff", "attributes": {},
                        "parameters": {"WIDTH": _bin(4), "CLK_POLARITY": _bin(1)},
                        "connections": {"CLK": [0], "D": [20, 21, 22, 23],
                                        "Q": [30, 31, 32, 33]},
                    },
                    "m0": {
                        "type": ctype, "attributes": {},
                        "parameters": params, "connections": con,
                    },
                },
            }
        }
    }


def _write_image(tmp: Path, ctype: str = "$memrd") -> Path:
    image = tmp / f"{ctype.lstrip('$')}.json"
    image.write_text(json.dumps(synthetic_image(ctype)), encoding="utf-8")
    return image


class DeclarativeTableTests(unittest.TestCase):
    def test_golden_memory_table(self):
        self.assertEqual(cs.MEMORY_CELL_TYPES, GOLDEN_MEMORY_CELLS)
        self.assertEqual(set(cs.MEMORY_CELLS), GOLDEN_MEMORY_CELLS)
        for ctype in sorted(GOLDEN_MEMORY_CELLS):
            with self.subTest(cell=ctype):
                spec = cs.MEMORY_CELLS[ctype]
                self.assertTrue(cs.is_memory(ctype))
                self.assertIn(spec.width, cs.MEMORY_WIDTH_RULES)
                self.assertNotIn(ctype, cs.ACCEPTED_CELLS)
                self.assertNotIn(ctype, cs.COMB_CELLS)
        self.assertEqual(cs.normalize_memory_blackbox(["mem"]),
                         GOLDEN_MEMORY_CELLS)
        self.assertEqual(cs.normalize_memory_blackbox(["memrd"]),
                         frozenset({"$memrd", "$memrd_v2"}))
        self.assertEqual(cs.normalize_memory_blackbox(["memwr_v2"]),
                         frozenset({"$memwr_v2"}))
        self.assertEqual(cs.normalize_memory_blackbox(["$memrd"]),
                         frozenset({"$memrd"}))

    def test_bad_declaration_is_refused_everywhere(self):
        for value in ("nope", "$nope", 7, ""):
            with self.subTest(value=value):
                with self.assertRaises(ValueError):
                    cs.normalize_memory_blackbox([value])
                with self.assertRaises(Refusal):
                    emit_generic.GenericImage(
                        _write_image(Path(tempfile.mkdtemp())),
                        module="mem_top", memory_blackbox=[value])
                with self.assertRaises(ValueError):
                    generic_xcheck._Netlist(
                        synthetic_image(), "mem_top", memory_blackbox=[value])

    def test_memory_disposition_is_one_shared_decision(self):
        declared = cs.normalize_memory_blackbox(["memrd"])
        self.assertEqual(cs.memory_disposition("$memrd", declared), "abstract")
        self.assertEqual(cs.memory_disposition("$memwr_v2", declared),
                         "undeclared")
        self.assertEqual(cs.memory_disposition("$and", declared), "not-memory")
        self.assertIn("unsupported memory cell",
                      cs.memory_refusal("$memrd"))

    def test_width_rule_is_structural_not_a_value_claim(self):
        cell = synthetic_image()["modules"]["mem_top"]["cells"]["m0"]
        self.assertIsNone(cs.memory_width_problem(cell))
        self.assertIsNone(cs.cell_width_problem(cell))
        bad = json.loads(json.dumps(cell))
        bad["connections"]["DATA"] = [1, 2, 3]  # WIDTH=4
        self.assertIsNotNone(cs.memory_width_problem(bad))
        self.assertEqual(cs.cell_width_problem(bad),
                         cs.memory_width_problem(bad))
        self.assertIsNone(cs.memory_width_problem({"type": "ram"}))


class SingleSourceConsumerTests(unittest.TestCase):
    def _all_three(self, ctype: str, declared):
        with tempfile.TemporaryDirectory(prefix="rtllink-130-") as td:
            image = _write_image(Path(td), ctype)
            emit = emit_generic.GenericImage(image, module="mem_top",
                                             memory_blackbox=declared)
            inv = ir.inventory(image, module="mem_top", emitter="generic",
                               sha256=sha256(image),
                               memory_blackbox=declared)
            xcheck = generic_xcheck._Netlist(
                json.loads(image.read_text()), "mem_top",
                memory_blackbox=declared)
            return emit, inv, xcheck

    def test_declared_memory_is_accepted_by_all_three(self):
        for ctype in ("$memrd", "$memrd_v2"):
            with self.subTest(cell=ctype):
                emit, inv, xcheck = self._all_three(ctype, ["mem"])
                self.assertIn(ctype, emit.census)
                self.assertEqual(emit.memory_blackbox, GOLDEN_MEMORY_CELLS)
                self.assertTrue(inv["ok"])
                self.assertEqual(inv["unsupported"], [])
                self.assertEqual(inv["cell_types"][ctype], 1)
                self.assertEqual([f for f, _, _ in xcheck.abstract],
                                 ["abstract_m0_data"])
                # The read word is an external input on both sides, never a
                # function of the write port: no law is emitted for it.
                self.assertIn("abstract_m0_data", emit.input_fields)
                self.assertNotIn("m0", emit._cmemo)
                text = emit.text()
                self.assertIn("held-value equivalence is not claimed", text)
                self.assertIn("-- declared abstract memory cell types:", text)

    def test_undeclared_memory_is_refused_by_all_three(self):
        for ctype in ("$memrd", "$memrd_v2"):
            with self.subTest(cell=ctype):
                with tempfile.TemporaryDirectory(prefix="rtllink-130-no-") as td:
                    image = _write_image(Path(td), ctype)
                    with self.assertRaises(Refusal) as caught:
                        emit_generic.GenericImage(image, module="mem_top")
                    self.assertIn("unsupported memory cell", str(caught.exception))
                    with self.assertRaises(Refusal):
                        ir.inventory(image, module="mem_top", emitter="generic",
                                     sha256=sha256(image))
                    with self.assertRaises(ValueError) as cx:
                        generic_xcheck._Netlist(
                            json.loads(image.read_text()), "mem_top")
                    self.assertIn("unsupported memory cell", str(cx.exception))
                # The law-free inventory also reports it as unsupported.
                with tempfile.TemporaryDirectory(prefix="rtllink-130-law-") as td:
                    image = _write_image(Path(td), ctype)
                    law_free = ir.inventory(image, module="mem_top",
                                            emitter="none")
                    self.assertEqual(law_free["unsupported"], [ctype])

    def test_memory_is_never_lowered_as_logic(self):
        emit, _inv, _xcheck = self._all_three("$memrd", ["mem"])
        with self.assertRaises(Refusal) as caught:
            emit.cell_bits("m0", frozenset())
        self.assertIn("abstract", str(caught.exception))


class CorpusTests(unittest.TestCase):
    """The pinned axi_fifo image: declared memory -> gen + check --no-write."""

    FIXTURE = CORPUS / "axi_fifo"

    def _sandbox(self, tmp: Path) -> Path:
        project = tmp / "axi-fifo"
        made = cli("init", project, "--top", "axi_fifo")
        self.assertEqual(made.returncode, 0, made.stdout + made.stderr)
        shutil.copyfile(self.FIXTURE / "design.toml", project / "design.toml")
        shutil.copyfile(self.FIXTURE / "netlist.json",
                        project / "data" / "axi_fifo.json")
        golden = self.FIXTURE / "gen" / "AxiFifo.lean"
        shutil.copyfile(golden, project / "gen" / "AxiFifo.lean")
        return project

    def test_fixture_declares_memory_and_pins_unchanged_image(self):
        cfg = tomllib.loads((self.FIXTURE / "design.toml").read_text())
        self.assertEqual(cfg["design"]["memory_blackbox"], ["mem"])
        self.assertEqual(cfg["netlist"]["sha256"],
                         sha256(self.FIXTURE / "netlist.json"))
        image = json.loads((self.FIXTURE / "netlist.json").read_text())
        types = {c["type"] for c in
                 image["modules"]["axi_fifo"]["cells"].values()}
        self.assertIn("$memrd", types)
        self.assertIn("$memwr_v2", types)
        self.assertLessEqual(types & cs.MEMORY_CELL_TYPES,
                             cs.normalize_memory_blackbox(["mem"]))

    def test_gen_is_byte_stable_and_check_passes_without_declaration_removed(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-130-corpus-") as td:
            project = self._sandbox(Path(td))
            config = project / "design.toml"
            gen = cli("gen", config, "--check")
            self.assertEqual(gen.returncode, 0, gen.stdout + gen.stderr)
            self.assertEqual(sha256(project / "gen" / "AxiFifo.lean"),
                             sha256(self.FIXTURE / "gen" / "AxiFifo.lean"))
            model = (project / "gen" / "AxiFifo.lean").read_text()
            self.assertIn("abstract_", model)
            self.assertIn("held-value equivalence is not claimed", model)

    @unittest.skipUnless(yosys_mod.lean_available(),
                         "lake env lean unavailable")
    def test_axi_fifo_passes_check_no_write(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-130-check-") as td:
            project = self._sandbox(Path(td))
            proc = cli("check", project / "design.toml", "--json",
                       "--no-write", timeout=900)
            self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)
            steps = {s["name"]: s for s in json.loads(proc.stdout)["steps"]}
            for name in ("inventory", "gen", "crosscheck"):
                self.assertEqual(steps[name]["status"], "PASS", name)
            self.assertEqual(steps["audit"]["status"], "SKIP")
            self.assertEqual(steps["xcheck"]["status"], "SKIP")

    def test_undeclared_memory_in_corpus_is_refused(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-130-refused-") as td:
            project = self._sandbox(Path(td))
            config = project / "design.toml"
            config.write_text(config.read_text().replace(
                'memory_blackbox = ["mem"]', ""))
            gen = cli("gen", config)
            self.assertEqual(gen.returncode, 2, gen.stdout + gen.stderr)
            text = gen.stdout + gen.stderr
            self.assertIn("unsupported memory cell", text)
            self.assertTrue(any(cell in text
                                for cell in ("$memrd", "$memwr_v2")), text)
            inv = cli("inventory", config, "--json")
            self.assertEqual(inv.returncode, 2, inv.stdout + inv.stderr)

    def test_docs_record_boundary_and_non_claim(self):
        coverage = (ROOT / "docs/cell_coverage.md").read_text()
        for ctype in sorted(GOLDEN_MEMORY_CELLS):
            with self.subTest(cell=ctype):
                self.assertIn(f"`{ctype}`", coverage)
        self.assertIn("held-value", coverage)
        self.assertIn("memory_blackbox", coverage)
        signoff = (ROOT / "docs/SIGNOFF.md").read_text()
        self.assertIn("保持値の等価性", signoff)


if __name__ == "__main__":
    unittest.main()
