"""Issue #95 (P1): generic emitter word-level `let`s keep 30-cell images small.

stdlib unittest only.  The 30-stage 16-bit `$add` chain from the issue is built
in-process; no Yosys binary is needed.  Lean-dependent checks use the shared
``.lake`` cache and skip with an explicit reason when it is unavailable.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue95 -v
"""

from __future__ import annotations

import hashlib
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import emit_generic  # noqa: E402
from rtllink.emit_generic import _bin, _bv  # noqa: E402

W = 16
STAGES = 30
MAX_MODEL_BYTES = 1 << 20  # 1 MiB practical bound from issue #95


def _chain(stages: int = STAGES, width: int = W) -> dict:
    """The synthetic 16-bit `$add` chain + `$dff` of ``make_chain.py``."""
    a = list(range(width))
    rst, clk = [width], [width + 1]
    nextid = width + 2
    cells: dict[str, dict] = {}
    prev = a
    for i in range(stages):
        y = list(range(nextid, nextid + width))
        nextid += width
        cells[f"c{i}"] = {
            "type": "$add",
            "parameters": {
                "A_SIGNED": format(0, "032b"), "A_WIDTH": format(width, "032b"),
                "B_SIGNED": format(0, "032b"), "B_WIDTH": format(width, "032b"),
                "Y_WIDTH": format(width, "032b"),
            },
            "attributes": {"src": f"chain.sv:{i}.1-{i}.9"},
            "connections": {"A": prev, "B": a, "Y": y},
        }
        prev = y
    q = list(range(nextid, nextid + width))
    cells["r_out"] = {
        "type": "$dff",
        "parameters": {"WIDTH": format(width, "032b"),
                       "CLK_POLARITY": format(1, "032b")},
        "attributes": {"src": "chain.sv:r.1-r.9"},
        "connections": {"D": prev, "Q": q, "CLK": clk},
    }
    module = {
        "attributes": {"src": f"chain.sv:1.1-{stages + 10}.10"},
        "ports": {
            "clk_i": {"direction": "input", "bits": clk},
            "rst_ni": {"direction": "input", "bits": rst},
            "a_i": {"direction": "input", "bits": a},
            "o": {"direction": "output", "bits": q},
        },
        "cells": cells,
        "netnames": {
            "a_i": {"bits": a, "attributes": {"src": "chain.sv:1.1-1.9"}},
            "o": {"bits": q, "attributes": {"src": f"chain.sv:{stages + 10}.1-"
                                                   f"{stages + 10}.9"}},
        },
    }
    return {"creator": "synthetic", "modules": {"chain": module}}


def _wide_slice(signed: bool = False, width: int = 16,
                port_width: int = 32) -> dict:
    """A 16-bit `$add` on the *low* bits of a 32-bit input port, then `$dff`.

    ``_direct_word`` must not mistake this slice for the whole 32-bit word:
    doing so produces `HAdd (BitVec 32) (BitVec 16)` and breaks typechecking.
    """
    a = list(range(port_width))
    clk, rst = [port_width], [port_width + 1]
    y = list(range(port_width + 2, port_width + 2 + width))
    q = list(range(port_width + 2 + width, port_width + 2 + 2 * width))
    module = {
        "attributes": {"src": "wide.sv:1.1-5.10"},
        "ports": {
            "clk_i": {"direction": "input", "bits": clk},
            "rst_ni": {"direction": "input", "bits": rst},
            "a_i": {"direction": "input", "bits": a},
            "o": {"direction": "output", "bits": q},
        },
        "cells": {
            "c0": {
                "type": "$add",
                "parameters": {
                    "A_SIGNED": format(int(signed), "032b"),
                    "A_WIDTH": format(width, "032b"),
                    "B_SIGNED": format(int(signed), "032b"),
                    "B_WIDTH": format(width, "032b"),
                    "Y_WIDTH": format(width, "032b"),
                },
                "connections": {"A": a[:width], "B": a[:width], "Y": y},
            },
            "r_out": {
                "type": "$dff",
                "parameters": {"WIDTH": format(width, "032b"),
                               "CLK_POLARITY": format(1, "032b")},
                "connections": {"D": y, "Q": q, "CLK": clk},
            },
        },
        "netnames": {"a_i": {"bits": a}, "o": {"bits": q}},
    }
    return {"creator": "synthetic", "modules": {"chain": module}}


def cli(*args: object, timeout: int = 600) -> subprocess.CompletedProcess:
    env = dict(os.environ, PYTHONPATH=str(ROOT / "cli"), LAKE_JOBS="1")
    elan = str(Path.home() / ".elan" / "bin")
    if elan not in env.get("PATH", ""):
        env["PATH"] = f"{elan}:{env.get('PATH', '')}"
    return subprocess.run(
        [sys.executable, str(ROOT / "rtllink"), *map(str, args)],
        cwd=ROOT, env=env, capture_output=True, text=True, timeout=timeout,
    )


def _lake_ready() -> bool:
    if shutil.which("lake") is None:
        return False
    cache = Path(os.environ.get(
        "RTLLINK_SHARED_LAKE", "/tmp/opencode/rtllink-v030/.lake"))
    if not (ROOT / ".lake").exists() and cache.is_dir():
        (ROOT / ".lake").symlink_to(cache, target_is_directory=True)
    env = dict(os.environ)
    elan = str(Path.home() / ".elan" / "bin")
    if elan not in env.get("PATH", ""):
        env["PATH"] = f"{elan}:{env.get('PATH', '')}"
    try:
        proc = subprocess.run(["lean", "--version"], cwd=ROOT, env=env,
                              capture_output=True, text=True, timeout=30)
    except (OSError, subprocess.SubprocessError):
        return False
    return proc.returncode == 0


def sandbox(tmp: Path, image: Path) -> Path:
    """Private design whose netlist image is the generated chain."""
    design = Path(tmp) / "chain"
    for sub in ("data", "gen"):
        (design / sub).mkdir(parents=True, exist_ok=True)
    shutil.copy(image, design / "data/chain.json")
    digest = hashlib.sha256((design / "data/chain.json").read_bytes()).hexdigest()
    (design / "design.toml").write_text(f'''[design]
name = "chain"
emitter = "generic"
top = "chain"
sources = ["rtl/chain.sv"]
[clock]
ports = ["clk_i"]
[reset]
port = "rst_ni"
active_low = true
[lean]
spec = "Spec.lean"
model = "gen/Chain.lean"
[netlist]
image = "data/chain.json"
module = "chain"
sha256 = "{digest}"
yosys = "0.71+mock"
pipeline = "read_verilog -sv rtl/chain.sv; write_json data/chain.json"
[gen]
out = "gen/Chain.lean"
[crosscheck]
simulator = "python"
target = "generic"
vectors = 2
seed = 3
[audit]
enabled = false
[xcheck]
enabled = false
''', encoding="utf-8")
    return design


class Issue95Tests(unittest.TestCase):
    def test_chain30_generates_under_one_mib_with_one_let_per_cell(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-95-gen-") as tmp:
            image = Path(tmp) / "chain30.json"
            image.write_text(json.dumps(_chain()), encoding="utf-8")
            out = Path(tmp) / "Chain.lean"
            report = emit_generic.emit(image, out)
            self.assertTrue(report["ok"])
            self.assertEqual(report["cells"], STAGES + 1)
            size = out.stat().st_size
            self.assertLessEqual(size, MAX_MODEL_BYTES,
                                 f"model is {size} bytes (limit 1 MiB)")
            text = out.read_text(encoding="utf-8")
            self.assertIn(f"let w_c0 : BitVec {W} :=", text)
            self.assertIn(f"let w_c{STAGES - 1} : BitVec {W} :=", text)
            self.assertIn(f"(w_c{STAGES - 1})", text)
            self.assertNotIn("ofBoolListLE", text)
            self.assertEqual(text.count("let w_c0 :"), 1)
            self.assertEqual(text.count(f"let w_c{STAGES - 1} :"), 1)

            # A second emission must be byte-identical (`gen --check` contract).
            again = emit_generic.emit(image, out, check=True)
            self.assertTrue(again["ok"])
            self.assertEqual(out.read_text(encoding="utf-8"), text)

    def test_growth_is_linear_in_chain_length(self):
        sizes = []
        with tempfile.TemporaryDirectory(prefix="rtllink-95-scale-") as tmp:
            for stages in (5, 10, 20, STAGES):
                image = Path(tmp) / f"chain{stages}.json"
                image.write_text(json.dumps(_chain(stages)), encoding="utf-8")
                out = Path(tmp) / f"Chain{stages}.lean"
                self.assertTrue(emit_generic.emit(image, out)["ok"])
                sizes.append(out.stat().st_size)
        # Exponential inlining grew by roughly 2x per stage; word-level `let`s
        # grow linearly, so 30 stages must stay a small multiple of 5 stages.
        self.assertLess(sizes[-1], 10 * sizes[0], sizes)

    def test_bit_expressions_match_old_inlined_lowering(self):
        """Expanding the `let`s reproduces the old bit-for-bit expression.

        This needs no Lean: it pins the meaning of the chain independently of
        the crosscheck, so a regression in the lowering is caught everywhere.
        """
        stages, width = 3, 4
        with tempfile.TemporaryDirectory(prefix="rtllink-95-expand-") as tmp:
            image = Path(tmp) / "chain.json"
            image.write_text(json.dumps(_chain(stages, width)), encoding="utf-8")
            out = Path(tmp) / "Chain.lean"
            self.assertTrue(emit_generic.emit(image, out)["ok"])
            text = out.read_text(encoding="utf-8")

        defs = {m.group(1): m.group(2) for m in re.finditer(
            r"^  let (w_\w+) : BitVec \d+ := (.*)$", text, re.MULTILINE)}
        self.assertEqual(len(defs), stages)

        def expand(source: str) -> str:
            for _ in range(len(defs) + 3):
                before = source
                for name, expr in defs.items():
                    source = re.sub(
                        re.escape(f"({name}).getLsbD ") + r"(\d+)",
                        lambda m, e=expr: f"({e}).getLsbD {m.group(1)}", source)
                    source = re.sub(
                        re.escape(f"({name})") + r"(?!\.getLsbD)",
                        lambda m, e=expr: f"({e})", source)
                if source == before:
                    break
            return source

        got = expand(re.search(r"^    r_o := (.*)$", text,
                               re.MULTILINE).group(1))
        # Issue #145: the native emitter keeps word-level `$add` expressions
        # directly (no bit slices / ofBoolListLE); expanding the `let`s gives
        # the same left-associated addition chain as the old whole-word path.
        expr = "i.a_i"
        for _ in range(stages):
            expr = _bin("+", expr, "i.a_i")
        normalise = lambda value: value.replace("(", "").replace(")", "")
        self.assertEqual(normalise(got), normalise(expr))
        self.assertNotIn("ofBoolListLE", text)

    def test_chain30_typechecks_and_crosschecks(self):
        if not _lake_ready():
            self.skipTest("lake/lean unavailable: cannot typecheck the generated "
                          "model or run the generic crosscheck (issue #95)")
        with tempfile.TemporaryDirectory(prefix="rtllink-95-lean-") as tmp:
            image = Path(tmp) / "chain30.json"
            image.write_text(json.dumps(_chain()), encoding="utf-8")
            design = sandbox(Path(tmp), image)
            config = design / "design.toml"
            generated = cli("gen", config)
            self.assertEqual(generated.returncode, 0,
                             generated.stdout + generated.stderr)
            model = design / "gen/Chain.lean"
            self.assertLessEqual(model.stat().st_size, MAX_MODEL_BYTES)

            env = dict(os.environ, LAKE_JOBS="1")
            elan = str(Path.home() / ".elan" / "bin")
            if elan not in env.get("PATH", ""):
                env["PATH"] = f"{elan}:{env.get('PATH', '')}"
            proc = subprocess.run(
                ["lake", "env", "lean", str(model)], cwd=ROOT, env=env,
                capture_output=True, text=True, timeout=300)
            self.assertEqual(proc.returncode, 0, proc.stderr[-1000:])

            checked = cli("gen", config, "--check")
            self.assertEqual(checked.returncode, 0,
                             checked.stdout + checked.stderr)
            result = cli("crosscheck", config, "--json")
            self.assertEqual(result.returncode, 0,
                             result.stdout + result.stderr)
            payload = json.loads(result.stdout)
            self.assertTrue(payload["pass"], payload.get("failures"))
            self.assertEqual(payload["script"], "crosscheck/generic")
            self.assertEqual(payload["vectors"], 2)
            self.assertEqual(payload["checks"], 2)

    def test_low_bits_of_wide_port_keep_bit_level_lowering(self):
        """A 16-bit operand may be a slice of a 32-bit port (reviewer regression).

        Both the pre-fix emitter and this one typecheck and crosscheck on this
        image; the direct whole-word shortcut must not turn the 16-bit operand
        into the enclosing 32-bit word.
        """
        if not _lake_ready():
            self.skipTest("lake/lean unavailable: cannot typecheck the generated "
                          "model or run the generic crosscheck (issue #95)")
        for signed in (False, True):
            with self.subTest(signed=signed):
                with tempfile.TemporaryDirectory(
                        prefix="rtllink-95-wide-") as tmp:
                    image = Path(tmp) / "wide.json"
                    image.write_text(json.dumps(_wide_slice(signed)),
                                     encoding="utf-8")
                    design = sandbox(Path(tmp), image)
                    config = design / "design.toml"
                    generated = cli("gen", config)
                    self.assertEqual(generated.returncode, 0,
                                     generated.stdout + generated.stderr)
                    model = design / "gen/Chain.lean"
                    text = model.read_text(encoding="utf-8")
                    operand = re.search(
                        r"^  let w_c0 : BitVec 16 := (.*)$", text,
                        re.MULTILINE).group(1)
                    # Issue #145: a low slice of a wider port stays a native
                    # BitVec.extractLsb' slice (not the full 32-bit word and
                    # not ofBoolListLE).
                    self.assertIn("BitVec.extractLsb' 0 16 (i.a_i)", operand)
                    self.assertNotIn("i.a_i +", operand)
                    self.assertNotIn("ofBoolListLE", operand)

                    env = dict(os.environ, LAKE_JOBS="1")
                    elan = str(Path.home() / ".elan" / "bin")
                    if elan not in env.get("PATH", ""):
                        env["PATH"] = f"{elan}:{env.get('PATH', '')}"
                    proc = subprocess.run(
                        ["lake", "env", "lean", str(model)], cwd=ROOT, env=env,
                        capture_output=True, text=True, timeout=300)
                    self.assertEqual(proc.returncode, 0, proc.stderr[-1000:])
                    result = cli("crosscheck", config, "--json")
                    self.assertEqual(result.returncode, 0,
                                     result.stdout + result.stderr)
                    payload = json.loads(result.stdout)
                    self.assertTrue(payload["pass"], payload.get("failures"))

    def test_existing_fixtures_keep_their_generic_contract(self):
        """The `let` change must not alter the small my_ctrl / all_cells paths."""
        for name in ("my_ctrl", "all_cells"):
            with self.subTest(fixture=name):
                image = ROOT / "tests/fixtures/generic" / f"{name}.json"
                with tempfile.TemporaryDirectory(
                        prefix=f"rtllink-95-{name}-") as tmp:
                    out = Path(tmp) / "Model.lean"
                    report = emit_generic.emit(image, out)
                    self.assertTrue(report["ok"])
                    text = out.read_text(encoding="utf-8")
                    self.assertIsNotNone(
                        re.search(r"^  let w_\w+ : BitVec \d+ := ", text,
                                  re.MULTILINE))
                    self.assertIn("def step (s : GState) (i : Input)", text)
                    self.assertIn("def out (s : GState) (i : Input)", text)
                    self.assertIn("def init : GState", text)
                    self.assertIn("def probe (s : GState) (i : Input)", text)


if __name__ == "__main__":
    unittest.main()
