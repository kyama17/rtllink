"""Issue #102 regression: external RTL dogfood + one-command distribution.

Three independent projects under ``tests/fixtures/dogfood/`` are copied to a
temporary directory outside the checkout and the full CLI chain runs there:

    init -> synth -> spec --sva -> audit --auto-mutants -> check
          -> signoff --gate -> verify-signoff

Lean-dependent assertions skip when ``lake env lean`` is unavailable, but the
CLI exit codes, generated artifacts, report and sign-off digest are always
checked.  The bundled five examples are asserted byte-identical throughout.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue102 -v
"""

from __future__ import annotations

import hashlib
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

from rtllink import yosys as yosys_mod  # noqa: E402
from tests.test_version import EXPECTED as VERSION  # noqa: E402

DOGFOOD = ROOT / "tests/fixtures/dogfood"
PROJECTS = (
    # (fixture dir, display name, --top, emitted model module)
    ("axi_lite_slave", "axi-lite-slave", "axi_lite_slave", "AxiLiteSlave"),
    ("spi_ctrl", "spi-ctrl", "spi_ctrl", "SpiCtrl"),
    ("sram_memctrl", "sram-memctrl", "sram_memctrl", "SramMemctrl"),
)
BUNDLED = ("prim_fifo_sync", "prim_arbiter_ppc", "prim_fifo_async",
           "skid_buffer_x", "prim_arbiter_wide")
DESIGN_KEYS = ("inventory", "gen", "crosscheck", "audit")


def sha256(path: Path) -> str:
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


def _lean_ready() -> bool:
    return yosys_mod.lean_available()


def _sandbox(tmp: Path, fixture: str, name: str, top: str,
             model: str) -> tuple[Path, Path]:
    """`init` for real, then populate the project from checked-in fixtures."""
    fix = DOGFOOD / fixture
    project = tmp / name
    made = cli("init", project, "--top", top)
    assert made.returncode == 0, made.stdout + made.stderr
    for sub in ("rtl", "data", "gen", "audit/mutants"):
        assert (project / sub).is_dir(), sub
    assert "module " + top in (project / "rtl" / f"{top}.sv").read_text()

    shutil.copyfile(fix / "design.toml", project / "design.toml")
    shutil.copyfile(fix / "contract.json", project / "contract.json")
    shutil.copyfile(fix / "spec.sva", project / "spec.sva")
    for rtl in (fix / "rtl").glob("*.sv"):
        shutil.copyfile(rtl, project / "rtl" / rtl.name)
    shutil.copyfile(fix / "netlist.json", project / "data" / f"{top}.json")
    shutil.copyfile(fix / "gen" / f"{model}.lean",
                    project / "gen" / f"{model}.lean")
    for mutant in (fix / "audit/mutants").glob("indep_*.lean"):
        shutil.copyfile(mutant, project / "audit/mutants" / mutant.name)
    return project, fix


class FixtureIntegrityTests(unittest.TestCase):
    def test_netlist_pins_and_generator_are_byte_stable(self):
        check = subprocess.run([sys.executable, str(DOGFOOD / "gen_netlists.py"),
                                "--check"], cwd=ROOT, capture_output=True,
                               text=True, timeout=60)
        self.assertEqual(check.returncode, 0, check.stdout + check.stderr)
        for fixture, _name, top, _model in PROJECTS:
            with self.subTest(fixture=fixture):
                image = DOGFOOD / fixture / "netlist.json"
                config = (DOGFOOD / fixture / "design.toml").read_text()
                self.assertIn(f'sha256 = "{sha256(image)}"', config)
                self.assertIn(f'image = "data/{top}.json"', config)
                self.assertIn('backend = "bv_decide"', config)
                self.assertIn('target = "generic"', config)

                contract = json.loads(
                    (DOGFOOD / fixture / "contract.json").read_text())
                self.assertEqual(contract["signoff"]["required_steps"],
                                 list(DESIGN_KEYS))
                self.assertEqual(
                    contract["signoff"]["required_independent_mutants"], 1)
                self.assertTrue(contract["non_claims"])
                self.assertEqual(len(list((DOGFOOD / fixture / "audit/mutants")
                                          .glob("indep_*.lean"))), 1)

    def test_generated_model_is_std_only_and_path_independent(self):
        """Issue #102: no mathlib import and no absolute path in golden files."""
        for fixture, _name, top, model in PROJECTS:
            with self.subTest(fixture=fixture):
                outputs: list[bytes] = []
                for index in range(2):
                    with tempfile.TemporaryDirectory(
                            prefix=f"rtllink-issue102-gen{index}-") as tmp:
                        design = Path(tmp) / "project"
                        (design / "data").mkdir(parents=True)
                        shutil.copyfile(DOGFOOD / fixture / "design.toml",
                                        design / "design.toml")
                        shutil.copyfile(DOGFOOD / fixture / "netlist.json",
                                        design / "data" / f"{top}.json")
                        proc = cli("gen", design / "design.toml")
                        self.assertEqual(proc.returncode, 0,
                                         proc.stdout + proc.stderr)
                        raw = (design / "gen" / f"{model}.lean").read_bytes()
                        outputs.append(raw)
                        text = raw.decode("utf-8")
                        self.assertIn("import Std\n", text)
                        self.assertNotIn("import Mathlib", text)
                        self.assertNotIn(tmp, text)
                self.assertEqual(outputs[0], outputs[1])

    def test_yosys_test_double_is_fixture_only(self):
        double = DOGFOOD / "bin/yosys"
        self.assertTrue(double.is_file())
        self.assertTrue(os.access(double, os.X_OK))
        text = double.read_text()
        self.assertIn("test double", text)
        self.assertIn("RTLLINK_DOGFOOD_IMAGE", text)

    def test_bundled_examples_are_untouched(self):
        # Issue #135: adding cells to the single source changes the derived
        # `-- accepted cells:` header of generic models.  That line is the
        # only permitted drift; image SHA pins, digests, lowering bytes and
        # version strings stay byte-frozen.
        diff = subprocess.run(
            ["git", "diff", "--name-only", "HEAD", "--", "examples",
             "lean/RTLLink"], cwd=ROOT, capture_output=True, text=True)
        self.assertEqual(diff.returncode, 0, diff.stdout + diff.stderr)
        for rel in diff.stdout.splitlines():
            if not rel:
                continue
            with self.subTest(regenerated=rel):
                old = subprocess.run(["git", "show", f"HEAD:{rel}"], cwd=ROOT,
                                     capture_output=True, text=True)
                self.assertEqual(old.returncode, 0, old.stderr)
                before = old.stdout.splitlines()
                after = (ROOT / rel).read_text(encoding="utf-8").splitlines()
                self.assertEqual(len(before), len(after), rel)
                for i, (a, b) in enumerate(zip(before, after)):
                    if a.startswith("-- accepted cells:"):
                        self.assertTrue(b.startswith("-- accepted cells:"), rel)
                    else:
                        self.assertEqual(a, b, f"{rel}:{i + 1}")
        for name in BUNDLED:
            with self.subTest(example=name):
                proc = cli("gen", ROOT / "examples" / name / "design.toml",
                           "--check")
                self.assertEqual(proc.returncode, 0, proc.stdout + proc.stderr)


class PipelineTests(unittest.TestCase):
    @unittest.skipUnless(_lean_ready(), "lake env lean unavailable")
    def test_all_three_projects_pass_the_full_chain(self):
        for fixture, name, top, model in PROJECTS:
            with self.subTest(project=fixture):
                with tempfile.TemporaryDirectory(
                        prefix="rtllink-issue102-") as tmp:
                    project, fix = _sandbox(Path(tmp), fixture, name, top, model)
                    config = project / "design.toml"
                    image = DOGFOOD / fixture / "netlist.json"
                    env = {"RTLLINK_DOGFOOD_IMAGE": str(image),
                           "PATH": f"{DOGFOOD / 'bin'}:{os.environ.get('PATH', '')}"}

                    # 1. synth: real CLI path, hermetic netlist placement.
                    pin = cli("synth", config, "--json", env=env)
                    self.assertEqual(pin.returncode, 0,
                                     pin.stdout + pin.stderr)
                    result = json.loads(pin.stdout)
                    self.assertEqual(result["sha256"], sha256(image))
                    self.assertEqual(result["module"], top)
                    self.assertEqual(sha256(project / "data" / f"{top}.json"),
                                     result["sha256"])

                    # 2. spec --sva: Lean + vacuity + mutants, backend pinned.
                    spec = cli("spec", "--sva", project / "spec.sva",
                               "--config", config, "--json")
                    self.assertEqual(spec.returncode, 0,
                                     spec.stdout + spec.stderr)
                    manifest = json.loads(spec.stdout)
                    self.assertEqual(manifest["kind"], "rtllink.sva-spec")
                    self.assertIn('backend = "bv_decide"', config.read_text())
                    for item in manifest["generated"]:
                        self.assertEqual(sha256(project / item["path"]),
                                         item["sha256"], item["path"])
                    self.assertEqual(len(list(
                        (project / "audit/mutants").glob("indep_*.lean"))), 1)

                    # 3. audit --auto-mutants: real Lean kernel, every mutant
                    # must be killed; auto_* + indep_* + sva_* all join.
                    audit = cli("audit", config, "--auto-mutants", "--json")
                    self.assertEqual(audit.returncode, 0,
                                     audit.stdout + audit.stderr)
                    checked = json.loads(audit.stdout)
                    self.assertEqual(checked["status"], "PASS")
                    self.assertEqual(checked["vacuity_status"], "OK")
                    self.assertEqual(checked["mutants_killed"],
                                     checked["mutants_evaluated"])
                    self.assertGreater(checked["mutants_evaluated"], 0)
                    auto = checked["auto_mutants"]
                    self.assertEqual(set(auto["operators"]),
                                     {"mux_branch_invert", "compare_change",
                                      "mask_drop", "reset_drop"})
                    self.assertGreater(auto["expected_kills"], 0)
                    self.assertTrue((project / "audit/auto_mutants.json").is_file())
                    self.assertTrue(any(m["author"] == "independent"
                                        for m in checked["mutants"]))

                    # 4. check: inventory/gen/crosscheck/audit, xcheck SKIP.
                    check = cli("check", config, "--json")
                    self.assertEqual(check.returncode, 0,
                                     check.stdout + check.stderr)
                    report = json.loads(check.stdout)
                    self.assertEqual(report["exit_code"], 0)
                    steps = {s["name"]: s for s in report["steps"]}
                    for step in DESIGN_KEYS:
                        self.assertEqual(steps[step]["status"], "PASS", step)
                        self.assertTrue(steps[step]["detail"], step)
                    self.assertEqual(steps["xcheck"]["status"], "SKIP")
                    self.assertTrue((project / "report.json").is_file())
                    self.assertEqual(report["summary"]["PASS"], 4)

                    # 5. signoff --gate + 6. verify-signoff (no Lean).
                    signed = cli("signoff", config, "--gate", "--json")
                    self.assertEqual(signed.returncode, 0,
                                     signed.stdout + signed.stderr)
                    document = json.loads(signed.stdout)
                    self.assertEqual(document["assessment"]["result"], "PASS")
                    digest = document["digest"]
                    manifest = project / "signoff.json"
                    self.assertEqual(json.loads(manifest.read_text())["digest"],
                                     digest)

                    verified = cli("verify-signoff", manifest, "--json")
                    self.assertEqual(verified.returncode, 0,
                                     verified.stdout + verified.stderr)
                    verdict = json.loads(verified.stdout)
                    self.assertEqual(verdict["assessment"]["result"], "PASS")
                    self.assertEqual(verdict["assessment"]["reasons"], [])

                    # Generated model is byte-identical to the fixture golden.
                    gen_check = cli("gen", config, "--check")
                    self.assertEqual(gen_check.returncode, 0,
                                     gen_check.stdout + gen_check.stderr)
                    self.assertEqual(sha256(project / "gen" / f"{model}.lean"),
                                     sha256(fix / "gen" / f"{model}.lean"))

    def test_standalone_layout_keeps_inputs_outside_the_checkout(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-issue102-layout-") as tmp:
            project, _fix = _sandbox(Path(tmp), "spi_ctrl", "spi-ctrl",
                                     "spi_ctrl", "SpiCtrl")
            self.assertFalse((Path(tmp) / "pyproject.toml").exists())
            self.assertFalse((Path(tmp) / "lean-toolchain").exists())
            self.assertTrue((project / "design.toml").is_file())
            self.assertNotIn("lean-toolchain", [p.name for p in Path(tmp).iterdir()])


class DistributionTests(unittest.TestCase):
    def test_pyproject_metadata_and_version_are_unchanged(self):
        data = tomllib.loads((ROOT / "pyproject.toml").read_text())
        meta = data["project"]
        self.assertEqual(meta["version"], VERSION)
        self.assertEqual(meta["name"], "rtllink")
        self.assertEqual(meta["readme"],
                         {"file": "README.md", "content-type": "text/markdown"})
        self.assertTrue(any("Apache" in c for c in meta["classifiers"]))
        self.assertTrue(any("3.9" in c for c in meta["classifiers"]))
        self.assertIn("Homepage", meta["urls"])
        self.assertIn("verilog", meta["keywords"])
        self.assertEqual(data["project"]["scripts"]["rtllink"],
                         "rtllink.cli:main")
        self.assertIn("NOTICE", list(data["tool"]["setuptools"]["data-files"]
                                     ["share/doc/rtllink"]))
        manifest = (ROOT / "MANIFEST.in").read_text()
        self.assertIn("include LICENSE NOTICE", manifest)
        self.assertIn("recursive-include lean", manifest)

    def test_publish_workflows_exist_and_are_fail_closed(self):
        publish = (ROOT / ".github/workflows/publish-pypi.yml").read_text()
        self.assertIn('tags:', publish)
        self.assertIn('"v*"', publish)
        self.assertIn("python -m build", publish)
        self.assertIn("twine check", publish)
        self.assertIn("pypa/gh-action-pypi-publish@release/v1", publish)
        self.assertIn("id-token: write", publish)
        self.assertIn("trusted publishing", publish.lower())
        container = (ROOT / ".github/workflows/docker-ghcr.yml").read_text()
        self.assertIn("ghcr.io/kyama17/rtllink", container)
        self.assertIn("packages: write", container)
        self.assertIn("docker/build-push-action@v6", container)
        self.assertIn("push: true", container)
        ignored = (ROOT / ".dockerignore").read_text()
        self.assertIn(".lake", ignored)
        self.assertIn(".git", ignored)

    def test_docs_describe_dogfood_and_unpublished_release(self):
        readme = (ROOT / "README.md").read_text()
        self.assertIn("## Dogfooding rtllink (issue #102)", readme)
        self.assertIn("python -m pip install rtllink", readme)
        self.assertIn("ghcr.io/kyama17/rtllink", readme)
        self.assertIn("publication has been performed", readme)
        plan = ROOT / "docs/plans/issue-102-dogfood-dist.md"
        self.assertTrue(plan.is_file())
        self.assertIn("7647506366", plan.read_text())


if __name__ == "__main__":
    unittest.main()
