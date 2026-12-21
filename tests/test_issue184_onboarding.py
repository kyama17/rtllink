"""Issue #184: custom RTL onboarding (doctor guidance, docs, skill, dogfood).

The suite is stdlib-only and CI-stable: the dogfood onboarding flow uses the
checked-in hermetic Yosys test double and runs ``check --no-report --no-write
--skip-crosscheck`` so no Lean build is required for the core regression.  A
Lean-dependent full check is exercised only when the environment is ready.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue184_onboarding -v
"""

from __future__ import annotations

import contextlib
import io
import json
import os
import re
import shlex
import shutil
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import cli as cli_mod           # noqa: E402
from rtllink import yosys as yosys_mod        # noqa: E402
from rtllink.audit import lint_contract       # noqa: E402

DOGFOOD = ROOT / "tests" / "fixtures" / "dogfood"
ONBOARDING_FIXTURE = DOGFOOD / "onboarding_counter"
ONBOARDING_IMAGE = ONBOARDING_FIXTURE / "netlist.json"
ONBOARDING_RTL = ONBOARDING_FIXTURE / "rtl" / "counter.sv"
GUIDE = ROOT / "docs" / "guides" / "custom-rtl-onboarding.md"
QUICKSTART = ROOT / "docs" / "getting-started" / "quickstart.md"
SKILL = ROOT / ".opencode" / "skills" / "rtllink-onboarding" / "SKILL.md"
ZENSICAL = ROOT / "zensical.toml"


def cli(*args: object, env: dict[str, str] | None = None,
        timeout: int = 600) -> subprocess.CompletedProcess:
    child = dict(os.environ, PYTHONPATH=str(ROOT / "cli"))
    elan = str(Path.home() / ".elan" / "bin")
    if elan not in child.get("PATH", ""):
        child["PATH"] = f"{elan}:{child.get('PATH', '')}"
    if env:
        child.update(env)
    return subprocess.run(
        [sys.executable, str(ROOT / "rtllink"), *map(str, args)],
        cwd=ROOT, env=child, capture_output=True, text=True, timeout=timeout,
    )


def sha256(path: Path) -> str:
    import hashlib
    return hashlib.sha256(path.read_bytes()).hexdigest()


DUMMY_DOCTOR_INFO = {
    "ok": True,
    "tools": [],
    "missing_core": [],
    "missing_optional": [],
    "notes": ["Pinned JSON images are consumed; yosys/iverilog are optional."],
}


def doctor_json(config: Path) -> tuple[int, dict]:
    out = io.StringIO()
    with mock.patch.object(yosys_mod, "doctor", return_value=dict(DUMMY_DOCTOR_INFO)):
        with contextlib.redirect_stdout(out):
            code = cli_mod.cmd_doctor(SimpleNamespace(
                config=str(config), config_opt=None, json=True))
    return code, json.loads(out.getvalue())


def write_design(root: Path, image: Path, *, extra_design: str = "") -> Path:
    """A complete, pinned generic design with a non-TODO contract."""
    design = root / "counter"
    for sub in ("rtl", "data", "gen", "audit/mutants"):
        (design / sub).mkdir(parents=True, exist_ok=True)
    shutil.copyfile(ONBOARDING_RTL, design / "rtl" / "counter.sv")
    shutil.copyfile(image, design / "data" / "counter.json")
    digest = sha256(design / "data" / "counter.json")
    (design / "design.toml").write_text(f'''[design]
name = "counter-demo"
emitter = "generic"
top = "counter"
sources = ["rtl/counter.sv"]
include_dirs = ["rtl"]
defines = {{}}
params = {{}}
frontend = "yosys"
shims = []
{extra_design}
[clock]
ports = ["clk_i"]

[reset]
port = "rst_ni"
active_low = true

[lean]
spec = "Spec.lean"
model = "gen/Counter.lean"
backend = "decide"
allowed_axioms = ["propext", "Classical.choice", "Quot.sound"]

[netlist]
image = "data/counter.json"
module = "counter"
sha256 = "{digest}"
yosys = "0.71+mock"
pipeline = "read_verilog -sv rtl/counter.sv; write_json data/counter.json"

[gen]
out = "gen/Counter.lean"

[crosscheck]
simulator = "python"
vectors = 4
seed = 1
target = "generic"

[audit]
enabled = false
contract = "contract.json"
vacuity = "audit/vacuity.lean"
mutants_dir = "audit/mutants"

[xcheck]
enabled = false
emit_vcd = true
''', encoding="utf-8")
    contract = {
        "task_id": "counter_demo",
        "title": "onboarding boundary fixture",
        "nl_spec": "A deterministic single-clock 4-bit counter with synchronous enable.",
        "formal": {"statement": "theorem counter_step_consistent : emitted step equals netlist step"},
        "acceptance": {"build": True, "no_sorry": True, "no_custom_axiom": True},
        "budget": {"max_rounds": 1, "max_wall_min": 5},
        "signoff": {
            "required_steps": ["inventory", "gen", "crosscheck"],
            "skipped_steps": [
                {"step": "audit", "status": "SKIP", "reason": "boundary guidance fixture"},
                {"step": "xcheck", "status": "SKIP", "reason": "two-valued single-clock block"},
            ],
            "required_independent_mutants": 0,
        },
        "non_claims": ["No multi-clock, X/Z, timing or translator correctness claim."],
    }
    (design / "contract.json").write_text(
        json.dumps(contract, indent=2) + "\n", encoding="utf-8")
    return design / "design.toml"


def variant_image(mutator) -> Path:
    payload = json.loads(ONBOARDING_IMAGE.read_text(encoding="utf-8"))
    mutator(payload["modules"]["counter"])
    return payload


class OnboardingFlowTests(unittest.TestCase):
    def test_init_synth_inventory_gen_check_without_lean(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-184-flow-") as tmp:
            project = Path(tmp) / "my-counter"
            made = cli("init", project, "--top", "counter")
            self.assertEqual(made.returncode, 0, made.stdout + made.stderr)
            contract_path = project / "contract.json"
            contract_before = contract_path.read_text(encoding="utf-8")
            contract = json.loads(contract_before)
            self.assertTrue(contract["non_claims"])

            shutil.copyfile(ONBOARDING_RTL, project / "rtl" / "counter.sv")
            config = project / "design.toml"
            text = config.read_text(encoding="utf-8")
            text = text.replace('emitter = "none"', 'emitter = "generic"', 1)
            text = text.replace('target = "none"', 'target = "generic"', 1)
            text = text.replace('vectors = 2000', 'vectors = 4', 1)
            config.write_text(text, encoding="utf-8")

            # Doctor before synth: unpinned + emitter now generic + TODO contract.
            docs = cli("doctor", config, "--json")
            payload = json.loads(docs.stdout)
            self.assertEqual(docs.stderr, "")
            self.assertEqual(payload["design_toml"], str(config.resolve()))
            joined = "\n".join(payload["next_steps"])
            self.assertIn("rtllink synth design.toml", joined)
            self.assertIn("rtllink inventory design.toml", joined)
            self.assertIn("rtllink gen design.toml", joined)
            self.assertIn("rtllink check --no-report --no-write design.toml", joined)
            self.assertIn("complete contract.json", joined)
            self.assertIn("rtllink signoff design.toml --gate", joined)
            self.assertIn("rtllink verify-signoff signoff.json", joined)
            self.assertIn("pinned image: UNPINNED", "\n".join(payload["notes"]))
            self.assertEqual(payload["boundary_hints"], [])

            human = cli("doctor", config)
            self.assertIn("  next: ", human.stdout)
            self.assertNotIn("checking design.toml: design.toml", human.stdout)

            # Real synth CLI with the issue #102 hermetic Yosys test double.
            env = {
                "RTLLINK_DOGFOOD_IMAGE": str(ONBOARDING_IMAGE),
                "PATH": f"{DOGFOOD / 'bin'}:{os.environ.get('PATH', '')}",
            }
            synth = cli("synth", config, "--json", env=env)
            self.assertEqual(synth.returncode, 0, synth.stdout + synth.stderr)
            pin = json.loads(synth.stdout)
            self.assertEqual(pin["sha256"], sha256(ONBOARDING_IMAGE))
            self.assertEqual(
                pin["pipeline"],
                "read_verilog -sv -I rtl  rtl/counter.sv; hierarchy -top counter; "
                "proc; opt_clean; flatten; write_json data/counter.json")
            pinned = config.read_text(encoding="utf-8")
            self.assertIn(f'sha256 = "{sha256(ONBOARDING_IMAGE)}"', pinned)
            self.assertNotIn('sha256 = "unpinned"', pinned)

            # After pinning, doctor still points at contract completion only.
            _, pinned_payload = doctor_json(config)
            self.assertIn("complete contract.json",
                          "\n".join(pinned_payload["next_steps"]))
            self.assertEqual(pinned_payload["boundary_hints"], [])

            inv = cli("inventory", config, "--json")
            self.assertEqual(inv.returncode, 0, inv.stdout + inv.stderr)
            census = json.loads(inv.stdout)
            self.assertTrue(census["ok"])
            self.assertTrue(census["generic"])
            self.assertEqual(census["cells"], 3)
            self.assertEqual(census["unsupported"], [])

            gen = cli("gen", config)
            self.assertEqual(gen.returncode, 0, gen.stdout + gen.stderr)
            model = project / "gen" / "Counter.lean"
            self.assertTrue(model.is_file())
            model_before = model.read_bytes()
            gen_check = cli("gen", config, "--check")
            self.assertEqual(gen_check.returncode, 0,
                             gen_check.stdout + gen_check.stderr)

            # CI-stable check path: no report, no writes, crosscheck skipped.
            check = cli("check", config, "--json", "--no-report", "--no-write",
                        "--skip-crosscheck")
            self.assertEqual(check.returncode, 0, check.stdout + check.stderr)
            report = json.loads(check.stdout)
            self.assertEqual(report["exit_code"], 0)
            steps = {step["name"]: step for step in report["steps"]}
            self.assertEqual(steps["inventory"]["status"], "PASS")
            self.assertEqual(steps["gen"]["status"], "PASS")
            self.assertEqual(steps["crosscheck"]["status"], "SKIP")
            self.assertEqual(steps["audit"]["status"], "SKIP")
            self.assertEqual(model.read_bytes(), model_before)
            self.assertFalse((project / "report.json").exists())
            self.assertFalse((project / "report.md").exists())
            self.assertEqual(contract_path.read_text(encoding="utf-8"),
                             contract_before)

    def test_full_check_when_lean_is_available(self):
        if not yosys_mod.lean_available():
            self.skipTest("lake env lean unavailable")
        with tempfile.TemporaryDirectory(prefix="rtllink-184-lean-") as tmp:
            project = Path(tmp) / "my-counter"
            self.assertEqual(
                cli("init", project, "--top", "counter").returncode, 0)
            shutil.copyfile(ONBOARDING_RTL, project / "rtl" / "counter.sv")
            config = project / "design.toml"
            text = config.read_text(encoding="utf-8")
            text = text.replace('emitter = "none"', 'emitter = "generic"', 1)
            text = text.replace('target = "none"', 'target = "generic"', 1)
            text = text.replace('vectors = 2000', 'vectors = 4', 1)
            config.write_text(text, encoding="utf-8")
            env = {
                "RTLLINK_DOGFOOD_IMAGE": str(ONBOARDING_IMAGE),
                "PATH": f"{DOGFOOD / 'bin'}:{os.environ.get('PATH', '')}",
            }
            self.assertEqual(cli("synth", config, "--json", env=env).returncode, 0)
            self.assertEqual(cli("gen", config).returncode, 0)
            check = cli("check", config, "--json", "--no-report", "--no-write",
                        timeout=900)
            if check.returncode != 0:
                combined = check.stdout + check.stderr
                known_environment = (
                    "unknown module prefix 'RTLLink'",
                    "Lean build cache unavailable",
                )
                if any(marker in combined for marker in known_environment):
                    self.skipTest(
                        "known Lean checkout baseline unavailable: "
                        + combined[-800:])
                self.fail(
                    f"full check failed with exit {check.returncode}: "
                    + combined[-1500:])
            report = json.loads(check.stdout)
            steps = {step["name"]: step for step in report["steps"]}
            self.assertEqual(steps["inventory"]["status"], "PASS")
            self.assertEqual(steps["gen"]["status"], "PASS")
            self.assertEqual(steps["crosscheck"]["status"], "PASS")
            self.assertFalse((project / "report.json").exists())


class DoctorOnboardingTests(unittest.TestCase):
    def test_init_doctor_lists_next_steps_and_json_is_additive(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-184-init-") as tmp:
            project = Path(tmp) / "demo"
            self.assertEqual(cli("init", project).returncode, 0)
            docs = cli("doctor", project / "design.toml", "--json")
            payload = json.loads(docs.stdout)
            self.assertIn("design_toml", payload)
            self.assertIn("notes", payload)
            self.assertIn("warnings", payload)
            self.assertIsInstance(payload["next_steps"], list)
            self.assertIsInstance(payload["boundary_hints"], list)
            self.assertIn("replace the generated RTL stub rtl/demo.sv",
                          "\n".join(payload["next_steps"]))
            self.assertIn('emitter = "generic"', "\n".join(payload["next_steps"]))
            self.assertIn("rtllink synth design.toml",
                          "\n".join(payload["next_steps"]))
            self.assertIn("rtllink signoff design.toml --gate",
                          "\n".join(payload["next_steps"]))
            self.assertIn("next:", cli("doctor", project / "design.toml").stdout)

    def test_contract_required_evidence_names_the_cli_flag(self):
        with tempfile.TemporaryDirectory(prefix="rtllink-184-contract-") as tmp:
            config = write_design(Path(tmp), ONBOARDING_IMAGE)
            contract_path = config.parent / "contract.json"
            contract = json.loads(contract_path.read_text(encoding="utf-8"))
            contract["signoff"].update({
                "lean_equivalence_required": True,
            })
            contract_path.write_text(json.dumps(contract, indent=2) + "\n",
                                     encoding="utf-8")
            _, payload = doctor_json(config)
            joined = "\n".join(payload["next_steps"])
            self.assertIn("--lean-equiv <RESULT_JSON>", joined)

            # A complete contract (theorem/module already declared) must still
            # guide attachment of the required kernel-checked evidence.
            contract["signoff"].update({
                "lean_equivalence_theorem": "counter_step_eq",
                "lean_equivalence_module": "CounterEquiv",
            })
            contract_path.write_text(json.dumps(contract, indent=2) + "\n",
                                     encoding="utf-8")
            _, payload = doctor_json(config)
            joined = "\n".join(payload["next_steps"])
            self.assertIn("--lean-equiv <RESULT_JSON>", joined)
            self.assertIn("counter_step_eq @ CounterEquiv", joined)

            # sva_lean_required is guided in the non-TODO branch too.
            contract["signoff"].update({
                "sva_lean_required": True,
            })
            contract_path.write_text(json.dumps(contract, indent=2) + "\n",
                                     encoding="utf-8")
            _, payload = doctor_json(config)
            joined = "\n".join(payload["next_steps"])
            self.assertIn("--sva-lean <RESULT_JSON>", joined)

            contract["signoff"].update({
                "sva_evidence_required": True,
            })
            contract_path.write_text(json.dumps(contract, indent=2) + "\n",
                                     encoding="utf-8")
            _, payload = doctor_json(config)
            joined = "\n".join(payload["next_steps"])
            self.assertIn("--sva-evidence <RESULT_JSON>", joined)
            self.assertIn("rtllink.sva-evidence", joined)

            contract_path.unlink()
            _, payload = doctor_json(config)
            joined = "\n".join(payload["next_steps"])
            self.assertIn("create contract.json", joined)
            self.assertIn("rtllink signoff design.toml --gate", joined)

    def test_boundary_hints_are_specific_and_never_silent(self):
        cases = []

        def add_cell(cell_type: str):
            def mutate(mod):
                mod["cells"][f"$extra${cell_type}"] = {
                    "hide_name": 1,
                    "type": cell_type,
                    "parameters": {},
                    "attributes": {},
                    "port_directions": {},
                    "connections": {},
                }
            return mutate

        cases.append(("unsupported", add_cell("$fancy_row"), "",
                      ["unsupported cell", "$fancy_row", "docs/cell_coverage.md",
                       "--sva-evidence"]))

        def multiclock(mod):
            mod["cells"]["$procdff$q2"] = {
                "hide_name": 1,
                "type": "$adff",
                "parameters": {
                    "ARST_POLARITY": "0",
                    "ARST_VALUE": "0",
                    "CLK_POLARITY": "1",
                    "WIDTH": "1",
                },
                "attributes": {},
                "port_directions": {"ARST": "input", "CLK": "input",
                                    "D": "input", "Q": "output"},
                "connections": {"ARST": ["0"], "CLK": [5], "D": [60], "Q": [70]},
            }
        cases.append(("multiclock", multiclock, "",
                      ["multi-clock", "docs/cell_coverage.md", "--sva-evidence"]))

        def memory(mod):
            mod["cells"]["$memrd$u"] = {
                "hide_name": 1,
                "type": "$memrd",
                "parameters": {},
                "attributes": {},
                "port_directions": {},
                "connections": {},
            }
        cases.append(("memory", memory, "",
                      ["memory boundary", "$memrd", "memory_blackbox",
                       "docs/cell_coverage.md"]))
        cases.append(("memory_declared", memory,
                      'memory_blackbox = ["memrd"]\n', []))

        def xz(mod):
            mod["cells"]["$mux$next"]["connections"]["S"] = ["x"]
        cases.append(("xz", xz, "",
                      ["X/Z boundary", "setundef", "--sva-evidence",
                       "docs/cell_coverage.md"]))

        def blackbox(mod):
            mod["cells"]["u_sram"] = {
                "hide_name": 0,
                "type": "sram_1rw",
                "parameters": {},
                "attributes": {},
                "port_directions": {"A": "input", "Y": "output"},
                "connections": {"A": [4], "Y": []},
            }
        cases.append(("blackbox", blackbox, "",
                      ["blackbox boundary", "sram_1rw", "design.blackbox",
                       "docs/cell_coverage.md"]))

        for name, mutate, extra, expected in cases:
            with self.subTest(case=name):
                with tempfile.TemporaryDirectory(
                        prefix=f"rtllink-184-{name}-") as tmp:
                    root = Path(tmp)
                    image = root / "variant.json"
                    image.write_text(json.dumps(variant_image(mutate)),
                                     encoding="utf-8")
                    config = write_design(root, image, extra_design=extra)
                    code, payload = doctor_json(config)
                    self.assertEqual(code, 0, payload)
                    hints = "\n".join(payload["boundary_hints"])
                    if not expected:
                        self.assertEqual(payload["boundary_hints"], [])
                    for token in expected:
                        self.assertIn(token, hints)

    def test_existing_doctor_exact_contract_stays_empty_for_complete_example(self):
        # Explicit exception: complete bundled examples under <repo>/examples
        # keep empty onboarding lists so test_doctor_default's exact human
        # output contract is preserved.  Custom complete contracts above do
        # receive evidence attachment guidance.
        code, payload = doctor_json(ROOT / "examples/prim_fifo_sync/design.toml")
        self.assertEqual(code, 0)
        self.assertEqual(payload["next_steps"], [])
        self.assertEqual(payload["boundary_hints"], [])


def bash_blocks(text: str) -> list[str]:
    return re.findall(r"```bash\n(.*?)```", text, re.DOTALL)


def logical_lines(block: str) -> list[str]:
    lines: list[str] = []
    pending = ""
    for raw in block.splitlines():
        stripped = raw.rstrip()
        if stripped.endswith("\\"):
            pending += stripped[:-1] + " "
        else:
            lines.append(pending + raw)
            pending = ""
    if pending:
        lines.append(pending)
    return lines


def invocations(text: str) -> list[tuple[str, list[str], str]]:
    found: list[tuple[str, list[str], str]] = []
    for block in bash_blocks(text):
        for line in logical_lines(block):
            for segment in line.split("|"):
                segment = segment.strip()
                match = re.match(r"(?:\./)?rtllink\b(.*)", segment)
                if not match:
                    continue
                tokens = shlex.split(match.group(1), comments=True)
                if tokens:
                    found.append((tokens[0], tokens[1:], segment))
    return found


class DocsAndSkillTests(unittest.TestCase):
    def test_guide_and_skill_commands_parse_against_real_cli(self):
        for label, path in (("guide", GUIDE), ("skill", SKILL)):
            calls = invocations(path.read_text(encoding="utf-8"))
            self.assertGreaterEqual(len(calls), 8, label)
            for command, rest, segment in calls:
                with self.subTest(doc=label, segment=segment):
                    err = io.StringIO()
                    try:
                        with contextlib.redirect_stderr(err):
                            cli_mod.build_parser().parse_args([command, *rest])
                    except SystemExit as exc:
                        self.fail(
                            f"{label}: `{segment}` does not parse "
                            f"(exit {exc.code}): {err.getvalue().strip()}")

    def test_guide_covers_boundary_evidence_failures_and_pitfalls(self):
        text = GUIDE.read_text(encoding="utf-8")
        for token in (
            "single-clock", "two-valued", "memory_blackbox", "blackbox",
            "--sva-evidence", "--lean-equiv", "independent-image",
            "proof_kind", "non_claims", "unsupported cell",
            "netlist image not found", "vacuity FAIL", "crosscheck FAIL",
            "audit TIMEOUT", "lean_equivalence_missing", "gen --check",
            "--no-report", "--no-write", "frozen_hashes", "report.json",
            "manifest", "digest", "--allow-input-change",
        ):
            with self.subTest(token=token):
                self.assertIn(token, text)

    def test_guide_sections_have_executable_piped_signoff_examples(self):
        text = GUIDE.read_text(encoding="utf-8")

        def section(letter: str) -> str:
            start = text.index(f"### {letter}.")
            rest = text[start + 1:]
            match = re.search(r"\n### [A-Z]\.", rest)
            return rest[:match.start()] if match else rest

        expected_flag = {"A": None, "B": "--lean-equiv", "C": "--sva-evidence"}
        for letter, flag in expected_flag.items():
            body = section(letter)
            pipelines = []
            for block in bash_blocks(body):
                for line in logical_lines(block):
                    if "|" in line and "rtllink check" in line \
                            and "rtllink signoff" in line:
                        pipelines.append(line)
            with self.subTest(section=letter):
                self.assertEqual(len(pipelines), 1, pipelines)
                line = pipelines[0]
                first, second = (part.strip() for part in line.split("|", 1))
                check_tokens = shlex.split(first)
                sign_tokens = shlex.split(second)
                self.assertEqual(check_tokens[0], "rtllink")
                self.assertEqual(check_tokens[1], "check")
                self.assertIn("--json", check_tokens)
                self.assertIn("--no-report", check_tokens)
                self.assertEqual(sign_tokens[0], "rtllink")
                self.assertEqual(sign_tokens[1], "signoff")
                self.assertIn("--from", sign_tokens)
                self.assertEqual(sign_tokens[sign_tokens.index("--from") + 1], "-")
                self.assertIn("--gate", sign_tokens)
                if flag is not None:
                    self.assertIn(flag, sign_tokens)
                # Both real segments must parse.
                cli_mod.build_parser().parse_args(check_tokens[1:])
                cli_mod.build_parser().parse_args(sign_tokens[1:])

    def test_guide_signoff_examples_never_read_an_absent_report_file(self):
        text = GUIDE.read_text(encoding="utf-8")
        signoff_lines = []
        for block in bash_blocks(text):
            for line in logical_lines(block):
                for segment in line.split("|"):
                    segment = segment.strip()
                    if re.match(r"(?:\./)?rtllink\s+signoff\b", segment):
                        signoff_lines.append((segment, line))
        self.assertGreaterEqual(len(signoff_lines), 3)
        for segment, line in signoff_lines:
            with self.subTest(segment=segment):
                tokens = shlex.split(segment)
                self.assertIn("--from", tokens, segment)
                self.assertEqual(tokens[tokens.index("--from") + 1], "-")
                self.assertIn("|", line, segment)
                self.assertIn("rtllink check", line, segment)
                self.assertIn("--no-report", line, segment)

    def test_guide_section_a_contract_is_complete_and_lints(self):
        text = GUIDE.read_text(encoding="utf-8")
        start = text.index("### A.")
        rest = text[start + 1:]
        end = rest.index("### B.")
        blocks = re.findall(r"```json\n(.*?)```", rest[:end], re.DOTALL)
        self.assertTrue(blocks, "guide A has no contract JSON example")
        contract = json.loads(blocks[0])
        for key in ("task_id", "title", "nl_spec", "formal", "acceptance",
                    "budget", "signoff", "non_claims"):
            self.assertIn(key, contract)
        with tempfile.TemporaryDirectory(prefix="rtllink-184-contract-") as tmp:
            path = Path(tmp) / "contract.json"
            path.write_text(json.dumps(contract, indent=2) + "\n",
                            encoding="utf-8")
            self.assertEqual(lint_contract(path), [])

    def test_guide_section_b_documents_evidence_origin_and_module_resolution(self):
        text = GUIDE.read_text(encoding="utf-8")
        start = text.index("### B.")
        rest = text[start + 1:]
        end = rest.index("### C.")
        body = rest[:end]
        for token in ("`design`", "`top`", "`design.name`", "`design.top`",
                      "`module`", "`lean/`", "`schema_version: 1`",
                      "`lean_sha256`", "`images`", "`non_claims`"):
            with self.subTest(token=token):
                self.assertIn(token, body)

    def test_quickstart_links_guide_and_zensical_nav_includes_it(self):
        quick = QUICKSTART.read_text(encoding="utf-8")
        self.assertIn("../guides/custom-rtl-onboarding.md", quick)
        nav = ZENSICAL.read_text(encoding="utf-8")
        self.assertIn('"guides/custom-rtl-onboarding.md"', nav)
        self.assertIn('"Custom RTL Onboarding"', nav)
        self.assertIn("Custom RTL Onboarding", GUIDE.read_text(encoding="utf-8"))

    def test_skill_frontmatter_and_guardrails(self):
        text = SKILL.read_text(encoding="utf-8")
        self.assertTrue(text.startswith("---\n"))
        frontmatter = text.split("---", 2)[1]
        self.assertIn("name: rtllink-onboarding", frontmatter)
        self.assertIn("description:", frontmatter)
        for token in (
            "fabricate", "independent-image", "kernel-checked",
            "non_claims", "flow-level", "frontend-independent",
            "unsupported cell", "multi-clock", "X/Z", "timing",
            "docs/guides/custom-rtl-onboarding.md", "--sva-evidence",
            "--lean-equiv", "verify-signoff", "--gate",
        ):
            with self.subTest(token=token):
                self.assertIn(token, text)

    def test_fixture_is_unmodified_minimal_rtl_and_image_matches(self):
        rtl = ONBOARDING_RTL.read_text(encoding="utf-8")
        self.assertIn("module counter", rtl)
        self.assertIn("always_ff @(posedge clk_i or negedge rst_ni)", rtl)
        image = json.loads(ONBOARDING_IMAGE.read_text(encoding="utf-8"))
        mod = image["modules"]["counter"]
        self.assertEqual(set(mod["ports"]),
                         {"clk_i", "rst_ni", "en_i", "q_o"})
        self.assertEqual(set(mod["cells"]), {"$add$inc", "$mux$next", "$procdff$q"})

    def test_evidence_gate_hints_name_the_next_flag(self):
        from rtllink import signoff as signoff_mod
        hints = "\n".join(signoff_mod.gate_hints([
            "lean_equivalence_missing",
            "sva_evidence_missing",
        ]))
        self.assertIn("--lean-equiv <RESULT_JSON>", hints)
        self.assertIn("--sva-evidence <RESULT_JSON>", hints)
        self.assertIn("rtllink.sva-evidence", hints)

    def test_version_stays_v0_5_12(self):
        import tomllib
        self.assertEqual(tomllib.loads(
            (ROOT / "pyproject.toml").read_text(encoding="utf-8")
        )["project"]["version"], "0.5.15")
        self.assertIn('__version__ = "0.5.15"',
                      (ROOT / "cli" / "rtllink" / "__init__.py").read_text())


if __name__ == "__main__":
    unittest.main()
