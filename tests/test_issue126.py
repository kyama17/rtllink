"""Issue #126: code-as-truth documentation consistency checks.

This file is intentionally separate from ``tests/test_doc_consistency.py``
(issue #13: failure-count display, mocked single-JSON contracts, crosscheck
help terminology, and the README/RELEASE_NOTES "five examples" snapshot).
Here the *code* is the source of truth and the Zensical docs under
``docs/`` must not drift from it:

* CLI subcommands/flags from ``rtllink.cli.build_parser()`` vs
  ``docs/reference/cli.md`` (forward and reverse);
* ``design.toml`` keys from ``rtllink.config._KNOWN_KEYS`` and emitter
  names from ``rtllink.config.EMITTERS`` vs ``docs/reference/design-toml.md``;
* SVA operators from ``rtllink.sva.SVA_SPEC_SUBSET`` vs
  ``docs/guides/sva-specifications.md``;
* the ``pyproject.toml`` version and the ``lean-toolchain`` version vs the
  installation/index docs (``tests/test_version.py`` already pins the three
  code-side version declarations to each other, so this file derives the
  expected values from those files instead of duplicating ``EXPECTED``);
* ``rtllink`` command examples in the quickstart/bundled-examples docs
  parsed against the real argparse parser (no Lean execution), plus one
  ``doctor --json`` subprocess smoke;
* the example numbers handwritten in ``docs/index.md`` and
  ``docs/examples/bundled-examples.md``, aggregated by
  ``scripts/check_doc_numbers.py`` from ``examples/*/report.json`` when
  present (CI runs ``rtllink check`` before these tests) or recomputed
  without Lean otherwise.

Section/segment extraction below follows the current heading structure of
the docs.  If a heading is restructured the affected test fails loudly --
that is deliberate: a silent pass on a restructured document would defeat
the purpose of the check.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue126 -v
"""

from __future__ import annotations

import argparse
import importlib.util
import io
import json
import os
import re
import shlex
import subprocess
import sys
import unittest
from contextlib import redirect_stderr
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))

from rtllink import cli as cli_mod              # noqa: E402
from rtllink import yosys as yosys_mod          # noqa: E402
from rtllink._toml import loads as toml_loads   # noqa: E402
from rtllink.config import _KNOWN_KEYS, _MATRIX_ENTRY_KEYS, EMITTERS  # noqa: E402
from rtllink.sva import SVA_SPEC_SUBSET         # noqa: E402

CLI_DOC = ROOT / "docs" / "reference" / "cli.md"
SCHEMA_DOC = ROOT / "docs" / "reference" / "design-toml.md"
SVA_DOC = ROOT / "docs" / "guides" / "sva-specifications.md"
INSTALL_DOC = ROOT / "docs" / "getting-started" / "installation.md"
INDEX_DOC = ROOT / "docs" / "index.md"
WORKFLOW_DOC = ROOT / "docs" / "guides" / "workflow-and-frontends.md"
QUICKSTART_DOC = ROOT / "docs" / "getting-started" / "quickstart.md"
BUNDLED_DOC = ROOT / "docs" / "examples" / "bundled-examples.md"
DOCTOR_EXAMPLE = ROOT / "examples" / "prim_fifo_sync" / "design.toml"

EXPECTED_SUBCOMMANDS = {
    "doctor", "init", "synth", "check", "spec", "signoff",
    "verify-signoff", "signoff-matrix", "verify-matrix", "equivalence",
    "report", "inventory", "gen", "crosscheck", "audit", "xcheck",
}


def parser_flags() -> dict[str, list[str]]:
    """Map each subcommand to its long-option strings (without -h/--help)."""
    parser = cli_mod.build_parser()
    subparsers = next(action for action in parser._actions
                      if isinstance(action, argparse._SubParsersAction))
    tables: dict[str, list[str]] = {}
    for name, subparser in subparsers.choices.items():
        flags: list[str] = []
        for action in subparser._actions:
            flags.extend(option for option in action.option_strings
                         if option.startswith("--") and option != "--help")
        tables[name] = flags
    return tables


def bash_blocks(text: str) -> list[str]:
    return re.findall(r"```bash\n(.*?)```", text, re.DOTALL)


def logical_lines(block: str) -> list[str]:
    """Join backslash-continued lines of a bash block into logical lines."""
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


def rtllink_invocations(lines: list[str]) -> list[tuple[str, list[str], str]]:
    """Extract (subcommand, argv-rest, source-segment) per rtllink call.

    Pipelines are split so each ``rtllink`` segment is judged on its own;
    trailing ``# comments`` are dropped by shlex.  Non-rtllink segments
    (``make``, ``cd``, ``jq`` ...) are ignored.
    """
    invocations: list[tuple[str, list[str], str]] = []
    for line in lines:
        for segment in line.split("|"):
            segment = segment.strip()
            match = re.match(r"(?:\./)?rtllink\b(.*)", segment)
            if not match:
                continue
            tokens = shlex.split(match.group(1), comments=True)
            if tokens:
                invocations.append((tokens[0], tokens[1:], segment))
    return invocations


def cli_doc_invocations(text: str) -> list[tuple[str, list[str], str]]:
    """All documented rtllink calls: bash blocks plus table synopses."""
    invocations: list[tuple[str, list[str], str]] = []
    for block in bash_blocks(text):
        invocations.extend(rtllink_invocations(logical_lines(block)))
    for line in text.splitlines():
        if line.startswith("|"):
            for synopsis in re.findall(r"`(rtllink\s[^`]+)`", line):
                invocations.extend(rtllink_invocations([synopsis]))
    return invocations


def cli_segments(text: str, commands: set[str]) -> dict[str, str]:
    """Per-subcommand documentation segment (heading section + table row)."""
    segments: dict[str, list[str]] = {name: [] for name in commands}
    current: list[str] = []
    for line in text.splitlines():
        heading = re.match(r"^#{2,3}\s+(.*)", line)
        if heading:
            current = [name for name in
                       re.findall(r"rtllink\s+([a-z][a-z-]*)", heading.group(1))
                       if name in commands]
        for name in current:
            segments[name].append(line)
        row = re.match(r"^\|\s*`([a-z-]+)`\s*\|", line)
        if row and row.group(1) in commands:
            segments[row.group(1)].append(line)
    return {name: "\n".join(parts) for name, parts in segments.items()}


class CliDocumentationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.flags = parser_flags()
        cls.text = CLI_DOC.read_text(encoding="utf-8")

    def test_parser_subcommands_are_the_documented_set(self):
        self.assertEqual(set(self.flags), EXPECTED_SUBCOMMANDS)

    def test_every_subcommand_and_flag_is_documented(self):
        segments = cli_segments(self.text, set(self.flags))
        for name, flags in sorted(self.flags.items()):
            with self.subTest(command=name):
                self.assertIn(name, segments[name],
                              f"cli.md: no section for {name!r}")
                for flag in flags:
                    self.assertIn(flag, segments[name],
                                  f"cli.md: {name} flag {flag} not documented")

    def test_no_document_only_subcommands_or_flags(self):
        invocations = cli_doc_invocations(self.text)
        self.assertGreaterEqual(len(invocations), 16)
        for command, rest, segment in invocations:
            with self.subTest(segment=segment):
                self.assertIn(command, self.flags,
                              f"cli.md documents unknown subcommand: {segment}")
                # Synopsis lines write optional flags bracketed ([--json]);
                # strip the brackets or those flags would slip through.
                documented = {token.lstrip("[").rstrip("]").split("=", 1)[0]
                              for token in rest
                              if token.lstrip("[").startswith("--")}
                allowed = set(self.flags[command]) | {"--help"}
                self.assertLessEqual(
                    documented, allowed,
                    f"cli.md documents flags the parser rejects: {segment}")


def schema_sections(text: str):
    """Yield (tables, documented keys, section text) per ``##`` section."""
    sections: list[tuple[list[str], set[str], list[str]]] = []
    current: tuple[list[str], set[str], list[str]] | None = None
    for line in text.splitlines():
        heading = re.match(r"^##\s+(.*)", line)
        if heading:
            tables = re.findall(r"\[([a-z]+)\]", heading.group(1))
            current = (tables, set(), [])
            sections.append(current)
        if current is None:
            continue
        _tables, keys, lines = current
        lines.append(line)
        row = re.match(r"^\|\s*`([^`]+)`\s*\|", line)
        if row:
            keys.add(row.group(1))
        assignment = re.match(r"^([A-Za-z_][A-Za-z0-9_]*)\s*=", line)
        if assignment:
            keys.add(assignment.group(1))
        if "[[matrix.configs]]" in line:
            keys.add("configs")
    return [(tables, keys, "\n".join(lines)) for tables, keys, lines in sections]


class SchemaDocumentationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.text = SCHEMA_DOC.read_text(encoding="utf-8")
        cls.sections = schema_sections(cls.text)

    def _section_for(self, table: str) -> tuple[list[str], set[str], str]:
        for section in self.sections:
            if table in section[0]:
                return section
        self.fail(f"design-toml.md: no section for [{table}]")
        raise AssertionError  # unreachable; self.fail raises

    def test_every_known_key_is_documented(self):
        for table, keys in sorted(_KNOWN_KEYS.items()):
            with self.subTest(table=table):
                _tables, documented, _text = self._section_for(table)
                self.assertLessEqual(
                    set(keys), documented,
                    f"design-toml.md: [{table}] missing keys "
                    f"{sorted(set(keys) - documented)}")

    def test_no_documented_key_is_unknown_to_the_schema(self):
        for tables, documented, _text in self.sections:
            if not tables:
                continue
            allowed: set[str] = set()
            for table in tables:
                allowed.update(_KNOWN_KEYS.get(table, ()))
            if "matrix" in tables:
                # [[matrix.configs]] entries are validated by load_matrix.
                allowed.update(_MATRIX_ENTRY_KEYS)
            with self.subTest(tables=tables):
                self.assertLessEqual(
                    documented, allowed,
                    f"design-toml.md: {tables} documents unknown keys "
                    f"{sorted(documented - allowed)}")

    def test_every_emitter_is_documented(self):
        _tables, _keys, section_text = self._section_for("design")
        row = next((line for line in section_text.splitlines()
                    if line.startswith("| `emitter` |")), None)
        self.assertIsNotNone(row, "design-toml.md: no `emitter` row")
        documented = set(re.findall(r'"([^"]+)"', row))
        self.assertEqual(documented, set(EMITTERS),
                         f"emitter row documents {sorted(documented)}")


class SvaDocumentationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        text = SVA_DOC.read_text(encoding="utf-8")
        start = text.index("## Supported SVA subset")
        rest = text[start:]
        warning = re.search(r"(?m)^!!!\s+warning", rest)
        cls.section = rest[:warning.start()] if warning else rest
        cls.spans = re.findall(r"`([^`]+)`", cls.section)
        cls.operators = list(SVA_SPEC_SUBSET["operators"])

    def test_every_code_operator_is_named_in_the_subset_section(self):
        for operator in self.operators:
            with self.subTest(operator=operator):
                pattern = (r"(?<![A-Za-z0-9_$])" + re.escape(operator)
                           + r"(?![A-Za-z0-9_$])")
                self.assertTrue(
                    any(re.search(pattern, span) for span in self.spans),
                    f"sva-specifications.md does not name {operator!r}")

    def test_no_unsupported_operator_is_advertised(self):
        found: set[str] = set()
        for span in self.spans:
            found.update(re.findall(r"\$[A-Za-z_]+", span))
            found.update(re.findall(r"\|->|\|=>|\|\||##\d+", span))
            if span.strip() == "!":
                found.add("!")
        self.assertLessEqual(found, set(self.operators),
                             f"docs advertise {sorted(found - set(self.operators))}")

    def test_past_max_cycles_matches_the_guide(self):
        max_cycles = SVA_SPEC_SUBSET["past_max_cycles"]
        self.assertTrue(
            any(f"$past(sig, {max_cycles})" in span for span in self.spans),
            "sva-specifications.md does not state the $past cycle limit")


class VersionDocumentationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        pyproject = toml_loads((ROOT / "pyproject.toml").read_text(encoding="utf-8"))
        cls.pyproject_version = pyproject["project"]["version"]
        toolchain_text = (ROOT / "lean-toolchain").read_text(encoding="utf-8")
        match = re.search(r"(\d+\.\d+\.\d+)", toolchain_text)
        assert match is not None  # lean-toolchain carries a full version
        cls.toolchain_version = match.group(1)
        cls.installation = INSTALL_DOC.read_text(encoding="utf-8")
        cls.index = INDEX_DOC.read_text(encoding="utf-8")
        cls.workflow = WORKFLOW_DOC.read_text(encoding="utf-8")

    def test_no_stale_version_in_installation_or_index(self):
        allowed = {self.pyproject_version, self.toolchain_version}
        for label, text in (("installation.md", self.installation),
                            ("index.md", self.index)):
            with self.subTest(doc=label):
                # \bv? matters: in "v0.5.13" there is no word boundary
                # between "v" and "0", so a bare \d pattern misses it.
                found = re.findall(r"\bv?(\d+\.\d+\.\d+)\b", text)
                self.assertEqual([v for v in found if v not in allowed], [],
                                 f"{label} mentions versions outside {allowed}")
        self.assertIn(f"v{self.pyproject_version}", self.installation)

    def test_lean_toolchain_version_in_docs(self):
        self.assertIn(f"leanprover/lean4:v{self.toolchain_version}",
                      self.installation)
        for label, text in (("installation.md", self.installation),
                            ("workflow-and-frontends.md", self.workflow)):
            with self.subTest(doc=label):
                mentions = re.findall(r"\bLean\s+v?(\d+(?:\.\d+){1,2})\b", text)
                for mention in mentions:
                    self.assertTrue(
                        mention == self.toolchain_version
                        or self.toolchain_version.startswith(mention + "."),
                        f"{label}: Lean {mention} != {self.toolchain_version}")
        mathlib = re.findall(r"\bmathlib\s+v?(\d+\.\d+\.\d+)\b",
                             self.installation)
        for mention in mathlib:
            self.assertEqual(mention, self.toolchain_version)


class CommandExampleSmokeTests(unittest.TestCase):
    def test_bash_examples_parse_against_the_real_parser(self):
        invocations: list[tuple[str, str, list[str]]] = []
        for path in (QUICKSTART_DOC, BUNDLED_DOC):
            lines: list[str] = []
            for block in bash_blocks(path.read_text(encoding="utf-8")):
                lines.extend(logical_lines(block))
            for command, rest, segment in rtllink_invocations(lines):
                invocations.append((path.name, segment, [command, *rest]))
        # Non-vacuous guard: the two guides document well over a dozen calls.
        self.assertGreaterEqual(len(invocations), 15)
        for label, segment, argv in invocations:
            with self.subTest(doc=label, segment=segment):
                err = io.StringIO()
                try:
                    with redirect_stderr(err):
                        cli_mod.build_parser().parse_args(argv)
                except SystemExit as exc:
                    self.fail(f"{label}: `{segment}` does not parse "
                              f"(exit {exc.code}): {err.getvalue().strip()}")

    def test_doctor_json_smoke(self):
        """One explicit-path doctor run: single JSON, CI-consistent exit.

        ``test_doctor_default.py`` already covers argument-less resolution
        and the unpinned contract; this adds only the documented explicit
        invocation.  Exit 0 is expected exactly when Lean is available
        (the convention of ``test_doctor_default.expected_exit``; CI's m0
        job installs Lean before the regression tests).
        """
        env = {**os.environ, "PYTHONPATH": str(ROOT / "cli")}
        proc = subprocess.run(
            [sys.executable, str(ROOT / "rtllink"), "doctor",
             str(DOCTOR_EXAMPLE), "--json"],
            cwd=ROOT, env=env, capture_output=True, text=True, timeout=600,
        )
        payload = json.loads(proc.stdout)  # one JSON object, nothing else
        self.assertEqual(payload["design_toml"],
                         "examples/prim_fifo_sync/design.toml")
        self.assertEqual(proc.stderr, "")
        expected = 0 if yosys_mod.lean_available() else 1
        self.assertEqual(proc.returncode, expected, proc.stdout + proc.stderr)
        if expected == 0:
            self.assertTrue(payload["ok"])


def load_doc_numbers_module():
    path = ROOT / "scripts" / "check_doc_numbers.py"
    spec = importlib.util.spec_from_file_location("check_doc_numbers", path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module  # @dataclass looks the module up there
    spec.loader.exec_module(module)
    return module


class DocNumbersTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.module = load_doc_numbers_module()
        cls.truth = cls.module.collect_numbers(ROOT)
        cls.claims = cls.module.doc_claims(ROOT)

    def test_claims_are_not_vacuous(self):
        self.assertEqual(len(self.claims["docs/index.md"]), 6)
        bundled = self.claims["docs/examples/bundled-examples.md"]
        self.assertGreaterEqual(len(bundled), 6)
        for name in ("prim_fifo_sync", "prim_arbiter_ppc", "prim_fifo_async",
                     "skid_buffer_x", "prim_arbiter_wide"):
            with self.subTest(example=name):
                self.assertTrue(bundled[name]["cells"], name)
                self.assertIsNotNone(bundled[name]["checks"], name)
                self.assertIsNotNone(bundled[name]["mutants"], name)

    def test_documented_numbers_match_aggregated_truth(self):
        mismatches = self.module.compare_claims(self.claims, self.truth)
        self.assertEqual(mismatches, [],
                         "\n".join(mismatches) +
                         "\n(run scripts/check_doc_numbers.py for details)")

    def test_every_example_has_mutant_evidence(self):
        for name, numbers in sorted(self.truth.items()):
            with self.subTest(example=name, source=numbers.source):
                self.assertIn(numbers.source, {"report.json", "computed"})
                self.assertIsNotNone(numbers.mutants_total, name)
                self.assertGreater(numbers.mutants_total, 0, name)


if __name__ == "__main__":
    unittest.main()
