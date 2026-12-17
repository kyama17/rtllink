"""Issue #153: doc-consistency checks for required sign-off gate examples.

``examples/prim_fifo_sync/contract.json`` and
``examples/issue101_counter/contract.json`` require independent-image Lean
equivalence evidence (``signoff.lean_equivalence_required`` and
``lean_equivalence_independent_image_required``).  A ``signoff ... --gate``
snippet for such an example that omits ``--lean-equiv`` fails with
``lean_equivalence_missing``, so the docs must carry the evidence flag.  This
test derives the required-gate examples from the contracts (the source of
truth) and scans every bash block in README.md and docs/**/*.md.

It also pins the post-v0.5.6 fixture wording in README.md and the stage-1 CI
comment in .github/workflows/ci.yml so they cannot drift back to claiming
that all five bundled examples are fixtures.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_issue153 -v
"""

from __future__ import annotations

import json
import re
import shlex
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
README = ROOT / "README.md"
DOCS = ROOT / "docs"
CI = ROOT / ".github" / "workflows" / "ci.yml"

DESIGN_RE = re.compile(r"(?:^|/)examples/([^/]+)/design\.toml$")


def required_lean_equiv_examples() -> dict[str, dict]:
    required: dict[str, dict] = {}
    for contract_path in sorted((ROOT / "examples").glob("*/contract.json")):
        contract = json.loads(contract_path.read_text(encoding="utf-8"))
        signoff = contract.get("signoff") or {}
        if signoff.get("lean_equivalence_required") is True:
            required[contract_path.parent.name] = contract
    return required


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


def signoff_invocations(text: str):
    """Yield (document path, argv tokens, original segment) per signoff call."""
    for block in bash_blocks(text):
        for line in logical_lines(block):
            for segment in line.split("|"):
                segment = segment.strip()
                match = re.match(r"(?:\./)?rtllink\b(.*)", segment)
                if not match:
                    continue
                try:
                    tokens = shlex.split(match.group(1), comments=True)
                except ValueError:
                    continue
                if tokens and tokens[0] == "signoff":
                    yield tokens, segment


class GateDocumentationTests(unittest.TestCase):
    def test_documented_required_gate_examples_pass_lean_equiv(self):
        required = required_lean_equiv_examples()
        self.assertIn("prim_fifo_sync", required)
        self.assertIn("issue101_counter", required)
        self.assertIn("prim_arbiter_ppc", required)
        self.assertIn("prim_arbiter_wide", required)

        documents = [README, *sorted(DOCS.rglob("*.md"))]
        checked = 0
        for path in documents:
            text = path.read_text(encoding="utf-8")
            for tokens, segment in signoff_invocations(text):
                if "--gate" not in tokens:
                    continue
                design = next((token for token in tokens[1:]
                               if DESIGN_RE.search(token)), None)
                if design is None:
                    continue
                match = DESIGN_RE.search(design)
                assert match is not None
                example = match.group(1)
                if example not in required:
                    continue
                checked += 1
                with self.subTest(doc=str(path.relative_to(ROOT)),
                                  segment=segment):
                    self.assertIn(
                        "--lean-equiv", tokens,
                        f"{path.relative_to(ROOT)}: required-gate example "
                        f"{example!r} needs --lean-equiv in `{segment}`")
                    index = tokens.index("--lean-equiv")
                    self.assertLess(index + 1, len(tokens),
                                    f"missing path after --lean-equiv in `{segment}`")
                    evidence = tokens[index + 1]
                    self.assertFalse(evidence.startswith("-"),
                                     f"missing path after --lean-equiv in `{segment}`")
                    self.assertTrue(
                        (ROOT / evidence).is_file(),
                        f"{path.relative_to(ROOT)}: --lean-equiv path "
                        f"{evidence!r} does not exist")

        # Non-vacuous guard: README + docs document many required-gate calls.
        self.assertGreaterEqual(checked, 10)


class WordingConsistencyTests(unittest.TestCase):
    def test_readme_fixture_wording_matches_graduated_examples(self):
        readme = README.read_text(encoding="utf-8")
        self.assertNotIn("for the five bundled examples Lean equivalence",
                         readme)
        self.assertNotRegex(
            readme, r"five bundled\s+examples\*\* is still a \*\*fixture")
        self.assertIn("two of the five bundled examples", readme)
        self.assertIn("**remaining two", readme)
        for graduated in ("examples/prim_fifo_sync",
                          "examples/prim_arbiter_ppc",
                          "examples/prim_arbiter_wide",
                          "examples/issue101_counter"):
            with self.subTest(example=graduated):
                self.assertIn(graduated, readme)
        self.assertIn("`proof_kind: \"independent-image\"`", readme)

    def test_ci_stage1_comment_reflects_independent_image_gates(self):
        ci = CI.read_text(encoding="utf-8")
        self.assertNotIn("prim_fifo_sync (the fixture gate)", ci)
        self.assertIn(
            "--lean-equiv examples/prim_fifo_sync/evidence/lean/independent.json",
            ci)
        self.assertIn(
            "--lean-equiv examples/issue101_counter/evidence/lean/independent.json",
            ci)
        self.assertIn(
            "--lean-equiv examples/prim_arbiter_ppc/evidence/lean/independent.json",
            ci)
        self.assertIn(
            "--lean-equiv examples/prim_arbiter_wide/evidence/lean/independent.json",
            ci)


if __name__ == "__main__":
    unittest.main()
