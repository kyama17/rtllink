"""Guard the three independently maintained version declarations.

Python packaging reads ``pyproject.toml``, Lake reads ``lakefile.toml`` and
runtime code reads ``rtllink.__version__``.  Nothing shares those values today,
so a release that updates only some of them silently ships mismatched metadata.
These tests pin all three to the same target and catch future drift.

Run with:  PYTHONPATH=cli python3 -m unittest tests.test_version -v
"""

from __future__ import annotations

import re
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))

import rtllink  # noqa: E402
from rtllink._toml import loads  # noqa: E402

EXPECTED = "0.5.12"


class VersionConsistencyTests(unittest.TestCase):
    def _toml_version(self, path: Path, *keys: str) -> str:
        data = loads(path.read_text(encoding="utf-8"))
        for key in keys:
            self.assertIn(key, data, f"{path}: missing key {key}")
            data = data[key]
        self.assertIsInstance(data, str, f"{path}: version must be a string")
        return data

    def _init_version(self) -> str:
        text = (ROOT / "cli" / "rtllink" / "__init__.py").read_text(encoding="utf-8")
        match = re.search(r'^__version__\s*=\s*["\']([^"\']+)["\']', text,
                          re.MULTILINE)
        self.assertIsNotNone(match, "cli/rtllink/__init__.py: no __version__")
        return match.group(1)

    def test_runtime_version_is_target(self):
        self.assertEqual(rtllink.__version__, EXPECTED)

    def test_all_three_version_sources_agree(self):
        declared = {
            "pyproject.toml": self._toml_version(ROOT / "pyproject.toml",
                                                 "project", "version"),
            "lakefile.toml": self._toml_version(ROOT / "lakefile.toml", "version"),
            "__init__.py": self._init_version(),
        }
        self.assertEqual(set(declared.values()), {EXPECTED}, declared)
        for label, value in declared.items():
            with self.subTest(source=label):
                self.assertEqual(value, rtllink.__version__)


if __name__ == "__main__":
    unittest.main()
