#!/usr/bin/env python3
"""Aggregate bundled-example numbers and compare them with the docs (issue #126).

The numbers handwritten in ``docs/index.md`` and
``docs/examples/bundled-examples.md`` (cell counts, emitter checks,
crosscheck/xcheck checks and mutant kill counts) are verified against
ground truth derived from the examples themselves, in this priority order:

1. ``examples/<name>/report.json`` when present (written by
   ``rtllink check``; CI's ``m0`` job runs ``check`` before the regression
   tests, so this path is the one exercised there).  Its
   ``steps[].detail`` values are the exact numbers the pipeline produced.
2. Otherwise (fresh checkout) the same quantities are recomputed without
   Lean: cells via ``ir.inventory``, emitter checks via the gen emitter in
   ``--check`` mode, crosscheck/xcheck via their pure-Python runs, and the
   mutant denominator by counting ``audit/mutants/*.lean``.  In this
   fallback the mutant numerator is *assumed* equal to the denominator
   (the docs only ever claim ``N/N``); whether every mutant is actually
   killed remains the Lean audit's job, which is exactly what produces the
   ``report.json`` used by path 1.

Run with either::

    python3 scripts/check_doc_numbers.py
    python3 scripts/check_doc_numbers.py --json

Exit code is 0 when every number claimed in the docs matches the
aggregated truth, 1 otherwise (the mismatches are printed / included in
the JSON payload).  ``tests/test_issue126.py`` imports this module so the
test and the standalone script share one implementation.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "cli"))

EXAMPLES = (
    "prim_fifo_sync",
    "prim_arbiter_ppc",
    "prim_fifo_async",
    "skid_buffer_x",
    "prim_arbiter_wide",
    "issue101_counter",
)


@dataclass
class ExampleNumbers:
    """Ground-truth numbers for one bundled example."""

    name: str
    source: str  # "report.json" or "computed"
    cells: int | None = None
    cells_all_images: list[int] = field(default_factory=list)
    emitter_checks: int | None = None  # None when gen is SKIP / not claimed
    checks: int | None = None
    checks_kind: str | None = None  # "crosscheck" or "xcheck"
    mutants_killed: int | None = None
    mutants_total: int | None = None

    def as_dict(self) -> dict[str, Any]:
        return {
            "cells": self.cells,
            "cells_all_images": self.cells_all_images,
            "emitter_checks": self.emitter_checks,
            "checks": self.checks,
            "checks_kind": self.checks_kind,
            "mutants_killed": self.mutants_killed,
            "mutants_total": self.mutants_total,
            "source": self.source,
        }


def _raw_image_cells(example_dir: Path) -> list[int]:
    """Cell counts of every pinned image in ``data/``, in filename order.

    Only used for the ``22 / 26`` style claim of ``prim_arbiter_wide``,
    whose second image has no inventory step of its own in the report.
    """
    counts: list[int] = []
    for image in sorted((example_dir / "data").glob("*.json")):
        modules = json.loads(image.read_text(encoding="utf-8")).get("modules", {})
        for body in modules.values():
            counts.append(len(body.get("cells", {})))
    return counts


def _numbers_from_report(example: str, report_path: Path,
                         example_dir: Path) -> ExampleNumbers:
    report = json.loads(report_path.read_text(encoding="utf-8"))
    steps = {step.get("name"): step for step in report.get("steps", [])}

    def detail(step_name: str) -> dict[str, Any]:
        step = steps.get(step_name) or {}
        value = step.get("detail")
        return value if isinstance(value, dict) else {}

    result = ExampleNumbers(name=example, source="report.json",
                            cells_all_images=_raw_image_cells(example_dir))
    inventory = detail("inventory")
    if isinstance(inventory.get("cells"), int):
        result.cells = inventory["cells"]
    gen = steps.get("gen") or {}
    gen_detail = detail("gen")
    if gen.get("status") != "SKIP" and isinstance(gen_detail.get("checks"), int):
        result.emitter_checks = gen_detail["checks"]
    # skid_buffer_x: the docs' 7,344 claim is the xcheck (stateful-X
    # detector) count.  Its report's crosscheck step carries the same
    # numeric value, so picking steps in crosscheck-first order would
    # mislabel the kind (issue #126 CI failure); prefer xcheck there,
    # mirroring the computed fallback in _numbers_computed.
    step_order = (("xcheck", "xcheck"), ("crosscheck", "crosscheck")) \
        if example == "skid_buffer_x" else \
        (("crosscheck", "crosscheck"), ("xcheck", "xcheck"))
    for step_name, kind in step_order:
        step_detail = detail(step_name)
        if isinstance(step_detail.get("checks"), int) and step_detail.get("checks"):
            result.checks = step_detail["checks"]
            result.checks_kind = kind
            break
    audit = detail("audit")
    if isinstance(audit.get("mutants_killed"), int):
        result.mutants_killed = audit["mutants_killed"]
    if isinstance(audit.get("mutants_total"), int):
        result.mutants_total = audit["mutants_total"]
    elif isinstance(audit.get("mutants_evaluated"), int):
        result.mutants_total = audit["mutants_evaluated"]
    return result


def _numbers_computed(example: str, example_dir: Path) -> ExampleNumbers:
    """Recompute the numbers without Lean (fresh-checkout fallback)."""
    from rtllink import cli as cli_mod
    from rtllink import crosscheck as crosscheck_mod
    from rtllink import xcheck as xcheck_mod
    from rtllink.config import load_config
    from rtllink.ir import inventory

    cfg = load_config(example_dir / "design.toml")
    result = ExampleNumbers(name=example, source="computed",
                            cells_all_images=_raw_image_cells(example_dir))
    result.cells = inventory(cfg.netlist_image, module=cfg.netlist_module,
                             emitter=cfg.emitter, sha256=cfg.netlist_sha256,
                             blackbox=cfg.blackbox)["cells"]
    gen = cli_mod._run_gen(cfg, check=True)
    if gen.get("status") != "SKIP":
        result.emitter_checks = gen.get("checks")
    if example == "skid_buffer_x":
        result.checks = xcheck_mod.run(cfg.module_dict())["checks"]
        result.checks_kind = "xcheck"
    elif cfg.emitter != "generic":
        # The generic (issue101) crosscheck probes through Lean; the docs
        # claim no check count for it, so do not pay for it here.
        result.checks = crosscheck_mod.run(cfg.module_dict())["checks"]
        result.checks_kind = "crosscheck"
    mutants = sorted(cfg.mutants_dir.glob("*.lean"))
    result.mutants_total = len(mutants)
    result.mutants_killed = len(mutants)  # fallback assumption, see docstring
    return result


def collect_numbers(root: Path = ROOT) -> dict[str, ExampleNumbers]:
    """Aggregate the ground-truth numbers for every bundled example."""
    collected: dict[str, ExampleNumbers] = {}
    for example in EXAMPLES:
        example_dir = root / "examples" / example
        report_path = example_dir / "report.json"
        if report_path.is_file():
            collected[example] = _numbers_from_report(example, report_path,
                                                       example_dir)
        else:
            collected[example] = _numbers_computed(example, example_dir)
    return collected


def _num(text: str) -> int:
    return int(text.replace(",", ""))


def _numbers_in(text: str) -> list[int]:
    return [_num(match) for match in re.findall(r"\d[\d,]*", text)]


def parse_index_claims(text: str) -> dict[str, dict[str, Any]]:
    """Extract the handwritten numbers from the ``docs/index.md`` table."""
    claims: dict[str, dict[str, Any]] = {}
    pattern = re.compile(
        r"^\|\s*\[`(?P<name>[^`]+)`\][^|]*\|"
        r"\s*(?P<cells>[^|]+)\|"
        r"\s*(?P<emitter>[^|]+)\|"
        r"\s*(?P<cross>[^|]+)\|"
        r"\s*(?P<mutants>[^|]+)\|", re.MULTILINE)
    for match in pattern.finditer(text):
        claim: dict[str, Any] = {
            "cells": _numbers_in(match.group("cells")),
            "emitter_checks": None,
            "checks": None,
            "checks_kind": None,
            "mutants": None,
        }
        emitter_numbers = _numbers_in(match.group("emitter"))
        if emitter_numbers:
            claim["emitter_checks"] = emitter_numbers[0]
        cross_numbers = _numbers_in(match.group("cross"))
        if cross_numbers:
            claim["checks"] = cross_numbers[0]
            claim["checks_kind"] = ("xcheck" if "xcheck" in match.group("cross")
                                    else "crosscheck")
        mutants = re.search(r"(\d+)\s*/\s*(\d+)", match.group("mutants"))
        if mutants:
            claim["mutants"] = (int(mutants.group(1)), int(mutants.group(2)))
        claims[match.group("name")] = claim
    return claims


def parse_bundled_claims(text: str) -> dict[str, dict[str, Any]]:
    """Extract the handwritten numbers from ``bundled-examples.md``."""
    claims: dict[str, dict[str, Any]] = {}
    sections = re.split(r"(?m)^#{2,3}\s+", text)
    for section in sections[1:]:
        heading, _, _body = section.partition("\n")
        name_match = re.search(r"`([A-Za-z0-9_]+)`", heading)
        if not name_match:
            continue
        name = name_match.group(1)
        if name not in EXAMPLES:
            continue
        claim: dict[str, Any] = {
            "cells": [],
            "emitter_checks": None,
            "checks": None,
            "checks_kind": None,
            "mutants": None,
        }
        cells = re.search(
            r"((?:`[^`]*`(?:\s*/\s*|\s+and\s+)?)+)\s*cells", section)
        if cells:
            claim["cells"] = [
                _num(value)
                for value in re.findall(r"\d[\d,]*", cells.group(1))
            ]
        emitter = re.search(r"`([\d,]+)`\s*emitter bit checks", section)
        if emitter:
            claim["emitter_checks"] = _num(emitter.group(1))
        crosscheck = re.search(r"`([\d,]+)`\s*crosscheck evaluations", section)
        if crosscheck:
            claim["checks"] = _num(crosscheck.group(1))
            claim["checks_kind"] = "crosscheck"
        xcheck = re.search(r"xcheck` runs `([\d,]+)` checks", section)
        if xcheck:
            claim["checks"] = _num(xcheck.group(1))
            claim["checks_kind"] = "xcheck"
        mutants = re.search(r"`(\d+)/(\d+)` mutants killed", section)
        if not mutants:
            mutants = re.search(r"kills `(\d+)/(\d+)` mutants", section)
        if mutants:
            claim["mutants"] = (int(mutants.group(1)), int(mutants.group(2)))
        claims[name] = claim
    return claims


def compare_claims(claims_by_doc: dict[str, dict[str, dict[str, Any]]],
                   truth: dict[str, ExampleNumbers]) -> list[str]:
    """Return one human-readable mismatch per violated doc claim."""
    mismatches: list[str] = []
    for doc_label, claims in claims_by_doc.items():
        for name, claim in claims.items():
            expected = truth.get(name)
            if expected is None:
                mismatches.append(f"{doc_label}: {name}: no aggregated truth")
                continue
            where = f"{doc_label}: {name}"
            if claim.get("cells"):
                if len(claim["cells"]) == 1:
                    if expected.cells != claim["cells"][0]:
                        mismatches.append(
                            f"{where}: cells claimed {claim['cells'][0]}, "
                            f"actual {expected.cells} ({expected.source})")
                elif expected.cells_all_images != claim["cells"]:
                    mismatches.append(
                        f"{where}: cells claimed {claim['cells']}, actual "
                        f"{expected.cells_all_images} ({expected.source})")
            if claim.get("emitter_checks") is not None:
                if expected.emitter_checks != claim["emitter_checks"]:
                    mismatches.append(
                        f"{where}: emitter checks claimed "
                        f"{claim['emitter_checks']}, actual "
                        f"{expected.emitter_checks} ({expected.source})")
            if claim.get("checks") is not None:
                if expected.checks != claim["checks"]:
                    mismatches.append(
                        f"{where}: {claim.get('checks_kind') or 'checks'} "
                        f"claimed {claim['checks']}, actual "
                        f"{expected.checks} ({expected.source})")
                elif (claim.get("checks_kind") and expected.checks_kind
                      and claim["checks_kind"] != expected.checks_kind):
                    mismatches.append(
                        f"{where}: checks kind claimed "
                        f"{claim['checks_kind']}, actual "
                        f"{expected.checks_kind}")
            if claim.get("mutants") is not None:
                killed, total = claim["mutants"]
                if (expected.mutants_killed, expected.mutants_total) != (killed, total):
                    mismatches.append(
                        f"{where}: mutants claimed {killed}/{total}, actual "
                        f"{expected.mutants_killed}/{expected.mutants_total} "
                        f"({expected.source})")
    return mismatches


def doc_claims(root: Path = ROOT) -> dict[str, dict[str, dict[str, Any]]]:
    """Parse the handwritten claims from both documentation pages."""
    index = (root / "docs" / "index.md").read_text(encoding="utf-8")
    bundled = (root / "docs" / "examples" / "bundled-examples.md").read_text(
        encoding="utf-8")
    return {
        "docs/index.md": parse_index_claims(index),
        "docs/examples/bundled-examples.md": parse_bundled_claims(bundled),
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Verify the example numbers claimed in the docs "
                    "(issue #126).")
    parser.add_argument("--json", action="store_true",
                        help="print {examples, mismatches} as one JSON object")
    parser.add_argument("--root", type=Path, default=ROOT,
                        help="repository root (default: this script's repo)")
    args = parser.parse_args(argv)

    truth = collect_numbers(args.root)
    mismatches = compare_claims(doc_claims(args.root), truth)
    if args.json:
        payload = {
            "examples": {name: numbers.as_dict()
                         for name, numbers in sorted(truth.items())},
            "mismatches": mismatches,
        }
        print(json.dumps(payload, indent=2, ensure_ascii=False))
    else:
        for name in EXAMPLES:
            numbers = truth[name]
            print(
                f"{name}: cells={numbers.cells} "
                f"emitter_checks={numbers.emitter_checks} "
                f"{numbers.checks_kind}={numbers.checks} "
                f"mutants={numbers.mutants_killed}/{numbers.mutants_total} "
                f"(source: {numbers.source})")
        for mismatch in mismatches:
            print(f"MISMATCH: {mismatch}")
        print("OK" if not mismatches else f"{len(mismatches)} mismatch(es)")
    return 1 if mismatches else 0


if __name__ == "__main__":
    raise SystemExit(main())
