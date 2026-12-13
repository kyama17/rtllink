# Architecture & Internal Docs

## Repository layout

```text
rtllink/
├── cli/rtllink/        Python 3.9+ stdlib-only CLI & emitters
├── lean/RTLLink/       Lean 4.36 library (cells, protocol, XVal, Reduce, BVDecideBridge)
├── examples/           Bundled verification blocks (design.toml, RTL, pinned JSON, audit)
├── tests/              Regression test suite & dogfooding fixtures
├── scripts/            Netlist image regeneration scripts (requires Yosys)
├── docs/               User documentation & internal design specs
├── zensical.toml       Zensical documentation site configuration
└── .github/workflows/  CI, PyPI publish, GHCR Docker, and GitHub Pages workflows
```

## Internal design & specification documents

For deep-dive engineering notes, milestone history, and sign-off contract details, refer to the repository's internal documentation:

- [Design Document (`DESIGN.md`)](../DESIGN.md) — Architecture, trust boundaries, and milestone notes (M0–M3).
- [Sign-off Specification (`SIGNOFF.md`)](../SIGNOFF.md) — `signoff-v1` manifest schema, gate table, and evidence rules.
- [Release Notes (`RELEASE_NOTES.md`)](../RELEASE_NOTES.md) — Version history and known limitations.
- [Scale Benchmarks (`benchmark_scale.md`)](../benchmark_scale.md) — Word-level `BitVec` and `bv_decide` scaling notes.
