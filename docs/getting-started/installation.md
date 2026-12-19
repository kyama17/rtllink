# Installation

`rtllink` (`v0.5.14`) can be used in three ways depending on whether you only need the Python CLI, full Lean 4 kernel proofs, or a ready-to-run container with Yosys and `yosys-slang`.

## Comparison of installation methods

| Capability | PyPI wheel (`pip install rtllink`) | Source checkout (`pip install -e .`) | GHCR container (`ghcr.io/kyama17/rtllink:v0.5.14`) |
| --- | :---: | :---: | :---: |
| `rtllink init <dir>` | Yes | Yes | Yes |
| `rtllink doctor <design.toml>` | Yes | Yes | Yes |
| `synth` (with local Yosys) | Yes | Yes | Yes (Yosys + `yosys-slang` included) |
| `spec --sva`, `gen`, `crosscheck` | Yes | Yes | Yes |
| `audit`, `check`, `signoff --gate` | CLI only (requires Lean checkout for Lean proofs) | **Full Lean 4 + mathlib evidence** | **Full Lean 4 + mathlib + Yosys** |
| Bundled `examples/` | Not bundled | Included | Included |

!!! warning "Wheel vs. Source Checkout for `signoff`"
    The PyPI wheel deliberately omits `lean-toolchain`, `lake-manifest.json`, and the `lean/` library so that `signoff` cannot attest to a Lean/mathlib environment that is not present. To run `signoff`, `signoff --gate`, or Lean-backed `audit`, use a **source checkout** or the **GHCR container**.

---

## Option 1: Source checkout (recommended for full verification)

### Prerequisites

- **Python 3.9+** (stdlib only — no third-party Python dependencies required)
- **Lean 4.36.0** + **Lake** (via `elan`) with **mathlib v4.36.0**
- *Optional*: **Yosys** (and `yosys-slang` if using `frontend = "slang"`). Bundled examples include pinned Yosys JSON images so Yosys is not needed to run them.

### Setup

```bash
git clone https://github.com/kyama17/rtllink.git
cd rtllink

# Install Lean 4.36.0 if not already installed
curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh -s -- -y --default-toolchain leanprover/lean4:v4.36.0

# Resolve Lean dependencies (and optionally fetch prebuilt mathlib oleans)
lake update
lake exe cache get

# Build the Lean library
lake build

# Optional: install the `rtllink` CLI in editable mode
pip install -e .
```

You can also invoke `./rtllink` directly from the repository root without running `pip install`.

---

## Option 2: PyPI wheel (CLI & standalone scaffolding)

For lightweight scaffolding, SVA lowering, netlist generation, and Python cross-checking:

```bash
python -m pip install rtllink
rtllink init my-block
cd my-block
rtllink doctor design.toml
```

---

## Option 3: Prebuilt Docker image (GHCR)

The repository publishes a container image on `v*` tags containing Python, Lean 4.36.0, pre-cached mathlib, Yosys, and `yosys-slang`:

```bash
docker pull ghcr.io/kyama17/rtllink:v0.5.14
docker run --rm -it -v "$PWD":/work -w /work ghcr.io/kyama17/rtllink:v0.5.14 rtllink doctor
```

---

## Verify your environment with `doctor`

Run `rtllink doctor` to inspect your toolchain and pinned netlist status:

```bash
# In a source checkout (checks examples/prim_fifo_sync/design.toml by default)
./rtllink doctor

# Or point to a specific design.toml
rtllink doctor path/to/design.toml

# Machine-readable JSON output
rtllink doctor path/to/design.toml --json
```

If a project created with `rtllink init` has not been synthesized yet (`sha256 = "unpinned"`), `doctor` reports the toolchain health and reminds you to run `rtllink synth` before `inventory`, `gen`, or `crosscheck`.
