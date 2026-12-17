#!/usr/bin/env bash
# issue #156 Task 4: two JSON images of *byte-unmodified* OpenTitan
# prim_arbiter_ppc (N=4, EnDataPort=1, DW=8) at upstream commit
# d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e.
#
#   YOSYS_048=/path/to/yosys-0.48 YOSYS_048_SLANG=/path/to/slang.so \
#   YOSYS_071=/path/to/yosys-0.71 YOSYS_071_SLANG=/path/to/slang.so \
#     ./scripts/build-prim-arbiter-wide-two-images.sh
#
# Upstream files read directly from external/opentitan/upstream (byte-identical
# copies live in examples/prim_arbiter_wide/rtl_unmodified/ for configs/tests):
#   prim_arbiter_ppc.sv      19ab16fc0bad6b1963360ac4b42c72f9eb9c030761c1cf652f622efd8d29f802
#   prim_leading_one_ppc.sv  5fd9c8bc227da9d599e6f7cdf7acf75214c7e0e776e0e30892be6fc9d71106c9
#   prim_util_pkg.sv         6c351089d10f1188c33fe1c8019b81f2159111c09ad8ac356c576045f5f719d1
#   prim_assert.sv / prim_assert_*_macros.svh / prim_flop_macros.sv (unmodified)
#
# No patch and no shim are used.  Both images are produced by yosys-slang
# read_slang; image B is Yosys 0.48+80 + slang.so with
# `rename prim_arbiter_ppc prim_arbiter_wide_slang`, image A is Yosys 0.71+164 +
# slang.so with `rename prim_arbiter_ppc prim_arbiter_wide_indep` so the two
# emitted Lean models (and the #172 prim_arbiter_ppc proof) have distinct
# namespaces.  The only netlist normalisation is `setundef -zero`.  This is a
# flow-level independence claim (two Yosys releases / two slang.so builds from
# one byte-identical RTL input), not two different SystemVerilog parsers.
#
#   data/prim_arbiter_wide_slang_unmodified.json  23 cells  (module prim_arbiter_wide_slang)
#   sha256 497726d018a655ec8adaf1b8e8364dd8a159418571a1161e1529a4b79a94b7ec
#   data/prim_arbiter_wide_indep_unmodified.json  23 cells  (module prim_arbiter_wide_indep)
#   sha256 7e21df6fe1ffc8c8133351888eae5ec473c725f5148f51655762444c8869b12c
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
EX="$ROOT/examples/prim_arbiter_wide"
UP="$ROOT/external/opentitan/upstream/hw/ip/prim/rtl"
OUT="$EX/evidence/independent"
mkdir -p "$OUT"

Y048="${YOSYS_048:-/tmp/opencode/oss-cad-suite/oss-cad-suite/bin/yosys}"
S048="${YOSYS_048_SLANG:-/tmp/opencode/oss-cad-suite/oss-cad-suite/share/yosys/plugins/slang.so}"
Y071="${YOSYS_071:-/tmp/opencode/ocs-second/oss-cad-suite/bin/yosys}"
S071="${YOSYS_071_SLANG:-/tmp/opencode/ocs-second/oss-cad-suite/share/yosys/plugins/slang.so}"

for pair in "$Y048:$S048" "$Y071:$S071"; do
  y="${pair%%:*}"; s="${pair##*:}"
  [ -x "$y" ] || { echo "yosys not found: $y" >&2; exit 2; }
  [ -f "$s" ] || { echo "slang.so not found: $s" >&2; exit 2; }
done
[ -d "$UP" ] || { echo "missing upstream RTL: $UP" >&2; exit 2; }

for f in prim_arbiter_ppc.sv prim_leading_one_ppc.sv prim_util_pkg.sv \
         prim_assert.sv prim_assert_dummy_macros.svh prim_assert_sec_cm.svh \
         prim_assert_standard_macros.svh prim_assert_yosys_macros.svh \
         prim_flop_macros.sv; do
  [ -f "$UP/$f" ] || { echo "missing upstream file: $UP/$f" >&2; exit 2; }
  cmp -s "$EX/rtl_unmodified/$f" "$UP/$f" || {
    echo "rtl_unmodified copy differs from upstream: $f" >&2; exit 1;
  }
done
UPSTREAM_REL="external/opentitan/upstream/hw/ip/prim/rtl"
( cd "$ROOT" && sha256sum \
    "$UPSTREAM_REL/prim_arbiter_ppc.sv" \
    "$UPSTREAM_REL/prim_leading_one_ppc.sv" \
    "$UPSTREAM_REL/prim_util_pkg.sv" \
    "$UPSTREAM_REL/prim_assert.sv" \
    "$UPSTREAM_REL/prim_assert_dummy_macros.svh" \
    "$UPSTREAM_REL/prim_assert_sec_cm.svh" \
    "$UPSTREAM_REL/prim_assert_standard_macros.svh" \
    "$UPSTREAM_REL/prim_assert_yosys_macros.svh" \
    "$UPSTREAM_REL/prim_flop_macros.sv" ) > "$OUT/rtl_unmodified.sha256"
L048="$(cd "$(dirname "$Y048")/.." && pwd)/libexec/yosys"
L071="$(cd "$(dirname "$Y071")/.." && pwd)/libexec/yosys"
{
  echo "opentitan_commit=d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e"
  echo "opentitan_license=Apache-2.0"
  echo "yosys_048_version=$("$Y048" -V | head -n1)"
  echo "yosys_048_wrapper_sha256=$(sha256sum "$Y048" | cut -d' ' -f1)"
  echo "yosys_048_libexec_sha256=$(sha256sum "$L048" | cut -d' ' -f1)"
  echo "yosys_048_slang_sha256=$(sha256sum "$S048" | cut -d' ' -f1)"
  echo "yosys_071_version=$("$Y071" -V | head -n1)"
  echo "yosys_071_wrapper_sha256=$(sha256sum "$Y071" | cut -d' ' -f1)"
  echo "yosys_071_libexec_sha256=$(sha256sum "$L071" | cut -d' ' -f1)"
  echo "yosys_071_slang_sha256=$(sha256sum "$S071" | cut -d' ' -f1)"
  echo "params=N=4,EnDataPort=1,DW=8"
} > "$OUT/tools_and_inputs.txt"

G="-G N=4 -G EnDataPort=1 -G DW=8"
PIN_B="497726d018a655ec8adaf1b8e8364dd8a159418571a1161e1529a4b79a94b7ec"
PIN_A="7e21df6fe1ffc8c8133351888eae5ec473c725f5148f51655762444c8869b12c"

echo "[B] yosys 0.48 + slang.so, byte-unmodified RTL -> 23-cell image"
( cd "$ROOT" && "$Y048" -m "$S048" -p "read_slang --std 1800-2017 -D SYNTHESIS -y $UPSTREAM_REL $G \
  $UPSTREAM_REL/prim_util_pkg.sv $UPSTREAM_REL/prim_leading_one_ppc.sv $UPSTREAM_REL/prim_arbiter_ppc.sv; \
  hierarchy -check -top prim_arbiter_ppc; proc; opt_clean; flatten; \
  setundef -zero; opt_clean; rename prim_arbiter_ppc prim_arbiter_wide_slang; \
  write_json examples/prim_arbiter_wide/data/prim_arbiter_wide_slang_unmodified.json" ) \
  > "$OUT/read_slang.log" 2>&1
B="$(sha256sum "$EX/data/prim_arbiter_wide_slang_unmodified.json" | cut -d' ' -f1)"
[ "$B" = "$PIN_B" ] || { echo "image B sha mismatch: $B != $PIN_B" >&2; exit 1; }

echo "[A] yosys 0.71 + slang.so, byte-unmodified RTL -> 23-cell renamed image"
( cd "$ROOT" && "$Y071" -m "$S071" -p "read_slang --std 1800-2017 -D SYNTHESIS -y $UPSTREAM_REL $G \
  $UPSTREAM_REL/prim_util_pkg.sv $UPSTREAM_REL/prim_leading_one_ppc.sv $UPSTREAM_REL/prim_arbiter_ppc.sv; \
  hierarchy -check -top prim_arbiter_ppc; proc; opt_clean; flatten; \
  setundef -zero; opt_clean; rename prim_arbiter_ppc prim_arbiter_wide_indep; \
  write_json examples/prim_arbiter_wide/data/prim_arbiter_wide_indep_unmodified.json" ) \
  > "$OUT/read_slang_yosys071.log" 2>&1
A="$(sha256sum "$EX/data/prim_arbiter_wide_indep_unmodified.json" | cut -d' ' -f1)"
[ "$A" = "$PIN_A" ] || { echo "image A sha mismatch: $A != $PIN_A" >&2; exit 1; }
[ "$A" != "$B" ] || { echo "the two images must have distinct sha256" >&2; exit 1; }

python3 - "$EX/data/prim_arbiter_wide_slang_unmodified.json" \
          "$EX/data/prim_arbiter_wide_indep_unmodified.json" <<'PY'
import collections, json, sys
for path in sys.argv[1:]:
    blob = json.load(open(path))
    mod = next(iter(blob["modules"].values()))
    census = collections.Counter(c["type"] for c in mod["cells"].values())
    print(f"    {path.split('/')[-1]}: module={next(iter(blob['modules']))} "
          f"cells={sum(census.values())} census={dict(sorted(census.items()))}")
PY
echo "two images OK (distinct sha256, byte-unmodified RTL):"
echo "  B $B"
echo "  A $A"
