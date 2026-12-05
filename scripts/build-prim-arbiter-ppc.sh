#!/usr/bin/env bash
# Reproduce the pinned 18-cell OpenTitan prim_arbiter_ppc JSON image.
#
#   YOSYS=/path/to/yosys-0.71 ./scripts/build-prim-arbiter-ppc.sh
#
# M1 consumes the checked-in image; this script is its byte-level recipe.
# The upstream RTL must be present at external/opentitan/upstream/hw/ip/prim/rtl
# (the pinned commit's prim_arbiter_ppc.sv and prim_leading_one_ppc.sv).
set -euo pipefail

HERE="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd -- "$HERE/.." && pwd)"
EXAMPLE="$ROOT/examples/prim_arbiter_ppc"
REFERENCE="$EXAMPLE/data/prim_arbiter_ppc_n4_edp0.json"
EXPECTED_SHA256="ad9c1233b6296bd85181a036da8058bd309d0471654d6b0d61b3ba35a8064d1c"
UPSTREAM="$ROOT/external/opentitan/upstream/hw/ip/prim/rtl"
BUILD="$EXAMPLE/build"
OUT="${OUT:-$BUILD/prim_arbiter_ppc_n4_edp0.json}"

YOSYS="${YOSYS:-$(command -v yosys || true)}"
if [ -z "$YOSYS" ] || [ ! -x "$YOSYS" ]; then
  echo "build-prim-arbiter-ppc.sh: set YOSYS to a Yosys 0.71+ binary" >&2
  exit 2
fi
VERSION="$("$YOSYS" -V | head -n1)"
case "$VERSION" in
  *"Yosys 0.71"*) ;;
  *) echo "pinned to Yosys 0.71; got $VERSION" >&2; [ "${ALLOW_ANY_YOSYS:-0}" = 1 ] || exit 2 ;;
esac

if [ ! -f "$UPSTREAM/prim_arbiter_ppc.sv" ]; then
  echo "missing upstream prim_arbiter_ppc.sv at $UPSTREAM" >&2
  echo "fetch the pinned OpenTitan commit before rebuilding" >&2
  exit 2
fi

rm -rf "$BUILD"
mkdir -p "$BUILD/work/hw/ip/prim/rtl" "$BUILD/work/shimA" "$BUILD/upstream"
cp -a "$UPSTREAM/." "$BUILD/upstream/"
( cd "$BUILD/upstream" && patch -p1 < "$ROOT/external/opentitan/patches/prim_arbiter_ppc.patch" )
# The shimA/ relative name is part of the byte pin.
cp "$BUILD/upstream/prim_arbiter_ppc.sv" "$BUILD/work/shimA/prim_arbiter_ppc.sv"
cp "$EXAMPLE/rtl/prim_util_pkg.sv" "$BUILD/work/shimA/prim_util_pkg.sv"
cp "$EXAMPLE/rtl/prim_leading_one_ppc.sv" "$BUILD/work/shimA/prim_leading_one_ppc.sv"
cp "$BUILD/upstream/prim_assert.sv" "$BUILD/upstream/prim_flop_macros.sv" \
  "$BUILD/upstream/"*.svh "$BUILD/work/hw/ip/prim/rtl/"

( cd "$BUILD/work" && "$YOSYS" -q -p "\
read_verilog -sv -I hw/ip/prim/rtl shimA/prim_util_pkg.sv \
  shimA/prim_leading_one_ppc.sv shimA/prim_arbiter_ppc.sv; \
chparam -set N 4 -set EnDataPort 0 prim_arbiter_ppc; \
hierarchy -top prim_arbiter_ppc; proc; opt_clean; flatten; \
delete t:\$scopeinfo; opt_clean; write_json $OUT" )

ACTUAL="$(sha256sum "$OUT" | cut -d' ' -f1)"
[ "$ACTUAL" = "$EXPECTED_SHA256" ] || {
  echo "sha256 mismatch: expected $EXPECTED_SHA256, got $ACTUAL" >&2; exit 1; }
echo "reproduced $OUT"; echo "  sha256 $ACTUAL"; echo "  yosys  $VERSION"
