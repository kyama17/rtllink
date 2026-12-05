#!/usr/bin/env bash
# Regenerate the pinned prim_fifo_sync Yosys JSON image (M0 reference).
#
#   YOSYS=/path/to/yosys-0.71 ./scripts/build-prim-fifo-sync.sh
#
# M0 does not need Yosys: the checked-in image is consumed directly.  This
# script is the reproducible recipe for the byte-level pin.  Yosys 0.71 is
# required because the SHA-256 below is version-sensitive.
set -euo pipefail

HERE="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd -- "$HERE/.." && pwd)"
EXAMPLE="$ROOT/examples/prim_fifo_sync"
REFERENCE="$EXAMPLE/data/prim_fifo_d2_w8.json"
EXPECTED_SHA256="7be1fd1f3ab16d52ac13b35cd8a83d20008d99c84f945019eda8b2f3e3da74b6"
BUILD="$EXAMPLE/build"
OUT="${OUT:-$BUILD/prim_fifo_d2_w8.json}"

YOSYS="${YOSYS:-$(command -v yosys || true)}"
if [ -z "$YOSYS" ] || [ ! -x "$YOSYS" ]; then
  echo "build-prim-fifo-sync.sh: set YOSYS to a Yosys 0.71+ binary" >&2
  exit 2
fi
VERSION="$("$YOSYS" -V | head -n1)"
case "$VERSION" in
  *"Yosys 0.71"*) ;;
  *)
    echo "build-prim-fifo-sync.sh: this image is pinned to Yosys 0.71; got:" >&2
    echo "  $VERSION" >&2
    [ "${ALLOW_ANY_YOSYS:-0}" = "1" ] || exit 2
    ;;
esac

# Reproduce the relative layout that produced the reference JSON: the patched
# top file at the working-directory root, the RTL closure flat under upstream/,
# and the vbits shim under shim/.  Yosys records these relative names in each
# cell's `src` attribute, so the layout is part of the byte-level pin.
UPSTREAM="$ROOT/external/opentitan/upstream/hw/ip/prim/rtl"
PATCH="$ROOT/external/opentitan/patches/prim_fifo_sync.patch"
SHIM="$ROOT/external/opentitan/shim/prim_util_pkg.sv"
if [ ! -d "$UPSTREAM" ]; then
  echo "build-prim-fifo-sync.sh: missing upstream RTL at $UPSTREAM" >&2
  echo "  copy the pinned OpenTitan prim RTL there before rebuilding" >&2
  exit 2
fi

rm -rf "$BUILD"
mkdir -p "$BUILD/work/upstream" "$BUILD/work/shim"
cp -a "$UPSTREAM"/. "$BUILD/upstream/"
( cd "$BUILD/upstream" && patch -p1 < "$PATCH" )
cp "$BUILD/upstream"/*.sv "$BUILD/upstream"/*.svh "$BUILD/work/upstream/" 2>/dev/null || true
cp "$BUILD/upstream/prim_fifo_sync.sv" "$BUILD/work/prim_fifo_sync.sv"
cp "$SHIM" "$BUILD/work/shim/prim_util_pkg.sv"
mkdir -p "$(dirname "$OUT")"

( cd "$BUILD/work" && "$YOSYS" -q -p "\
read_verilog -sv -I upstream -I shim \
  shim/prim_util_pkg.sv \
  upstream/prim_fifo_sync_cnt.sv \
  prim_fifo_sync.sv; \
chparam -set Depth 2 -set Width 8 -set Pass 0 -set OutputZeroIfEmpty 1 \
  -set Secure 0 -set NeverClears 0 prim_fifo_sync; \
hierarchy -top prim_fifo_sync; proc; opt_clean; flatten; \
delete t:\$scopeinfo; opt_clean; write_json $OUT" )

ACTUAL="$(sha256sum "$OUT" | cut -d' ' -f1)"
if [ "$ACTUAL" != "$EXPECTED_SHA256" ]; then
  echo "build-prim-fifo-sync.sh: JSON sha256 mismatch" >&2
  echo "  expected $EXPECTED_SHA256" >&2
  echo "  actual   $ACTUAL" >&2
  exit 1
fi
echo "reproduced $OUT"
echo "  sha256 $ACTUAL"
echo "  yosys  $VERSION"
