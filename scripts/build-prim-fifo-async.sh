#!/usr/bin/env bash
# Reproduce the pinned 59-cell OpenTitan prim_fifo_async JSON image.
#
#   YOSYS=/path/to/yosys-0.71 ./scripts/build-prim-fifo-async.sh
#
# The pinned image uses the documented shim flow.  `frontend = "slang"` in
# design.toml parses the unmodified closure instead, but a slang-generated
# JSON has different `src` attributes / netlist and must be re-pinned.
set -euo pipefail

HERE="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd -- "$HERE/.." && pwd)"
EXAMPLE="$ROOT/examples/prim_fifo_async"
REFERENCE="$EXAMPLE/data/prim_fifo_async_d4_w8.json"
EXPECTED_SHA256="290a762bae2606e2605c7f2bc39c7c5d3b1a7bb4ee048215b320dd9710025d08"
UPSTREAM="$ROOT/external/opentitan/upstream/hw/ip/prim/rtl"
BUILD="$EXAMPLE/build"
OUT="${OUT:-$BUILD/prim_fifo_async_d4_w8.json}"

YOSYS="${YOSYS:-$(command -v yosys || true)}"
if [ -z "$YOSYS" ] || [ ! -x "$YOSYS" ]; then
  echo "build-prim-fifo-async.sh: set YOSYS to a Yosys 0.71+ binary" >&2
  exit 2
fi
VERSION="$("$YOSYS" -V | head -n1)"
case "$VERSION" in
  *"Yosys 0.71"*) ;;
  *) echo "pinned to Yosys 0.71; got $VERSION" >&2; [ "${ALLOW_ANY_YOSYS:-0}" = 1 ] || exit 2 ;;
esac

if [ ! -f "$UPSTREAM/prim_fifo_async.sv" ]; then
  echo "missing upstream prim_fifo_async.sv at $UPSTREAM" >&2
  echo "fetch the pinned OpenTitan commit before rebuilding" >&2
  exit 2
fi

rm -rf "$BUILD"
mkdir -p "$BUILD/work/shim" "$BUILD/work/upstream"
cp "$UPSTREAM/"*.sv "$UPSTREAM/"*.svh "$BUILD/work/upstream/"
cp "$ROOT/external/opentitan/shim/prim_util_pkg.sv" "$BUILD/work/shim/"
cp "$EXAMPLE/rtl/prim_flop_2sync.sv" "$BUILD/work/shim/"

( cd "$BUILD/work" && "$YOSYS" -q -p "\
read_verilog -sv -I upstream -I shim shim/prim_util_pkg.sv \
  shim/prim_flop_2sync.sv upstream/prim_fifo_async.sv; \
chparam -set Depth 4 -set Width 8 -set OutputZeroIfEmpty 0 \
  -set OutputZeroIfInvalid 0 prim_fifo_async; \
hierarchy -top prim_fifo_async; proc; opt_clean; flatten; \
delete t:\$scopeinfo; opt_clean; write_json $OUT" )

ACTUAL="$(sha256sum "$OUT" | cut -d' ' -f1)"
[ "$ACTUAL" = "$EXPECTED_SHA256" ] || {
  echo "sha256 mismatch: expected $EXPECTED_SHA256, got $ACTUAL" >&2; exit 1; }
CELLS="$(python3 -c 'import json,sys; print(len(json.load(open(sys.argv[1]))["modules"]["prim_fifo_async"]["cells"]))' "$OUT")"
[ "$CELLS" = 59 ] || { echo "cell count $CELLS != 59" >&2; exit 1; }
echo "reproduced $OUT"; echo "  sha256 $ACTUAL"; echo "  cells  $CELLS"; echo "  yosys  $VERSION"
