#!/usr/bin/env bash
# issue #130 stage 3+4 pre-flight / blocker reproducer for prim_fifo_sync.
#
#   YOSYS=/path/to/yosys YOSYS_SLANG_PLUGIN=/path/to/slang.so \
#     ./scripts/build-prim-fifo-sync-independent.sh
#
# This script does NOT graduate prim_fifo_sync.  It records, with real tools,
# exactly where the "unmodified SV -> two independent frontends -> generic
# emitter -> kernel decide" plan stops.  See the Planner design on issue #130
# (https://github.com/kyama17/rtllink/issues/130#issuecomment-7688196205).
#
#   * Image B (read_slang) IS produced from byte-unmodified OpenTitan RTL.
#   * Image A (read_verilog -sv) is attempted from the same unmodified RTL and
#     is expected to FAIL: Yosys 0.48's Verilog frontend has no `return` in a
#     function, which upstream prim_util_pkg.sv uses.  The failure signature is
#     asserted below so a silent regression cannot be mistaken for success.
#
# No patch and no vbits shim is applied: the three source files are read
# straight from external/opentitan/upstream/hw/ip/prim/rtl/.  `-D SYNTHESIS`
# selects OpenTitan's stock dummy assertion macros; it does not touch RTL
# bytes.  `setundef -zero` is the only netlist normalisation applied.
set -uo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
EX="$ROOT/examples/prim_fifo_sync"
UPSTREAM="$ROOT/external/opentitan/upstream/hw/ip/prim/rtl"
OUT_DIR="${OUT_DIR:-$EX/build/independent-unmodified}"
YOSYS="${YOSYS:-$ROOT/../oss-cad-suite/oss-cad-suite/bin/yosys}"
if ! command -v "$YOSYS" >/dev/null 2>&1; then
  YOSYS="$(command -v yosys || true)"
fi
SLANG="${YOSYS_SLANG_PLUGIN:-}"
if [ -z "$SLANG" ]; then
  for candidate in \
    "$(dirname "$(command -v "$YOSYS" 2>/dev/null || echo /usr/bin/yosys)")/../share/yosys/plugins/slang.so" \
    /tmp/opencode/oss-cad-suite/oss-cad-suite/share/yosys/plugins/slang.so \
    /opt/oss-cad-suite/share/yosys/plugins/slang.so; do
    if [ -f "$candidate" ]; then SLANG="$candidate"; break; fi
  done
fi

PIN_SLANG="${PIN_SLANG:-$(sha256sum "$EX/data/prim_fifo_sync_slang_unmodified.json" \
  2>/dev/null | cut -d' ' -f1 || true)}"
mkdir -p "$OUT_DIR"
SLANG_JSON="$OUT_DIR/prim_fifo_sync_slang_unmodified.json"
YOSYS_LOG="$OUT_DIR/read_verilog_unmodified.log"

[ -d "$UPSTREAM" ] || { echo "missing upstream RTL: $UPSTREAM" >&2; exit 2; }
[ -x "$YOSYS" ] || { echo "yosys not found (set YOSYS)" >&2; exit 2; }
[ -n "$SLANG" ] && [ -f "$SLANG" ] || {
  echo "slang.so not found (set YOSYS_SLANG_PLUGIN)" >&2; exit 2;
}

G="-G Depth=2 -G Width=8 -G Pass=0 -G OutputZeroIfEmpty=1 -G Secure=0 -G NeverClears=0"

# ---- Image B: the one image that really comes out of unmodified SV. --------
echo "[B] read_slang on byte-unmodified OpenTitan RTL"
"$YOSYS" -m "$SLANG" -p "read_slang --std 1800-2017 -D SYNTHESIS -y $UPSTREAM $G \
  $UPSTREAM/prim_util_pkg.sv $UPSTREAM/prim_fifo_sync_cnt.sv \
  $UPSTREAM/prim_fifo_sync.sv; \
  hierarchy -check -top prim_fifo_sync; proc; opt_clean; flatten; \
  setundef -zero; opt_clean; write_json $SLANG_JSON" \
  > "$OUT_DIR/read_slang.log" 2>&1 || {
    echo "read_slang failed; see $OUT_DIR/read_slang.log" >&2; exit 1;
  }

ACTUAL="$(sha256sum "$SLANG_JSON" | cut -d' ' -f1)"
echo "    sha256 $ACTUAL"
if [ -n "$PIN_SLANG" ] && [ "$ACTUAL" != "$PIN_SLANG" ]; then
  echo "    PIN MISMATCH: expected $PIN_SLANG" >&2
  echo "    (regenerate with PIN_SLANG=$ACTUAL only after a deliberate re-pin)" >&2
  exit 1
fi

python3 - "$SLANG_JSON" <<'PY'
import collections, json, sys
cells = json.load(open(sys.argv[1]))["modules"]["prim_fifo_sync"]["cells"]
census = collections.Counter(c["type"] for c in cells.values())
unsupported = ("$aldff", "$bwmux", "$bmux", "$demux")
print("    cells", len(cells), dict(sorted(census.items())))
for cell in unsupported:
    if cell in census:
        print("    generic emitter blocker: unsupported cell", cell, census[cell])
PY

# ---- Image A: expected failure, asserted so it cannot silently pass. -------
echo "[A] read_verilog -sv on the SAME byte-unmodified RTL (expected to fail)"
if "$YOSYS" -p "read_verilog -sv -I $UPSTREAM \
  $UPSTREAM/prim_util_pkg.sv $UPSTREAM/prim_fifo_sync_cnt.sv \
  $UPSTREAM/prim_fifo_sync.sv; \
  chparam -set Depth 2 -set Width 8 -set Pass 0 -set OutputZeroIfEmpty 1 \
  -set Secure 0 -set NeverClears 0 prim_fifo_sync; \
  hierarchy -check -top prim_fifo_sync; proc; opt_clean; flatten; \
  setundef -zero; opt_clean; write_json $OUT_DIR/prim_fifo_sync_yosys_attempt.json" \
  > "$YOSYS_LOG" 2>&1; then
  echo "    UNEXPECTED SUCCESS: image A now builds unmodified; revisit the design" >&2
  exit 1
fi
if ! grep -q "prim_util_pkg.sv:.*syntax error, unexpected TOK_ID" "$YOSYS_LOG"; then
  echo "    unexpected failure signature; see $YOSYS_LOG" >&2
  exit 1
fi
echo "    expected blocker reproduced: Yosys 0.48 read_verilog rejects \`return\`"
echo "    in unmodified prim_util_pkg.sv (log: $YOSYS_LOG)"

echo "stage 3+4 is NOT graduated: 1/2 images, no generic models, no kernel proof"
echo "slang image: $SLANG_JSON"
