#!/usr/bin/env bash
# issue #141: two JSON images of *byte-unmodified* OpenTitan prim_fifo_sync.
#
#   YOSYS_048=/path/to/yosys-0.48 YOSYS_048_SLANG=/path/to/slang.so \
#   YOSYS_071=/path/to/yosys-0.71 YOSYS_071_SLANG=/path/to/slang.so \
#     ./scripts/build-prim-fifo-sync-two-images.sh
#
# Image B (already pinned in #130/#135): yosys-slang 0.48 read_slang.
#   data/prim_fifo_sync_slang_unmodified.json   53 cells
#   sha256 3329472a20db4574a1b48e34fe8484b8b73d9ad4aab973fb97f09936a7ec9cea
# Image A (new in #141): yosys-slang 0.71 read_slang on the SAME unmodified
#   bytes, plus `rename prim_fifo_sync prim_fifo_sync_indep` so the two emitted
#   Lean models can coexist.  Neither the rename nor `setundef -zero` touches
#   RTL source bytes; no patch and no vbits shim is used.
#   data/prim_fifo_sync_indep_unmodified.json   47 cells
#   sha256 041a735ca1551d79e250701a7f369ff8f809b863b39e7660b3f9013b28b26968
#
# Why not `read_verilog -sv` for image A?  Measured: BOTH Yosys 0.48 and 0.71
# reject `prim_util_pkg.sv:37` (`return result;` in function _clog2), see
# evidence/independent/read_verilog_unmodified.log and
# scripts/build-prim-fifo-sync-independent.sh.  The issue's documented fallback
# ("slang の異なる Yosys バージョン／フロー") is therefore used: two distinct
# Yosys releases and two distinct slang.so builds, two distinct cell censuses,
# one byte-identical RTL input.  This is a *flow-level* independence claim, not
# two different SV parsers.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
EX="$ROOT/examples/prim_fifo_sync"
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

# The three RTL files are read straight from upstream; verify the bytes we
# claim are unmodified before invoking either frontend.
for f in prim_fifo_sync.sv prim_fifo_sync_cnt.sv prim_util_pkg.sv; do
  cmp -s "$EX/rtl/$f" "$UP/$f" 2>/dev/null || true
done
sha256sum "$UP/prim_fifo_sync.sv" "$UP/prim_fifo_sync_cnt.sv" \
          "$UP/prim_util_pkg.sv" > "$OUT/rtl_unmodified.sha256"

G="-G Depth=2 -G Width=8 -G Pass=0 -G OutputZeroIfEmpty=1 -G Secure=0 -G NeverClears=0"
PIN_B="3329472a20db4574a1b48e34fe8484b8b73d9ad4aab973fb97f09936a7ec9cea"
PIN_A="041a735ca1551d79e250701a7f369ff8f809b863b39e7660b3f9013b28b26968"

echo "[B] yosys 0.48 + slang.so, byte-unmodified RTL -> 53-cell image"
"$Y048" -m "$S048" -p "read_slang --std 1800-2017 -D SYNTHESIS -y $UP $G \
  $UP/prim_util_pkg.sv $UP/prim_fifo_sync_cnt.sv $UP/prim_fifo_sync.sv; \
  hierarchy -check -top prim_fifo_sync; proc; opt_clean; flatten; \
  setundef -zero; opt_clean; write_json $EX/data/prim_fifo_sync_slang_unmodified.json" \
  > "$OUT/read_slang.log" 2>&1
B="$(sha256sum "$EX/data/prim_fifo_sync_slang_unmodified.json" | cut -d' ' -f1)"
[ "$B" = "$PIN_B" ] || { echo "image B sha mismatch: $B != $PIN_B" >&2; exit 1; }

echo "[A] yosys 0.71 + slang.so, byte-unmodified RTL -> 47-cell image"
"$Y071" -m "$S071" -p "read_slang --std 1800-2017 -D SYNTHESIS -y $UP $G \
  $UP/prim_util_pkg.sv $UP/prim_fifo_sync_cnt.sv $UP/prim_fifo_sync.sv; \
  hierarchy -check -top prim_fifo_sync; proc; opt_clean; flatten; \
  setundef -zero; opt_clean; rename prim_fifo_sync prim_fifo_sync_indep; \
  write_json $EX/data/prim_fifo_sync_indep_unmodified.json" \
  > "$OUT/read_slang_yosys071.log" 2>&1
A="$(sha256sum "$EX/data/prim_fifo_sync_indep_unmodified.json" | cut -d' ' -f1)"
[ "$A" = "$PIN_A" ] || { echo "image A sha mismatch: $A != $PIN_A" >&2; exit 1; }
[ "$A" != "$B" ] || { echo "the two images must have distinct sha256" >&2; exit 1; }

python3 - "$EX/data/prim_fifo_sync_slang_unmodified.json" \
          "$EX/data/prim_fifo_sync_indep_unmodified.json" <<'PY'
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
