#!/usr/bin/env bash
# issue #156 Task 3: real prim_fifo_sync parameter-sweep images for signoff-matrix.
#
#   YOSYS=/path/to/yosys-0.71 SLANG=/path/to/slang.so \
#     ./scripts/build-images.sh
#
# Reads the byte-unmodified OpenTitan RTL copied under rtl/ (same SHA-256 as
# external/opentitan/upstream/hw/ip/prim/rtl/ at commit
# d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e), runs yosys-slang read_slang and
# normalises only with `setundef -zero; opt_clean; rename prim_fifo_sync
# prim_fifo_sync_<id>`.  No patch and no shim is used.
#
# Pinned tools (OSS CAD Suite 2026-12-01):
#   yosys binary 7c3e3396b38c129dd7485be5a0a0f0da8e495a94c8fd486059e3bea043a588d6
#     Yosys 0.71+164 (git sha1 9e75a4385, Release, Clang /usr/bin/clang++ 21.1.8)
#   slang.so     1275fccfaa4a27552ff847bbbbd55a41fd8a07c7e0481ea6604411ac688dd1de
#   tarball      0c8a46ef2026f4672916534f2c417c55eb378988ad5961bb01b9c09ff7c1bb93
#     https://github.com/YosysHQ/oss-cad-suite-build/releases/download/2026-12-01/oss-cad-suite-linux-x64-20261201.tgz
#
# Outputs:
#   data/prim_fifo_sync_d2_p0.json  module prim_fifo_sync_d2  (Depth=2 Pass=0, 47 cells)
#   data/prim_fifo_sync_d4_p0.json  module prim_fifo_sync_d4  (Depth=4 Pass=0, 51 cells)
#   data/prim_fifo_sync_d2_p1.json  module prim_fifo_sync_p1  (Depth=2 Pass=1, 53 cells)
#
# After regenerating, run from the repository root:
#   ./rtllink gen <this design>  (for each matrix model/gen_out override)
# and update the pins in design.toml / tests/test_issue156_matrix.py only
# after a deliberate reviewed re-pin.
set -euo pipefail

HERE="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)"
PROJECT="$(cd -- "$HERE/.." && pwd)"
YOSYS="${YOSYS:-/tmp/opencode/ocs-second/oss-cad-suite/bin/yosys}"
SLANG="${SLANG:-/tmp/opencode/ocs-second/oss-cad-suite/share/yosys/plugins/slang.so}"

PIN_YOSYS="7c3e3396b38c129dd7485be5a0a0f0da8e495a94c8fd486059e3bea043a588d6"
PIN_SLANG="1275fccfaa4a27552ff847bbbbd55a41fd8a07c7e0481ea6604411ac688dd1de"
PIN_VERSION="Yosys 0.71+164 (git sha1 9e75a4385, Release, Clang /usr/bin/clang++ 21.1.8)"
PIN_RTL_SYNC="2655befe56a70ee672c2f1259a82ef2beb2adf429ed0405bcf26bea7c4de3630"
PIN_RTL_CNT="be647efa36aa4228db8a9151ac07c83a95cdd9aef71a4488fa619a876d809fbc"
PIN_RTL_UTIL="6c351089d10f1188c33fe1c8019b81f2159111c09ad8ac356c576045f5f719d1"

sha256_of() { sha256sum "$1" | cut -d' ' -f1; }

[ -x "$YOSYS" ] || { echo "yosys not found: $YOSYS" >&2; exit 2; }
[ -f "$SLANG" ] || { echo "slang.so not found: $SLANG" >&2; exit 2; }
[ "$(sha256_of "$YOSYS")" = "$PIN_YOSYS" ] || {
  echo "yosys binary sha256 mismatch (expected $PIN_YOSYS)" >&2; exit 2; }
[ "$(sha256_of "$SLANG")" = "$PIN_SLANG" ] || {
  echo "slang.so sha256 mismatch (expected $PIN_SLANG)" >&2; exit 2; }
[ "$("$YOSYS" -V | head -1)" = "$PIN_VERSION" ] || {
  echo "yosys version mismatch (expected $PIN_VERSION)" >&2; exit 2; }

for pair in \
  "rtl/prim_fifo_sync.sv:$PIN_RTL_SYNC" \
  "rtl/prim_fifo_sync_cnt.sv:$PIN_RTL_CNT" \
  "rtl/prim_util_pkg.sv:$PIN_RTL_UTIL"; do
  file="${pair%%:*}"; want="${pair##*:}"
  [ "$(sha256_of "$PROJECT/$file")" = "$want" ] || {
    echo "RTL byte mismatch: $file" >&2; exit 2; }
done

mkdir -p "$PROJECT/data"
cd "$PROJECT"

build_one() {
  local id="$1" depth="$2" pass="$3" module="$4"
  local out="data/prim_fifo_sync_${id}.json"
  "$YOSYS" -q -m "$SLANG" -p "\
read_slang --std 1800-2017 -D SYNTHESIS -y rtl \
  -G Depth=${depth} -G Width=8 -G Pass=${pass} \
  -G OutputZeroIfEmpty=1 -G Secure=0 -G NeverClears=0 \
  rtl/prim_util_pkg.sv rtl/prim_fifo_sync_cnt.sv rtl/prim_fifo_sync.sv; \
hierarchy -check -top prim_fifo_sync; proc; opt_clean; flatten; \
setundef -zero; opt_clean; \
rename prim_fifo_sync ${module}; \
write_json ${out}"
  sha256sum "$out"
}

build_one d2_p0 2 0 prim_fifo_sync_d2
build_one d4_p0 4 0 prim_fifo_sync_d4
build_one d2_p1 2 1 prim_fifo_sync_p1
