#!/usr/bin/env bash
# issue #156 Task 1: true second SystemVerilog frontend image for *byte-unmodified*
# OpenTitan prim_fifo_sync.
#
#   SV2V=/path/to/sv2v YOSYS=/path/to/yosys-0.71 \
#     ./scripts/build-prim-fifo-sync-sv2v-image.sh
#
# Frontend lineage is independent of the two yosys-slang `read_slang` images
# (prim_fifo_sync_slang_unmodified.json = 53 cells, prim_fifo_sync_indep_unmodified.json
# = 47 cells):
#
#   sv2v v0.0.13 (Haskell SystemVerilog -> Verilog-2005 converter)
#     + Yosys 0.71 built-in `read_verilog` frontend
#
# The upstream RTL bytes are read straight from
# external/opentitan/upstream/hw/ip/prim/rtl/ and never patched or shimmed.
# `prim_util_pkg.sv` keeps its upstream `return result;` function body; sv2v
# lowers it and Yosys read_verilog parses the converted Verilog.
#
# sv2v resolves prim_count_pkg while parsing the unselected `if (Secure)`
# generate branch of prim_fifo_sync_cnt.sv.  The unmodified upstream
# prim_count_pkg.sv from the same pinned OpenTitan commit is fetched into the
# gitignored build directory (never into external/opentitan/upstream/) with a
# SHA-256 pin.  With Secure=0 the branch is elaborated away and contributes no
# cells to the output netlist.
#
# All intermediate files live under examples/prim_fifo_sync/build/sv2v/ and
# all tool invocations run with paths relative to the repo root so the Yosys
# `src` attributes (and therefore the JSON image hash) are deterministic.
#
# Pinned tool/input artifacts (SHA-256):
#   sv2v-Linux.zip   552799a1d76cd177b9b4cc63a3e77823a3d2a6eb4ec006569288abeff28e1ff8
#   sv2v binary      b80a8ac6212aa72a196d9d6129cda35f16dbfa799ec61848c46321f845b6b635
#   yosys binary     7c3e3396b38c129dd7485be5a0a0f0da8e495a94c8fd486059e3bea043a588d6
#                    (Yosys 0.71+164 git sha1 9e75a4385, oss-cad-suite 2026-12-01
#                     tarball 0c8a46ef2026f4672916534f2c417c55eb378988ad5961bb01b9c09ff7c1bb93)
#   prim_count_pkg   8e465ed25b7d59f29faf0f315243a774cf0e50d178ec2068d8c71983cb2f18df
#                    (OpenTitan commit d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e)
#
# Output:
#   examples/prim_fifo_sync/data/prim_fifo_sync_sv2v_unmodified.json
#   module prim_fifo_sync_sv2v, 49 cells, sha256
#   ba518a83a4f702f3b04da8ad329418b1597086362ff489497b2f2826aadb4497
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
EX="$ROOT/examples/prim_fifo_sync"
UP="$ROOT/external/opentitan/upstream/hw/ip/prim/rtl"
OUT="$EX/evidence/sv2v"
BUILD="$EX/build/sv2v"

SV2V="${SV2V:-/tmp/opencode/tools/sv2v-v0.0.13/sv2v-Linux/sv2v}"
YOSYS="${YOSYS:-/tmp/opencode/ocs-second/oss-cad-suite/bin/yosys}"

PIN_SV2V_BIN="b80a8ac6212aa72a196d9d6129cda35f16dbfa799ec61848c46321f845b6b635"
PIN_YOSYS_BIN="7c3e3396b38c129dd7485be5a0a0f0da8e495a94c8fd486059e3bea043a588d6"
PIN_YOSYS_VERSION="Yosys 0.71+164 (git sha1 9e75a4385, Release, Clang /usr/bin/clang++ 21.1.8)"
PIN_COUNT_PKG="8e465ed25b7d59f29faf0f315243a774cf0e50d178ec2068d8c71983cb2f18df"
COUNT_PKG_URL="https://raw.githubusercontent.com/lowRISC/opentitan/d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e/hw/ip/prim/rtl/prim_count_pkg.sv"

PIN_RTL_SYNC="2655befe56a70ee672c2f1259a82ef2beb2adf429ed0405bcf26bea7c4de3630"
PIN_RTL_CNT="be647efa36aa4228db8a9151ac07c83a95cdd9aef71a4488fa619a876d809fbc"
PIN_RTL_UTIL="6c351089d10f1188c33fe1c8019b81f2159111c09ad8ac356c576045f5f719d1"
PIN_IMAGE="ba518a83a4f702f3b04da8ad329418b1597086362ff489497b2f2826aadb4497"

sha256_of() { sha256sum "$1" | cut -d' ' -f1; }

[ -x "$SV2V" ] || { echo "sv2v not found: $SV2V" >&2; exit 2; }
[ -x "$YOSYS" ] || { echo "yosys not found: $YOSYS" >&2; exit 2; }
[ -d "$UP" ] || { echo "missing upstream RTL: $UP" >&2; exit 2; }

[ "$(sha256_of "$SV2V")" = "$PIN_SV2V_BIN" ] || {
  echo "sv2v binary sha256 mismatch (expected $PIN_SV2V_BIN)" >&2; exit 2; }
"$SV2V" --version | grep -q '^sv2v v0\.0\.13$' || {
  echo "sv2v version mismatch (expected v0.0.13)" >&2; exit 2; }
[ "$(sha256_of "$YOSYS")" = "$PIN_YOSYS_BIN" ] || {
  echo "yosys binary sha256 mismatch (expected $PIN_YOSYS_BIN)" >&2; exit 2; }
version="$("$YOSYS" -V | head -1)"
[ "$version" = "$PIN_YOSYS_VERSION" ] || {
  echo "yosys version mismatch: $version (expected $PIN_YOSYS_VERSION)" >&2; exit 2; }

# The three RTL files must be byte-unmodified at the pinned hashes.
for pair in \
  "prim_fifo_sync.sv:$PIN_RTL_SYNC" \
  "prim_fifo_sync_cnt.sv:$PIN_RTL_CNT" \
  "prim_util_pkg.sv:$PIN_RTL_UTIL"; do
  file="${pair%%:*}"; want="${pair##*:}"
  got="$(sha256_of "$UP/$file")"
  [ "$got" = "$want" ] || {
    echo "RTL byte mismatch: $file ($got != $want)" >&2; exit 2; }
done

mkdir -p "$OUT" "$BUILD"
rm -rf "${BUILD:?}"/*
cd "$ROOT"

UP_REL="external/opentitan/upstream/hw/ip/prim/rtl"
BUILD_REL="examples/prim_fifo_sync/build/sv2v"
IMAGE_REL="examples/prim_fifo_sync/data/prim_fifo_sync_sv2v_unmodified.json"
COUNT_PKG_REL="$BUILD_REL/prim_count_pkg.sv"

sha256sum "$UP_REL/prim_fifo_sync.sv" "$UP_REL/prim_fifo_sync_cnt.sv" \
          "$UP_REL/prim_util_pkg.sv" > "$OUT/rtl_unmodified.sha256"
{
  echo "$PIN_SV2V_BIN  sv2v"
  echo "$PIN_YOSYS_BIN  yosys"
} > "$OUT/tool_binaries.sha256"
{
  echo "sv2v_binary=$PIN_SV2V_BIN"
  echo "sv2v_version=sv2v v0.0.13"
  echo "sv2v_release_url=https://github.com/zachjs/sv2v/releases/download/v0.0.13/sv2v-Linux.zip"
  echo "sv2v_zip_sha256=552799a1d76cd177b9b4cc63a3e77823a3d2a6eb4ec006569288abeff28e1ff8"
  echo "yosys_binary=$PIN_YOSYS_BIN"
  echo "yosys_version=$PIN_YOSYS_VERSION"
  echo "yosys_tarball=oss-cad-suite-linux-x64-20261201.tgz"
  echo "yosys_tarball_sha256=0c8a46ef2026f4672916534f2c417c55eb378988ad5961bb01b9c09ff7c1bb93"
  echo "prim_count_pkg_url=$COUNT_PKG_URL"
  echo "prim_count_pkg_openTitan_commit=d1ab82dcb108f7d3d1cc9742eee3ab4858a4457e"
  echo "prim_count_pkg_sha256=$PIN_COUNT_PKG"
  echo "prim_fifo_sync.sv_sha256=$PIN_RTL_SYNC"
  echo "prim_fifo_sync_cnt.sv_sha256=$PIN_RTL_CNT"
  echo "prim_util_pkg.sv_sha256=$PIN_RTL_UTIL"
  echo "image_sha256=$PIN_IMAGE"
} > "$OUT/tools_and_inputs.txt"

if [ -n "${PRIM_COUNT_PKG_SRC:-}" ]; then
  cp "$PRIM_COUNT_PKG_SRC" "$COUNT_PKG_REL"
else
  curl -fsSL --max-time 60 "$COUNT_PKG_URL" -o "$COUNT_PKG_REL"
fi
got="$(sha256_of "$COUNT_PKG_REL")"
[ "$got" = "$PIN_COUNT_PKG" ] || {
  echo "prim_count_pkg.sv sha mismatch: $got != $PIN_COUNT_PKG" >&2; exit 2; }

echo "[sv2v] converting byte-unmodified RTL (upstream return/2-D array intact)"
{
  echo "\$ sv2v -I $UP_REL -y $UP_REL -D SYNTHESIS --top=prim_fifo_sync \\"
  echo "    $UP_REL/prim_util_pkg.sv $COUNT_PKG_REL \\"
  echo "    $UP_REL/prim_fifo_sync_cnt.sv $UP_REL/prim_fifo_sync.sv \\"
  echo "    -w $BUILD_REL/prim_fifo_sync_sv2v.v"
  "$SV2V" -I "$UP_REL" -y "$UP_REL" -D SYNTHESIS --top=prim_fifo_sync \
    "$UP_REL/prim_util_pkg.sv" "$COUNT_PKG_REL" \
    "$UP_REL/prim_fifo_sync_cnt.sv" "$UP_REL/prim_fifo_sync.sv" \
    -w "$BUILD_REL/prim_fifo_sync_sv2v.v"
} > "$OUT/sv2v.log" 2>&1

echo "[yosys] read_verilog on sv2v output -> 49-cell prim_fifo_sync_sv2v image"
"$YOSYS" -p "read_verilog -sv $BUILD_REL/prim_fifo_sync_sv2v.v; \
  chparam -set Depth 2 -set Width 8 -set Pass 0 -set OutputZeroIfEmpty 1 \
          -set Secure 0 -set NeverClears 0 prim_fifo_sync; \
  hierarchy -check -top prim_fifo_sync; proc; opt_clean; flatten; \
  setundef -zero; opt_clean; delete t:\$scopeinfo; opt_clean; \
  rename prim_fifo_sync prim_fifo_sync_sv2v; \
  write_json $IMAGE_REL" \
  > "$OUT/sv2v_yosys.log" 2>&1

GOT="$(sha256_of "$EX/data/prim_fifo_sync_sv2v_unmodified.json")"
[ "$GOT" = "$PIN_IMAGE" ] || {
  echo "image sha mismatch: $GOT != $PIN_IMAGE" >&2; exit 1; }

python3 - "$EX/data/prim_fifo_sync_sv2v_unmodified.json" <<'PY'
import collections, json, sys
blob = json.load(open(sys.argv[1]))
name = next(iter(blob["modules"]))
mod = blob["modules"][name]
census = collections.Counter(c["type"] for c in mod["cells"].values())
print(f"    {sys.argv[1].split('/')[-1]}: module={name} "
      f"cells={sum(census.values())} census={dict(sorted(census.items()))}")
PY
echo "sv2v image OK: $GOT"
