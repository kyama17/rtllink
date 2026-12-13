#!/usr/bin/env bash
# issue #123 (PR2 corpus): rebuild the pinned Yosys JSON images under
# tests/fixtures/dogfood/corpus123/ from unmodified upstream RTL.
#
#   YOSYS=/path/to/yosys VERILOG_AXI_DIR=/path/to/verilog-axi \
#   VERILOG_ETHERNET_DIR=/path/to/verilog-ethernet \
#     ./scripts/build-corpus123-images.sh
#
# Pinned upstream commits (fail closed when a clone's HEAD differs):
#   verilog-axi       516bd5dadc3365b7f9e225d2af8fe0b8d804fe53
#   verilog-ethernet  77320a9471d19c7dd383914bc049e02d9f4f1ffb
#
# For each corpus fixture the Yosys script recorded in that fixture's
# design.toml [netlist] pipeline runs verbatim (relative paths, so `src`
# attributes carry no absolute path), the resulting data/<top>.json is moved
# to the fixture's netlist.json, and the sha256 / yosys pins in design.toml
# are refreshed.  The only normalisation is the pipeline's own
# `setundef -zero; opt_clean` (issue #115); there is no custom techmap and
# the upstream RTL under rtl/ is byte-identical to the pinned clones
# (checked with cmp before synthesis).
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
CORPUS="$ROOT/tests/fixtures/dogfood/corpus123"
YOSYS="${YOSYS:-yosys}"
AXI_PIN=516bd5dadc3365b7f9e225d2af8fe0b8d804fe53
ETH_PIN=77320a9471d19c7dd383914bc049e02d9f4f1ffb
AXI_DIR="${VERILOG_AXI_DIR:-/tmp/opencode/verilog-axi}"
ETH_DIR="${VERILOG_ETHERNET_DIR:-/tmp/opencode/verilog-ethernet}"

command -v "$YOSYS" >/dev/null 2>&1 || command -v "$(dirname "$YOSYS")" >/dev/null 2>&1 || {
  test -x "$YOSYS"
} || {
  echo "yosys not found: $YOSYS (set YOSYS to the OSS CAD Suite binary)" >&2
  exit 2
}

check_pin() { # dir pin label
  local dir="$1" pin="$2" label="$3" head
  [ -d "$dir/rtl" ] || { echo "$label clone not found: $dir (set VERILOG_*_DIR)" >&2; exit 2; }
  if [ -d "$dir/.git" ]; then
    head="$(git -C "$dir" rev-parse HEAD)"
    [ "$head" = "$pin" ] || {
      echo "$label HEAD $head != pinned $pin; refusing to rebuild" >&2; exit 2; }
  fi
}
check_pin "$AXI_DIR" "$AXI_PIN" verilog-axi
check_pin "$ETH_DIR" "$ETH_PIN" verilog-ethernet

# name:upstream-src-subdir pairs whose rtl/ copies must byte-match the clones.
check_same() { # fixture-file clone-file
  cmp -s "$1" "$2" || { echo "rtl mismatch (fixture vs pinned clone): $1" >&2; exit 2; }
}

build() { # fixture-dir top
  local fix="$1" top="$2" pipeline sha ver
  pipeline="$(python3 -c 'import sys,tomllib;print(tomllib.load(open(sys.argv[1],"rb"))["netlist"]["pipeline"])' "$fix/design.toml")"
  (cd "$fix" && mkdir -p data && "$YOSYS" -q -p "$pipeline")
  mv "$fix/data/$top.json" "$fix/netlist.json"
  rmdir "$fix/data"
  sha="$(sha256sum "$fix/netlist.json" | cut -d' ' -f1)"
  ver="$("$YOSYS" --version | head -n1)"
  python3 - "$fix/design.toml" "$sha" "$ver" <<'PY'
import re, sys
path, sha, ver = sys.argv[1], sys.argv[2], sys.argv[3]
text = open(path).read()
text = re.sub(r'^sha256 = ".*"$', f'sha256 = "{sha}"', text, count=1, flags=re.M)
text = re.sub(r'^yosys = ".*"$', f'yosys = "{ver}"', text, count=1, flags=re.M)
open(path, "w").write(text)
PY
  echo "$fix: sha256=$sha yosys=$ver"
}

E="$CORPUS/eth_axis_tx"; A="$CORPUS/arbiter"; L="$CORPUS/axil_adapter"
R="$CORPUS/eth_axis_rx"; F="$CORPUS/axi_fifo"
check_same "$E/rtl/eth_axis_tx.v" "$ETH_DIR/rtl/eth_axis_tx.v"
check_same "$E/rtl/COPYING.verilog-ethernet" "$ETH_DIR/COPYING"
check_same "$R/rtl/eth_axis_rx.v" "$ETH_DIR/rtl/eth_axis_rx.v"
check_same "$R/rtl/COPYING.verilog-ethernet" "$ETH_DIR/COPYING"
check_same "$A/rtl/arbiter.v" "$AXI_DIR/rtl/arbiter.v"
check_same "$A/rtl/priority_encoder.v" "$AXI_DIR/rtl/priority_encoder.v"
check_same "$A/rtl/COPYING.verilog-axi" "$AXI_DIR/COPYING"
check_same "$L/rtl/axil_adapter.v" "$AXI_DIR/rtl/axil_adapter.v"
check_same "$L/rtl/axil_adapter_rd.v" "$AXI_DIR/rtl/axil_adapter_rd.v"
check_same "$L/rtl/axil_adapter_wr.v" "$AXI_DIR/rtl/axil_adapter_wr.v"
check_same "$L/rtl/COPYING.verilog-axi" "$AXI_DIR/COPYING"
check_same "$F/rtl/axi_fifo.v" "$AXI_DIR/rtl/axi_fifo.v"
check_same "$F/rtl/axi_fifo_rd.v" "$AXI_DIR/rtl/axi_fifo_rd.v"
check_same "$F/rtl/axi_fifo_wr.v" "$AXI_DIR/rtl/axi_fifo_wr.v"
check_same "$F/rtl/COPYING.verilog-axi" "$AXI_DIR/COPYING"

build "$E" eth_axis_tx_wrap
build "$R" eth_axis_rx_wrap
build "$A" axi_arbiter_wrap
build "$L" axil_adapter_wrap
build "$F" axi_fifo
echo "corpus123 images rebuilt; re-run ./rtllink gen in a sandbox project to refresh gen/ goldens"
