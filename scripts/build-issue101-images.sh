#!/usr/bin/env bash
# issue #101: build two independent Yosys JSON images from the *same*
# unmodified SystemVerilog, then emit both generic Lean models.
#
#   YOSYS=/path/to/yosys YOSYS_SLANG_PLUGIN=/path/to/slang.so \
#     ./scripts/build-issue101-images.sh
#
# Both frontends are provided by the OSS CAD Suite 2025-01-20 image in the
# repository Dockerfile.  `rename` on the slang path only changes the module
# name so the two emitted Lean models can coexist in one checkout; the RTL
# source is byte-identical for both runs.  The script is committed and is
# therefore covered by signoff's pins.inputs hash.
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
EX="$ROOT/examples/issue101_counter"
YOSYS="${YOSYS:-yosys}"
SLANG="${YOSYS_SLANG_PLUGIN:-}"

command -v "$YOSYS" >/dev/null 2>&1 || {
  echo "yosys not found: $YOSYS (set YOSYS or use the rtllink:dev Docker image)" >&2
  exit 2
}
if [ -z "$SLANG" ]; then
  for candidate in \
      "$("$YOSYS" --version >/dev/null 2>&1 && dirname "$(command -v "$YOSYS")")/../share/yosys/plugins/slang.so" \
      /opt/oss-cad-suite/share/yosys/plugins/slang.so \
      /usr/lib/yosys/plugins/slang.so; do
    if [ -f "$candidate" ]; then SLANG="$candidate"; break; fi
  done
fi
[ -n "$SLANG" ] && [ -f "$SLANG" ] || {
  echo "slang.so not found (set YOSYS_SLANG_PLUGIN; OSS CAD Suite ships it)" >&2
  exit 2
}

cd "$EX"

# Image A: yosys' own SystemVerilog frontend.
"$YOSYS" -p "read_verilog -sv rtl/counter.sv; hierarchy -check -top counter; \
proc; opt_clean; flatten; write_json data/counter_yosys.json"

# Image B: yosys-slang plugin.  read_slang uses -y (include search dir), not -I.
# `setundef -zero` resolves slang's don't-care (x) mux arm to 0; the reset arm
# already selects 0, so this normalises the netlist without changing behaviour
# and keeps the image inside the generic emitter's two-valued cell set.
"$YOSYS" -m "$SLANG" -p "read_slang --std 1800-2017 -y rtl rtl/counter.sv; \
hierarchy -check -top counter; proc; opt_clean; flatten; \
setundef -zero; opt_clean; rename counter counter_slang; \
write_json data/counter_slang.json"

echo "issue101 image sha256:"
sha256sum data/counter_yosys.json data/counter_slang.json

# Emit both models with the generic emitter and mirror them into the Lean tree.
cd "$ROOT"
./rtllink gen "$EX/design.toml"
./rtllink gen "$EX/design.slang.toml"
cp "$EX/gen/CounterYosys.lean" "$ROOT/lean/RTLLink/Spec/Gen/CounterYosys.lean"
cp "$EX/gen/CounterSlang.lean" "$ROOT/lean/RTLLink/Spec/Gen/CounterSlang.lean"
echo "issue101: images + emitted models ready"
