#!/usr/bin/env bash
# Opt-in real SBY E2E evidence for issue #137.
#
# Runs a real SymbiYosys binary once over the small SVA fixture in
# tests/fixtures/issue137_sby/ and writes three artifacts under --out:
#   sby.log        SBY's own logfile.txt (verbatim tool bytes)
#   coverage.xml   SBY's JUnit XML property/coverage inventory (verbatim)
#   sva.json       a kind=rtllink.sva-evidence result JSON (#59 schema)
#
# The result JSON is made ONLY from real tool output: the status file decides
# `result`, and generated_at is this run's UTC clock.  Nothing is faked and no
# dry-run mode exists.  This script is environment-dependent and is never
# invoked by CI; tests/test_issue137_sby_e2e.py is likewise opt-in.
#
# Usage:
#   bash scripts/run-sby-e2e.sh --out examples/prim_fifo_sync/evidence/sva/issue137
#   RTLLINK_SBY=/path/to/sby bash scripts/run-sby-e2e.sh --out /tmp/e2e
#
# Exit codes: 0 PASS; 1 SBY ran but did not PASS; 2 usage/IO error;
# 127 no usable SBY binary.
set -euo pipefail

usage() {
  cat <<'EOF'
usage: run-sby-e2e.sh [--out DIR] [--sby PATH] [--design NAME] [--top NAME] [--depth N]
  --out DIR     output directory (inside this repo); default evidence/sva/issue137
  --sby PATH    SBY binary (else $RTLLINK_SBY, PATH, or the OSS CAD Suite path)
  --design NAME design label for the result JSON (default prim_fifo_sync)
  --top NAME    top label for the result JSON (default prim_fifo_sync)
  --depth N     BMC depth (default 8)
EOF
}

SBY=""
OUT=""
DESIGN="prim_fifo_sync"
TOP="prim_fifo_sync"
DEPTH="8"

while [[ $# -gt 0 ]]; do
  case "$1" in
    --sby)    SBY="${2:-}";    shift 2 ;;
    --out)    OUT="${2:-}";    shift 2 ;;
    --design) DESIGN="${2:-}"; shift 2 ;;
    --top)    TOP="${2:-}";    shift 2 ;;
    --depth)  DEPTH="${2:-}";  shift 2 ;;
    -h|--help) usage; exit 0 ;;
    *) echo "run-sby-e2e: unknown argument: $1" >&2; usage >&2; exit 2 ;;
  esac
done

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
ROOT="$(cd "$SCRIPT_DIR/.." && pwd)"
FIXTURE="$ROOT/tests/fixtures/issue137_sby"

if [[ ! -n "$DESIGN" || ! -n "$TOP" ]]; then
  echo "run-sby-e2e: --design and --top must be non-empty" >&2
  exit 2
fi
if [[ ! "$DEPTH" =~ ^[0-9]+$ ]] || (( DEPTH < 1 )); then
  echo "run-sby-e2e: --depth must be a positive integer (got '$DEPTH')" >&2
  exit 2
fi
for needed in sby_e2e.sv sby_e2e.sby; do
  if [[ ! -f "$FIXTURE/$needed" ]]; then
    echo "run-sby-e2e: missing fixture file: $FIXTURE/$needed" >&2
    exit 2
  fi
done

# Resolve the real tool.  Never silently fall back to a mock.
if [[ -z "$SBY" ]]; then
  SBY="${RTLLINK_SBY:-}"
fi
if [[ -z "$SBY" ]] && command -v sby >/dev/null 2>&1; then
  SBY="$(command -v sby)"
fi
if [[ -z "$SBY" && -x /tmp/opencode/oss-cad-suite/oss-cad-suite/bin/sby ]]; then
  SBY="/tmp/opencode/oss-cad-suite/oss-cad-suite/bin/sby"
fi
if [[ -z "$SBY" || ! -x "$SBY" ]]; then
  echo "run-sby-e2e: no usable SBY binary (set RTLLINK_SBY or install OSS CAD Suite; got '${SBY}')" >&2
  exit 127
fi

# --out must stay inside the repo: #59 hashes repo-relative artifact paths.
[[ -n "$OUT" ]] || OUT="evidence/sva/issue137"
case "$OUT" in
  /*) ;;
  *) OUT="$PWD/$OUT" ;;
esac
mkdir -p "$OUT"
OUT="$(cd "$OUT" && pwd -P)"
if [[ "$OUT" != "$ROOT" && "$OUT" != "$ROOT"/* ]]; then
  echo "run-sby-e2e: --out must be inside the repository ($ROOT): $OUT" >&2
  exit 2
fi

work="$(mktemp -d "${TMPDIR:-/tmp}/rtllink-sby-e2e.XXXXXX")"
trap 'rm -rf "$work"' EXIT
cp "$FIXTURE/sby_e2e.sv" "$work/sby_e2e.sv"
sed "s/^depth .*/depth ${DEPTH}/" "$FIXTURE/sby_e2e.sby" > "$work/sby_e2e.sby"

set +e
( cd "$work" && "$SBY" -f sby_e2e.sby ) > "$work/run.log" 2>&1
rc=$?
set -e

status="ERROR"
if [[ -f "$work/sby_e2e/status" ]]; then
  status="$(awk 'NR == 1 { print $1 }' "$work/sby_e2e/status")"
fi
case "$status" in
  PASS|FAIL|UNKNOWN|TIMEOUT|ERROR) ;;
  *) status="ERROR" ;;
esac

# Keep the real tool bytes even on a failed run, for diagnosis.
if [[ -f "$work/sby_e2e/logfile.txt" ]]; then
  cp "$work/sby_e2e/logfile.txt" "$OUT/sby.log"
fi
if [[ -f "$work/sby_e2e/sby_e2e.xml" ]]; then
  cp "$work/sby_e2e/sby_e2e.xml" "$OUT/coverage.xml"
fi

if (( rc != 0 )) || [[ "$status" != "PASS" ]]; then
  echo "run-sby-e2e: SBY did not PASS (rc=$rc, status=$status)" >&2
  tail -n 20 "$work/run.log" >&2 || true
  exit 1
fi

[[ -f "$OUT/sby.log" && -f "$OUT/coverage.xml" ]] || {
  echo "run-sby-e2e: SBY PASS but did not produce logfile.txt / XML coverage" >&2
  exit 2
}

sby_version="$("$SBY" --version 2>/dev/null | head -n 1)"
[[ -n "$sby_version" ]] || sby_version="sby"
generated_at="$(date -u +%Y-%m-%dT%H:%M:%SZ)"

python3 - "$OUT/sva.json" "$DESIGN" "$TOP" "$sby_version" "$status" "$generated_at" <<'PY'
import json
import sys

target, design, top, version, result, generated_at = sys.argv[1:]
document = {
    "schema_version": 1,
    "kind": "rtllink.sva-evidence",
    "design": design,
    "top": top,
    "tool": "sby",
    "version": version,
    "command": "sby -f sby_e2e.sby",
    "result": result,
    "generated_at": generated_at,
    "log": "sby.log",
    "coverage": "coverage.xml",
}
with open(target, "w", encoding="utf-8") as handle:
    json.dump(document, handle, ensure_ascii=False, indent=2)
    handle.write("\n")
PY

echo "run-sby-e2e: sby=$SBY result=$status"
echo "  log:      $OUT/sby.log"
echo "  coverage: $OUT/coverage.xml"
echo "  evidence: $OUT/sva.json"
