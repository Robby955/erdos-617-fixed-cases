#!/bin/bash
# Run from a built copy of the source project, with the included audit directory.
set -euo pipefail
audit="$(cd "$(dirname "$0")" && pwd)"
test -f Solution.lean && test -f .lake/build/lib/lean/Solution.olean || {
  echo 'Run lake build Solution in the extracted source directory first.' >&2
  exit 1
}
export LEAN_NUM_THREADS=4
bin="$(lean --print-prefix)/bin"
scratch="$(mktemp -d "${TMPDIR:-/tmp}/audit617.XXXXXXXX")"
echo "Fresh output directory: $scratch"
"$bin/lean" --version
for name in Endpoints Normalization TwoSets Bridge; do
  echo "Checking $name"
  (cd "$audit" && shasum -a 256 "$name.lean")
  lake env lean -DwarningAsError=true -R "$audit" -o "$scratch/$name.olean" "$audit/$name.lean"
done
export LEAN_PATH="$scratch:$(lake env printenv LEAN_PATH)"
cd "$scratch"
check_module() {
  local name="$1"
  shift
  "$bin/leanexport" "$name" -- "$@" > "$name.ndjson"
  shasum -a 256 "$name.ndjson" >"$name.sha256"
  cat "$name.sha256"
  python3 -IBS - "$name.ndjson" > "$name.json" <<'PY'
import json
import sys
from pathlib import Path
print(json.dumps({
    'export_file_path': str(Path(sys.argv[1]).resolve()),
    'use_stdin': False,
    'permitted_axioms': ['propext','Classical.choice','Quot.sound'],
    'unpermitted_axiom_hard_error': True,
    'num_threads': 3, 'nat_extension': True, 'string_extension': True
}))
PY
  "$bin/leanchecker" --from-export "$name.ndjson"
  "$bin/lean4lean" --import "$name.ndjson"
  echo "Lean4Lean accepted $name"
  "$bin/nanoda_bin" "$name.json"
  echo "Nanoda accepted $name"
  shasum -a 256 -c "$name.sha256"
}
check_module Endpoints Endpoints.case{A,B,C,D,E,F,G,H,I,J,K,L}
check_module Normalization Normalization.upper Normalization.partition
check_module TwoSets TwoSets.bound TwoSets.sameThresholds
check_module Bridge Independent617.transport Independent617.uniform Independent617.least Independent617.remaining_range
echo AUDIT_REPLAY_OK
