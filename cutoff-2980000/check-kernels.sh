#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
k="$(lean --print-prefix)/bin"
export LEAN_NUM_THREADS=4
cd pair
"$k/lean" --version
shasum -a 256 Challenge.ndjson Solution.ndjson comparator.json
config=$(mktemp "${TMPDIR:-/tmp}/nanoda.XXXXXXXX")
trap 'rm -f "$config"' EXIT
python3 -IBS - "$config" <<'PY'
import sys
import json
from pathlib import Path
c=json.loads(Path("comparator.json").read_text())
n=dict(export_file_path=str(Path("Solution.ndjson").resolve()),use_stdin=False,permitted_axioms=c['permitted_axioms'],unpermitted_axiom_hard_error=True,num_threads=3,nat_extension=True,string_extension=True)
Path(sys.argv[1]).write_text(json.dumps(n))
PY
"$k/leanchecker" --from-export Solution.ndjson
echo "Lean accepted"
"$k/lean4lean" --import Solution.ndjson
echo "Lean4Lean accepted"
"$k/nanoda_bin" "$config"
echo "Nanoda accepted"
shasum -a 256 Solution.ndjson
