#!/usr/bin/env bash
# Rebuild from source, or audit the archived export with --stored.
set -euo pipefail
cd "$(dirname "$0")"
base=$PWD
mode=${1:---build}
if [[ "$mode" != --build && "$mode" != --stored ]]; then
    echo "Usage: bash replay.sh [--build|--stored]" >&2
    exit 2
fi
export LEAN_NUM_THREADS=4
standard=${EXPORT_CHECKER:-$(command -v leanchecker)}
independent=${LEAN4LEAN:-$(command -v lean4lean)}
nanoda=${NANODA:-$(command -v nanoda_bin)}
for exe in "$standard" "$independent" "$nanoda"; do
    test -x "$exe"
    shasum -a 256 "$exe"
done
shasum -a 256 -c sources.sha256
d=$(mktemp -d "${TMPDIR:-/tmp}/cutoff25-XXXXXXXX")
echo "Replay directory $d"
cp roots.txt export.sha256 "$d/"
if [[ "$mode" == --stored ]]; then
    test -f proof.ndjson.gz || { echo "Stored export missing. Run with --build to regenerate it." >&2; exit 1; }
    gzip -dc proof.ndjson.gz > "$d/proof.ndjson"
else
    exporter=${LEAN_EXPORTER:-$(command -v lean4export)}
    test -x "$exporter"
    shasum -a 256 "$exporter"
    test "$(lean -g)" = 6a10ac8c22beadecabdbb0919c2b50214762f91d
    lean --version
    lake build
    python3 -IBS - <<'PY'
import json, subprocess
from pathlib import Path
for item in json.loads(Path("lake-manifest.json").read_text())["packages"]:
    cmd = ["git","-C",str(Path(".lake/packages") / item["name"])]
    sha = subprocess.check_output([*cmd,"rev-parse","HEAD"],text=True).strip()
    if sha != item["rev"]:
        raise SystemExit("Wrong revision for "+item["name"])
    subprocess.run([*cmd,"diff","--quiet","HEAD","--"],check=True)
    print(item["name"],sha)
PY
    export LEAN_PATH="$(lake env printenv LEAN_PATH)"
    roots=()
    while read -r name; do roots+=("$name"); done < roots.txt
    "$exporter" Tao101a -- "${roots[@]}" > "$d/proof.ndjson"
fi
cd "$d"
shasum -a 256 -c export.sha256
cat export.sha256
python3 -IBS "$base/inspect_export.py" proof.ndjson
python3 -IBS - <<'PY'
from pathlib import Path
import json
Path("nanoda.json").write_text(json.dumps(dict(
    export_file_path=str(Path("proof.ndjson").resolve()), use_stdin=False,
    permitted_axioms=["propext","Classical.choice","Quot.sound"],
    unpermitted_axiom_hard_error=True, num_threads=3,
    nat_extension=True, string_extension=True)))
PY
python3 -IBS "$base/audit.py" "$d"
"$standard" --from-export "$d/proof.ndjson"
echo 'Lean accepted'
"$independent" --import "$d/proof.ndjson"
echo 'Lean4Lean accepted'
"$nanoda" "$d/nanoda.json"
echo 'Nanoda accepted'
shasum -a 256 -c export.sha256
expect_rejection() {
    local label=$1 pattern=$2 status=0
    shift 2
    "$@" > "$label.invalid.log" 2>&1 || status=$?
    test "$status" -ne 0
    grep -Ei -m 3 "$pattern" "$label.invalid.log"
    echo "$label rejected the negative control, exit $status"
}
expect_rejection Lean 'type mismatch.*Davis617.missing' "$standard" --from-export "$d/reject.ndjson"
expect_rejection Lean4Lean 'type mismatch.*Davis617.missing' "$independent" --import "$d/reject.ndjson"
expect_rejection Nanoda 'def_eq|type mismatch' "$nanoda" "$d/reject.json"
shasum -a 256 -c export.sha256
echo "REPLAY_OK $mode"
