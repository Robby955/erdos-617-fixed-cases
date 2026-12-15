"""Reconstruct the 13,500 proof from three pinned source archives, using Python 3.11+."""
import argparse
import hashlib
import json
import shutil
import subprocess
import sys
import tarfile
import tempfile
from pathlib import Path
from urllib.request import urlopen

ROOT = Path(__file__).resolve().parent
WANLI = "a25bdef7621d8f5017abedc499c74dc741a4c023"
SOURCES = {
    "wanli": ("wanli1145/erdos-617-cutoff-17000", WANLI),
    "sne": ("Robby955/erdos-617-fixed-cases", "8936756814f61542811d4b2652d630baee9da950"),
    "roe": ("AndreRoehrig/optimization-constants-certificates", "08f9d3795bdcbfa2bdba6e7b618c4f0b4083fdf8"),
}


def verify(data, digest, name):
    if hashlib.sha256(data).hexdigest() != digest:
        raise ValueError(f"SHA-256 mismatch for {name}")


def relative(name):
    path = Path(name)
    if path.is_absolute() or ".." in path.parts:
        raise ValueError(name)
    return path


def run(folder, script, *args):
    subprocess.run([sys.executable, "-IBS", script, *args], cwd=folder, check=True)


def unpack_inputs(tmp, archives):
    """Verify each input before running the pinned upstream preparation program."""
    root = tmp / "wanli"
    prefix = f"erdos-617-cutoff-17000-{WANLI}/"
    lock = json.loads((ROOT / "upstream.json").read_text())
    with tarfile.open(archives["wanli"], "r:gz") as tar:
        for name, digest in lock.items():
            f = root / relative(name)
            member = tar.getmember(prefix + name)
            if not member.isfile():
                raise ValueError(name)
            data = tar.extractfile(member).read()
            verify(data, digest, name)
            f.parent.mkdir(parents=True, exist_ok=True)
            f.write_bytes(data)
    # The upstream build checks the listed Sneiderman and Röhrig inputs by hash.
    run(root, "prepare.py", "--sne", archives["sne"], "--roe", archives["roe"])
    return root / "project"


def revise(source, operations):
    """Replace disjoint half-open character ranges of a pinned UTF-8 file."""
    cursor = 0
    parts = []
    for start, end, replacement in operations:
        if not cursor <= start <= end <= len(source):
            raise ValueError("Overlapping or out-of-range edits")
        if isinstance(replacement, list):
            first, last = replacement
            if not 0 <= first < last <= len(source):
                raise ValueError("Out-of-range source reference")
            replacement = source[first:last]
        parts.extend((source[cursor:start], replacement))
        cursor = end
    parts.append(source[cursor:])
    text = "".join(parts)
    for name in ("Arrivals", "Simultaneous"):
        marker = "{{" + name + "}}\n"
        if marker in text:
            text = text.replace(marker, (ROOT / "lemmas" / (name + ".lean.inc")).read_text())
    return text.encode()


def build(base, dest):
    expected = json.loads((ROOT / "inputs.json").read_text())
    edits = json.loads((ROOT / "edits.json").read_text())
    for name, digest in expected.items():
        path = relative(name)
        text = (base / path).read_text(encoding="utf-8")
        data = revise(text, edits.pop(name, []))
        verify(data, digest, name)
        target = dest / path
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_bytes(data)
    if edits:
        raise ValueError(f"Unused edits for {sorted(edits)}")
    lean = dest / "lean"
    for name in ("cases.txt", "profiles.txt", "Match.lean", "CheckFinal.lean"):
        shutil.copyfile(ROOT / name, dest / name)
    for name in ("Bound.lean", "Challenge.lean", "comparator.json"):
        shutil.copyfile(ROOT / name, lean / name)

    seed = "lean/New617/StrongPair.lean"
    run(dest, "bin/seed.py", "13500", "1632", "-o", seed, "--cert", "cert/seed.json")
    run(lean, "../bin/generate.py")
    manifest = (ROOT / "sources.sha256").read_bytes()
    receipt = json.loads((ROOT / "evidence/cutoff-13500-receipt.json").read_text())
    verify(manifest, receipt["compiled_source_list_sha256"], "sources.sha256")
    hashes = {name: h for h, name in (s.split() for s in manifest.decode().splitlines())}
    actual = {f.relative_to(lean).as_posix() for f in lean.rglob("*") if f.is_file()}
    if actual != set(hashes) or len(actual) != 144:
        raise ValueError(f"Wrong source set {actual.symmetric_difference(hashes)}")
    for name, digest in hashes.items():
        verify((lean / relative(name)).read_bytes(), digest, name)
    print("Matched all 144 files in the Linux Comparator input.", flush=True)

    run(dest, "bin/check_seed.py", "cert/seed.json", "--lean", seed)
    run(dest, "bin/check_tables.py", "13500")
    checks = ROOT / "checks"
    run(dest, checks / "scalar.py", "lean/New617/Shrink.lean")
    for check in ("independent.py", "fee.py", "controls.py"):
        run(dest, checks / check, dest)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--archives", type=Path, help="offline folder with wanli.tar.gz, sne.tar.gz and roe.tar.gz")
    args = parser.parse_args()
    project = ROOT / "project"
    if project.exists():
        sys.exit("project already exists. Use a fresh directory.")
    with tempfile.TemporaryDirectory(dir=ROOT) as work:
        tmp = Path(work)
        archives = {}
        for key, (repo, rev) in SOURCES.items():
            name = key + ".tar.gz"
            if args.archives is not None:
                archives[key] = args.archives.resolve() / name
            else:
                archives[key] = tmp / name
                url = f"https://codeload.github.com/{repo}/tar.gz/{rev}"
                print(f"Fetching {repo} at {rev}", flush=True)
                with urlopen(url, timeout=180) as src, archives[key].open("xb") as dst:
                    shutil.copyfileobj(src, dst)
        base = unpack_inputs(tmp, archives)
        build(base, tmp / "proof")
        (tmp / "proof").rename(project)
    print("13,500 source and arithmetic verified. Run Lean separately as described in README.md.")


if __name__ == "__main__":
    main()
