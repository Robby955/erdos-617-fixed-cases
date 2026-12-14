"""Rebuild the 139,900 Lean project from checked inputs. Python 3.11+."""

import argparse
import hashlib
import io
import re
import shutil
import subprocess
import sys
import tarfile
import tempfile
import urllib.request
from pathlib import Path

ROOT = Path(__file__).resolve().parent
REV = "08f9d3795bdcbfa2bdba6e7b618c4f0b4083fdf8"
REPO = "optimization-constants-certificates"
URL = f"https://codeload.github.com/AndreRoehrig/{REPO}/tar.gz/{REV}"
PREFIX = f"{REPO}-{REV}/balanced-coloring-200000/"


def manifest(path):
    return {name: sha for sha, name in (line.split() for line in path.read_text().splitlines())}


def check(raw, digest, name):
    if hashlib.sha256(raw).hexdigest() != digest:
        raise ValueError(f"Wrong SHA-256 for {name}")


def dependency(folder, local):
    """Read only the listed files. Check all hashes before running prepare.py."""
    files = manifest(ROOT / "dependency.sha256")
    if local:
        data = {name: (local / name).read_bytes() for name in files}
    else:
        print(f"Fetching André Röhrig's source at {REV}", flush=True)
        with urllib.request.urlopen(URL, timeout=60) as response:
            archive = io.BytesIO(response.read())
        with tarfile.open(fileobj=archive, mode="r:gz") as source:
            data = {}
            for name in files:
                member = source.getmember(PREFIX + name)
                if not member.isfile():
                    raise ValueError(name)
                data[name] = source.extractfile(member).read()
    for name, raw in data.items():
        check(raw, files[name], name)
        path = folder / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)


def tables(template, dest):
    """Keep the Setup obligations and proof tactics from Röhrig's Table1."""
    header, *rows = (ROOT / "witnesses.tsv").read_text().splitlines()
    fields = header.split("\t")
    if len(rows) != 79 or len(fields) != 30:
        raise ValueError("Expected 79 rows of 30 witnesses")
    for i, row in enumerate(rows, 1):
        code = template.replace("def table1 :", f"def table{i} :")
        for field, value in zip(fields, row.split("\t"), strict=True):
            code, count = re.subn(
                rf"^  {re.escape(field)} := .+$",
                lambda _: f"  {field} := {value}",
                code,
                flags=re.M,
            )
            if count != 1:
                raise ValueError(f"Unexpected field {field} in table {i}")
        (dest / f"Table{i}.lean").write_text(code)


def build(base, inputs, project):
    for name, digest in manifest(base / "inputs.sha256").items():
        check((inputs / name).read_bytes(), digest, name)
    subprocess.run([sys.executable, "-IBS", base / "prepare.py", inputs], cwd=base, check=True)
    project.mkdir()
    new = project / "New617"
    new.mkdir()
    shutil.copytree(base / "Cutoff298", project / "Cutoff298")
    for name in ("lean-toolchain", "lake-manifest.json", "Bound.lean"):
        shutil.copyfile(base / name, project / name)
    for path in (base / "New617").glob("*.lean"):
        if path.stem != "Table1":
            shutil.copyfile(path, new / path.name)
    for name in (
        "Bound.lean",
        "Cutoff298/CaseAMass.lean",
        "New617/Config.lean",
        "New617/Rank.lean",
        "New617/Frame.lean",
    ):
        path = project / name
        text = re.sub(r"\b200000\b", "139900", path.read_text())
        text = text.replace("200,000", "139,900").replace("Balanced200", "Balanced139900")
        path.write_text(text)
    lakefile = (base / "lakefile.toml").read_text().replace("balanced200", "balanced139900")
    (project / "lakefile.toml").write_text(lakefile + '\n[[lean_lib]]\nname = "Challenge"\n')
    for name in ("Challenge.lean", "comparator.json"):
        shutil.copyfile(ROOT / name, project / name)
    for name in ("RankRestart.lean", "Selector.lean"):
        shutil.copyfile(ROOT / name, new / name)
    tables((base / "New617/Table1.lean").read_text(), new)
    expected = manifest(ROOT / "sources.sha256")
    found = {str(p.relative_to(project)) for p in project.rglob("*") if p.is_file()}
    if found != set(expected):
        raise ValueError(f"Unexpected file set: {found ^ set(expected)}")
    for name, digest in expected.items():
        check((project / name).read_bytes(), digest, name)
    print(f"Verified all {len(found)} project files against the Linux replay.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--roe", type=Path, help="Local balanced-coloring-200000 directory")
    default = ROOT / "inputs"
    if not default.exists():
        default = ROOT.parent / "cutoff-2980000/Cutoff298"
    parser.add_argument("--inputs", type=Path, default=default, help="Local Cutoff298 directory")
    args = parser.parse_args()
    target = ROOT / "lean"
    if target.exists():
        sys.exit("lean already exists. Use a fresh extraction to rebuild.")
    with tempfile.TemporaryDirectory(dir=ROOT) as tmp:
        work = Path(tmp)
        dependency(work / "roe", args.roe)
        build(work / "roe/lean", args.inputs.resolve(), work / "project")
        (work / "project").rename(target)
