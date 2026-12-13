"""Substitute a nearby, incorrect value in every numerical table cell in isolation."""
import contextlib
import io
from pathlib import Path
import re
import runpy
import sys
import tempfile

if not __debug__:
    raise SystemExit("Run with assertions enabled")

path = Path(__file__).resolve().with_name("tables.py")
src = Path(sys.argv[1]).resolve()
original = (src/'PROOF.md').read_text()

def run(data):
    table.write_text(data)
    with contextlib.redirect_stdout(io.StringIO()):
        runpy.run_path(str(path))

with tempfile.TemporaryDirectory() as test:
    table = Path(test)/'PROOF.md'
    (Path(test)/'Cutoff298').symlink_to(src/'Cutoff298', target_is_directory=True)
    sys.argv[1] = test
    run(original)
    tested = 0
    lines = list(re.finditer(r'^\| [A-L] \|.*$',original,re.MULTILINE))
    assert len(lines) == 84
    for line in lines:
        for value in re.finditer(r'-?\d+(?:\.\d+)?',line[0]):
            start = line.start()+value.start()
            stop = line.start()+value.end()
            # Modify the last printed digit, preserving its place value.
            digit = (int(original[stop-1])+1)%10
            altered = original[:stop-1]+str(digit)+original[stop:]
            try:
                run(altered)
            except AssertionError:
                tested += 1
            else:
                raise AssertionError(f"Uncaught change to {original[start:stop]} in {line[0]}")
    assert tested == 12*(10+3*7+7+5+6)
    run(original)
    print(f"All {tested} single-cell changes rejected. Unaltered table passed before and after.")
