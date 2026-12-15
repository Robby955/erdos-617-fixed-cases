"""Change individual input values in memory. The source directories remain untouched."""
from pathlib import Path
import contextlib
import io
import re
import runpy
import sys
from unittest.mock import patch

check=runpy.run_path(str(Path(__file__).with_name('independent.py')))['check']
original=Path.read_text

def controls(project):
    def reject(name,pattern,replacement):
        changed=[]
        def read(path,*args,**kwargs):
            raw=original(path,*args,**kwargs)
            if path.name!=name:
                return raw
            new,n=re.subn(pattern,replacement,raw,count=1,flags=re.M)
            if n!=1 or new==raw:
                raise ValueError(pattern)
            changed.append(name)
            return new
        with patch.object(Path,'read_text',read), contextlib.redirect_stdout(io.StringIO()):
            try:
                check(project)
            except AssertionError:
                if changed==[name]:
                    return
                raise
        raise ValueError('Corruption passed',pattern)
    with contextlib.redirect_stdout(io.StringIO()):
        check(project)
    reject('StrongPair.lean',r'\(w := \d+\)','(w := 0)')
    reject('StrongPair.lean',r'\(l := \d+\)','(l := 0)')
    reject('Selector.lean',r'have h1 : Spent P d \d+','have h1 : Spent P d 1')
    reject('Table1.lean',r'^  ξ := [\d.]+','  ξ := 0')
    reject('Table1.lean',r'^  G := [\d.]+','  G := 0')
    reject('Table1.lean',r'^  E2 := [\d.]+','  E2 := 0')
    reject('Table1.lean',r'^  paid := 0','  paid := 1')
    reject('Table1.lean',r'^  single := ⟨[^,]+,','  single := ⟨0,')
    reject('profiles.txt',r'^1 (\d+) (\d+) [0-9.]+',r'1 \1 \2 0')
    reject('cases.txt',r'^1 (\d+) ([0-9.]+) [0-9.]+',r'1 \1 \2 0')
    reject('Table1.lean',r'^  tilt := [0-9.]+','  tilt := 2')
    reject('Table1.lean',r'^  Bneg := [0-9.]+','  Bneg := 999')
    reject('Table1.lean',r'^  ell := [0-9.]+','  ell := 2')
    reject('Table1.lean',r'^  rawU := [0-9.]+','  rawU := 0.04')
    reject('Table1.lean',r'^(  single := ⟨[^⟩]+, )[\d.]+⟩',r'\g<1>2⟩')
    reject('Config.lean',r'min s.D \(\(1-paid\+x\)','min s.D ((1+paid+x)')
    number=16
    if 's.high' in (project/'lean/New617/Config.lean').read_text():
        reject('Config.lean',r'1-m/2-eps-z','1-m/2+eps-z')
        number+=1
    print('Rejected',number,'independent input changes for',project.name)
if __name__=='__main__':
    if len(sys.argv)<2:
        sys.exit("Specify one or more package directories")
    for arg in sys.argv[1:]:
        controls(Path(arg))
