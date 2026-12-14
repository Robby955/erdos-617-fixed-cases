"""Independent exact-rational check of the two scalar stages as printed by Lean."""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
from re import findall, search
import sys

if not __debug__:
    raise RuntimeError("Rational checks require assertions")


def check(path):
    text = path.read_text()
    u,q,C,L = map(F, ('.033','.94','1.035','1.4'))
    prior = F(1)
    for name, factor, expected_h, expected_E, size in (
            ('first','.58','.0303','.1122',6), ('second','.55','.0231','.065076',5)):
        stage = text.split(f'theorem overlap_shrink_{name} ',1)[1].split('\ntheorem ',1)[0]
        s = F(factor)
        assert 'U ≤ 0.033' in stage and '0.94 ≤ q' in stage and 'C ≤ 1.035' in stage
        assert f'μ ≤ 0{factor}*U := by' in stage
        assert ('(initial : μ ≤ U)' if prior==1 else '(initial : μ ≤ 0.58*U)') in stage
        h = F(search(r'have hp : \(0:ℝ\) < ([0-9.]+)',stage)[1])
        E = F(search(r'have em : 3.4\*μ ≤ ([0-9.]+)',stage)[1])
        assert h == F(expected_h) and E == F(expected_E)
        assert E>0 and (2+L)*prior*u<=E and 2*(2-L)**3*E<=27*L**2*h**2
        rights = list(map(F,findall(r'rcases le_total x ([0-9.]+) with',stage)))
        rights.append(F(search(r'have xh : x ≤ ([0-9.]+)',stage)[1]))
        assert rights[-1] == prior+1
        tolls = findall(r'have r : Toll ([0-9. ]+?) :=',stage)
        pivots = list(map(F,findall(r'have a := use r \(z:=([0-9.]+)\)',stage)))
        choices = findall(r'\(min_le_(right|left) \.\.\)',stage)
        assert len(rights)==size
        left = F(0)
        margins = []
        for b, toll, z, choice in zip(rights, tolls, pivots, choices, strict=True):
            tau,t,k,ell = map(F,toll.split())
            assert 0<=left<b and 0<h<z and u*b<=z**2
            assert 0<tau<=1 and C<=tau*(C+z)
            assert t>=0 and 0<=ell<=tau and 2*tau-ell<=F('3.53')*t
            assert k>=0 and max(0,1+tau-F('4.53')*t)**2<=4*tau*k
            # Bound the mixed term and both squares by linear functions.
            # The resulting expression is affine, so check all four corners.
            for m,x in product((s,prior),(left,b)):
                mixed = b*m+s*x-b*s
                msq = (s+prior)*m-s*prior
                xsq = (left+b)*x-left*b
                overlap = (z+h)*x+L**2*u*msq/(2*(z-h))
                row = (overlap if choice == 'right' else 2*z*x)/q
                margin = m-u*mixed/q**2-row-t*(m+1-x)-k*m-2*ell*u*xsq/q**2
                assert margin>0, (name,b,m,x)
                margins.append((margin,m,x))
            left = b
        print(name, len(rights), 'intervals, E',E,'h',h,'min margin, m and x',*min(margins))
        prior = s
    assert prior == F('.55')


if __name__ == '__main__':
    if len(sys.argv)==2:
        path=Path(sys.argv[1])
    else:
        path=Path(__file__).resolve().parent/'lean/New617/Shrink.lean'
    check(path)
