"""Read Shrink.lean as data. Verify the normalized scalar exclusion at all corners.

For one fixed branch of the min, left side minus right side is separately
concave in m and x. Fix x and interpolate in m, then fix the endpoint m and
interpolate in x. This avoids relying on the mixed-term relaxation in Lean.
All decisions use rational arithmetic.
"""
from fractions import Fraction as F
from itertools import product
from pathlib import Path
import re
import sys

if not __debug__:
    raise ValueError("Assertions must be enabled")

def check(file):
    source=Path(file).read_text()
    sections=re.findall(r'^theorem overlap_shrink_(\w+) (.*?)(?=^theorem )',source,re.M|re.S)
    assert sections
    previous=F(1)
    for name, section in sections:
        def val(pattern):
            matches=re.findall(pattern,section)
            assert len(matches)==1,(name,pattern)
            return F(matches[0])
        u=val(r'Umax : U ≤ ([\d.]+)')
        q=val(r'qmin : ([\d.]+) ≤ q')
        C=val(r'Cmax : C ≤ ([\d.]+)')
        lo=val(r'μ ≤ ([\d.]+)\*U := by')
        hi=val(r'have mh : m ≤ ([\d.]+)')
        initial=re.search(r'initial : μ ≤ (?:([\d.]+)\*)?U\)',section)
        assert F(initial[1] or 1)==hi==previous and 0<lo<hi
        assert val(r'have ml : ([\d.]+) ≤ m')==lo
        h=val(r'have hp : \(0:ℝ\) < ([\d.]+)')
        E=val(r'have em : 3.4\*μ ≤ ([\d.]+)')
        L=F('1.4')
        assert min(u,q,C,h)>0 and E>=(2+L)*hi*u and (E<=156*h*h if '156*' in section else 2*(2-L)**3*E<=27*(L*h)**2)
        rights=list(map(F,re.findall(r'rcases le_total x ([\d.]+) with',section)))
        rights.append(val(r'have xh : x ≤ ([\d.]+)'))
        assert rights[-1]==hi+1
        tolls=re.findall(r'have r : Toll ([\d. ]+) :=',section)
        zs=map(F,re.findall(r'have a := use r \(z:=([\d.]+)\)',section))
        branches=re.findall(r'\(min_le_(right|left) \.\.\)',section)
        results=[]
        left=F(0)
        for right,toll,z,branch in zip(rights,tolls,zs,branches,strict=True):
            τ,t,κ,l=map(F,toll.split())
            assert z>h and z*z>=u*right and left<right
            assert 0<τ<=1 and C<=τ*(C+z)
            assert 0<=l<=τ and t>=0 and F('3.53')*t>=2*τ-l
            assert κ>=0 and max(0,1+τ-F('4.53')*t)**2<=4*τ*κ
            for m,x in product((lo,hi),(left,right)):
                y=2*z*x if branch=='left' else (z+h)*x+(L*m)**2*u/(2*(z-h))
                margin=(1-x*u/q**2)*m-y/q-t*(m+1-x)-κ*m-2*l*x**2*u/q**2
                assert margin>0,(name,x,m,margin)
                results.append(margin)
            left=right
        previous=lo
        print(name,'shrink',hi,'to',lo,'intervals',len(rights),'exact minimum gap',min(results))
    print('Final factor',previous)

if __name__=='__main__':
    if len(sys.argv)<2:
        sys.exit("Specify one or more Shrink.lean paths")
    for file in sys.argv[1:]:
        check(file)
