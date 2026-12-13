"""Independent certificate for the two regimes of the Davis argument.
No floats in decisions. For the three reciprocal sums use a certified
logarithm upper bound via the series for 2*atanh and its geometric tail.
"""
from fractions import Fraction as F
from dataclasses import dataclass
import sys

if not __debug__:
    sys.exit("Run with assertions enabled")


@dataclass(frozen=True)
class Inputs:
    cutoff: int
    a: F
    m: F
    pad: F
    w: F
    V: F
    k: int
    h: int
    g: F
    rad: F
    low: F
    high: F
    mu: F
    plus: F
    minus: F
    X: F
    light: F
    credit: F
    heavy: F
    charge: F
    split: F
    limit: F
    L1: F
    L2: F
    G1: F
    G2: F
    Gh: F
    O1: F
    O2: F
    rows: tuple


def row(s):
    return tuple(map(F,s.split()))


def profile(n, k, h, scalars, lists):
    return Inputs(n,*row(scalars[0]),k,h,*row(scalars[1]),*row(scalars[2]),*row(scalars[3]),
                  tuple(row(x) for x in lists))


old=profile(40000000,700,49,(
    '.0017 .009 .00171 .021 .19',
    '.00000292 .024 -.013 .014 .014 .015 .039 .021',
    '.059 .027 .27 .075 .195 .05 .086 .16',
    '.0135 .0136 .020 .0065 .011'),(
    '.021 8.1 .053 2.21','.077 15 .081 2','.136 24 .143 1.39'))

new=profile(25000000,623,59,(
    '.00185 .012 .001851 .022 .191',
    '.000003463 .02444 -.01618 .01425 .01705 .017051 .0415 .02515',
    '.059 .032 .277 .083 .194 .06 .081 .1559',
    '.01529 .01536 .02538 .007 .0111'),(
    '.022 8.006 .068 2.1613','.073 15.17 .105 2.2438','.133 23.525 .1826 1.5825'))


def ln_up(x):
    assert 1 <= x < 16
    z=(x-1)/(x+1)
    return sum(2*z**i/i for i in range(1,129,2)) + 2*z**129/(129*(1-z*z))


def check(p):
    R=p.cutoff
    print("Cutoff",R)
    rho=F(1,R)
    a, w, V, pad, g, h = p.a, p.w, p.V, p.pad, p.g, p.h
    # The simultaneous charge counts are integer floors, not the floor of a sum.
    assert max(1,1//a)+1//p.m <= p.k and R>=p.k+h and rho<=F('.001')
    assert a*a+rho<=g<w*w and 0<w<V<1-pad and a+rho<=pad
    assert 2*a*(1-V-rho/2-(2*a+rho)/2)>a
    assert 1/(1-w-pad)-1 < p.rad and V+a/(1-w-pad)<p.split
    assert p.rad+h*a<=1
    for i, (T,Q,M,log) in enumerate(p.rows):
        v=p.light*i
        assert 0<=v<T<=V and w<=T
        if i==0: assert T==w
        else: assert (T+pad)/(1-T-pad) < [0,p.L1,p.L2][i]
        assert ln_up((V-v)/(T-v)) < log
        # Retain the subtracted endpoint of the antiderivative in the new version.
        correction=(log+(v+pad)*(1/(T-v)-(1/(V-v) if p!=old else 0)))/(1-V-pad)
        assert 1/(V-v)+correction<=Q
        assert p.m/(V-v)+a*correction<=M and M*h<=Q
    (_,Q,_M,_),(_,Q1,M1,_),(_,Q2,M2,_)=p.rows
    E=lambda j: rho*(p.k+1+j)**2
    u=2*Q/h
    assert 3*u<1
    assert 1-p.rad>0
    # Concave in d on [rad,1] for both branches, including the switch.
    for d in (p.rad,F(1)):
        for z in (d*d,(h*a)**2):
            assert (1-u)*(2*d-d*d-E(0))-u*(z+E(h))-2*g*Q**2>0
    C=(p.rad+h*a)**2+E(h)
    assert -p.rad**2-E(0)>=p.low
    assert u*(p.high+C)+2*g*Q**2 <= p.high
    delta=(3*u-1)*p.low+3*u*C+6*g*Q**2
    assert delta<=2*p.mu<=F('.04')
    for j,b in [(1,p.G1),(2,p.G2),(h,p.Gh)]:
        assert p.high+(p.rad+j*a)**2+E(j)<=2*b
    assert p.Gh*Q1/h+g*Q1**2/2<=p.O1 and p.Gh*Q2/h+g*Q2**2/2<=p.O2
    assert p.mu/(1-rho)<=p.plus and p.plus+p.rad<=p.minus
    assert p.mu-p.low/2<=p.X
    # Greedy partition and re-insertion with a wider error interval.
    assert F('4.5')*F('.93')-2-rho>=F('2.18')>=2+4*p.rad+rho
    assert F('.04')<1-F('.93') and F('.8')*6>F('4.5')
    assert F('.04')/(F('4.5')*F('.8')-1)<1-F('.93')
    # Credits for bringing outside points into each kind of row.
    assert p.limit+rho<1-rho
    assert p.limit*(p.light+a-rho-p.limit/2)>a
    assert p.limit/2+a/(1-w-pad)+rho/2<=p.credit
    assert 2*(p.charge-p.plus)>rho
    assert p.heavy-p.charge==p.split and 2*p.split<1-rho
    assert p.light-p.credit>=rho and p.light-p.credit<p.split
    assert (2*(p.charge+p.rad)-rho)*(p.split-rho/2)>p.mu+p.rad
    # Multiply (13) by D1. On any interval between the two switches the
    # resulting deficit is convex, being affine plus positive reciprocals.
    b=1-p.minus-p.charge
    c=1-a-p.credit
    switches=[p.split,b/2,c-w,1+p.plus]
    assert p.L1<switches[0] and all(x<y for x,y in zip(switches,switches[1:]))
    top=F(0)
    for z in switches:
        d=z-p.L1
        e=max(z,b-z)-p.L1
        f=max(w,c-z)
        assert e>=d>0 and f>0
        top=max(top, ((p.X+p.O1)/e+(p.G1+Q1*g)/f+M1*z)/d)
    assert top<1
    d=1-p.minus-2*p.heavy-p.L2
    f=1-a-2*(p.split+p.credit)
    assert d>0 and f>0
    two=(p.X+p.O2)/(d*d)+((p.G2+2*g*Q2)/f+M2*2*p.split)/d+g/(f*f)
    assert two<1
    print("12 Omega - beta at most",float(delta))
    print("One-point upper bound", float(top),"two-point upper bound",float(two))
    print("EXACT_OK")


if __name__=='__main__':
    check(old)
    check(new)
