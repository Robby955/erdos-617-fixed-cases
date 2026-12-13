"""Exact certificate for twelve cases of the joint contact bound."""
from fractions import Fraction as F
from dataclasses import dataclass
import sys
from math import factorial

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


def ln_up(x):
    assert x>=1
    if x>2:
        return ln_up(x/2)+ln_up(F(2))
    z=(x-1)/(x+1)
    return sum(2*z**i/i for i in range(1,129,2)) + 2*z**129/(129*(1-z*z))


# Penalty on ordered pairs, vertex penalty, maximum error, discard
# threshold and minimum retained mass, respectively.
def partition(n):
    if n<=198:
        return row('5.5 4.4 .04 .95 .8')
    if n<=256:
        return row('5.7 4.4 .05 .949 .776')
    return row('6 4.5 .0625 .929 .75')


def check(p,n,A):
    Cpair,Cvert,tol,threshold,minimum=partition(n)
    assert 0<A<=1
    R=p.cutoff
    print("Cutoff",R)
    rho=F(1,R)
    a, w, V, pad, g, h = p.a, p.w, p.V, p.pad, p.g, p.h
    # The selector gives at most n initially marked rows.
    assert 0<a and p.m>0 and 0<p.h and 0<p.light and 0<p.limit
    assert max(1,n)+1//p.m == p.k and R>=p.k+h and rho<=F('.001')
    assert a*a+rho<=g<w*w and 0<w<V<1-pad and a+rho<=pad
    assert 2*a*(1-V-rho/2-(2*a+rho)/2)>a
    assert A*(1/(1-w-pad)-1) < p.rad and V+a/(1-w-pad)<p.split
    assert p.rad+h*a<=1 and p.rad<=F('.04')
    for i, (T,Q,M,log) in enumerate(p.rows):
        v=p.light*i
        assert 0<=v<T<=V and w<=T
        if i==0: assert T==w
        else: assert A*(T+pad)/(1-T-pad) < [0,p.L1,p.L2][i]
        assert ln_up((V-v)*(1-T-pad)/((T-v)*(1-V-pad))) < log
        assert sum(log**j/factorial(j) for j in range(20)) >= (V-v)*(1-T-pad)/((T-v)*(1-V-pad))
        correction=(log/(1-v-pad)+(v+pad)*(1/(T-v)-(1/(V-v))))/(1-v-pad)
        assert 1/(V-v)+A*correction<=Q
        assert p.m/(V-v)+a*correction<=M and M*h<=Q
    (_,Q,_M,_),(_,Q1,M1,_),(_,Q2,M2,_)=p.rows
    E=lambda j: rho*(p.k+1+j)**2
    u=2*Q/h
    assert (Cpair/2)*u<1
    assert 1-p.rad>0
    # Concave in d on [rad,1] for both branches, including the switch.
    for d in (p.rad,F(1)):
        for z in (d*d,(h*a)**2):
            assert (1-u)*(2*d-d*d-E(0))-u*(z+E(h))-2*g*Q**2>0
    C=(p.rad+h*a)**2+E(h)
    assert -p.rad**2-E(0)>=p.low
    assert u*(p.high+C)+2*g*Q**2 <= p.high
    delta=((Cpair/2)*u-1)*p.low+(Cpair/2)*u*C+Cpair*g*Q**2
    assert delta<=2*p.mu<=tol
    for j,b in [(1,p.G1),(2,p.G2),(h,p.Gh)]:
        assert p.high+(p.rad+j*a)**2+E(j)<=2*b
    assert p.Gh*Q1/h+g*Q1**2/2<=p.O1 and p.Gh*Q2/h+g*Q2**2/2<=p.O2
    assert p.mu/(1-rho)<=p.plus and p.plus+p.rad<=p.minus
    assert p.mu-p.high/2<=p.X and p.low<=p.high
    assert Cvert*threshold-2-F('.001')>=F('2.17')>=2+4*F('.04')+F('.001')
    assert tol<1-threshold and minimum*Cpair>=Cvert and minimum*Cvert>=2
    assert (1-minimum)**2>=tol and threshold*Cpair>=4 and Cpair/2<=Cvert<=Cpair
    # Credits for bringing outside points into each kind of row.
    assert p.limit+rho<1-rho
    assert p.limit*(p.light+a-rho-p.limit/2)>a
    assert p.limit/2+a/(1-w-pad)-a+rho/2<=p.credit
    assert 2*(p.charge-p.plus)>rho
    assert p.heavy-p.charge==p.split and 2*p.split<1-rho
    assert p.light-p.credit>=rho and p.light-p.credit<p.split
    assert (2*(p.charge+p.rad)-rho)*(p.split-rho/2)>p.mu+p.rad
    # Multiply the one-point test by D1. On any interval between the two switches the
    # resulting deficit is convex, being affine plus positive reciprocals.
    b=1-p.minus-p.charge
    c=1-a-p.credit
    switches=[p.split,b/2,c-w,1+p.plus]
    assert p.L1>0 and p.L2>0 and p.L1<switches[0] and all(x<y for x,y in zip(switches,switches[1:]))
    assert 2*p.G1 >= p.high-p.low and p.G1<=p.G2
    assert 0<Q1<h and b/2>=(1-Q1/h)*max(w,c-b/2)
    top=F(0)
    for z in switches:
        d=z-p.L1
        e=max(z,b-z)
        f=max(w,c-z)
        assert e>=d>0 and f>0
        top=max(top, ((p.X+p.O1)/e+(p.G1+Q1*g)/f+M1*z)/d)

    assert top<F('.999')
    d=1-p.minus-2*p.heavy-p.L2
    f=1-a-2*(p.split+p.credit)
    assert d>0 and f>0
    assert 0<Q2<h and 1-2*p.heavy >= (1-Q2/h)*f
    reserve=p.light-p.credit-F(1,10**6)
    assert 0<reserve<p.split and reserve+rho<=p.light-p.credit
    two=(p.X+p.O2)/(d*(1-2*p.heavy))+((p.G2+2*g*Q2)/f+M2*2*(p.split-reserve))/d+g/(f*f)

    assert two<F('.999')
    print("Pair penalty minus beta at most",float(delta))
    print("One-point upper bound", float(top),"two-point upper bound",float(two))
    print("EXACT_OK")




def verify(cases):
    prev, t, rem = -1, F(1), F(1)
    for n,p in cases:
        assert p.cutoff==2980000 and 0<p.a<=t and n>prev and n>=1
        check(p,n,rem)
        rem-=(n-prev)*p.a
        prev,t=n,p.a
    assert rem<0
    print('Required deficit if all tests fail',1-rem)
    print('SELECTOR_OK')


cases = [
    (8, profile(2980000,93,42,(
    '0.003318 0.011631 0.0033184 0.016849 0.219812',
    '0.000011345 0.020717 -0.003395 0.019892 0.017536 0.0175361 0.038254 0.00759',
    '0.078322 0.038836 0.288506 0.065044 0.223462 0.077533 0.113938 0.222988',
    '0.01175 0.011867 0.025862 0.009117 0.017053'),(
    '0.016849 7.5511 0.06288 2.800601','0.098965 13.1996 0.10255 2.069441','0.179012 22.8732 0.2075 1.089361'))),
    (27, profile(2980000,108,41,(
    '0.00331 0.01231 0.0033104 0.017628 0.220967',
    '0.000011292 0.020882 -0.004423 0.02001 0.017614 0.0176141 0.038497 0.007609',
    '0.078248 0.038711 0.289528 0.064915 0.224613 0.077278 0.110623 0.216488',
    '0.012328 0.012451 0.026041 0.009156 0.016983'),(
    '0.017628 7.3905 0.06549 2.761331','0.099046 12.9284 0.10646 2.072001','0.179129 22.3124 0.21415 1.099341'))),
    (61, profile(2980000,135,39,(
    '0.003298 0.013485 0.0032984 0.019453 0.22315',
    '0.000011213 0.021254 -0.006659 0.020352 0.017859 0.0178591 0.039114 0.007683',
    '0.078116 0.038468 0.291836 0.065048 0.226788 0.07678 0.103747 0.202964',
    '0.013627 0.01376 0.026546 0.00927 0.016943'),(
    '0.019453 7.0639 0.06982 2.673601','0.09932 12.3598 0.11285 2.071271','0.179517 21.1922 0.22423 1.110541'))),
    (107, profile(2980000,174,36,(
    '0.003298 0.014858 0.0032984 0.022897 0.227307',
    '0.000011213 0.021523 -0.010741 0.021197 0.018589 0.0185891 0.040113 0.007991',
    '0.078203 0.038233 0.296421 0.06546 0.230961 0.076286 0.092136 0.179914',
    '0.016104 0.016251 0.027904 0.009497 0.017058'),(
    '0.022897 6.5284 0.0742 2.530911','0.100545 11.3242 0.11881 2.050691','0.181223 19.3097 0.23116 1.107931'))),
    (156, profile(2980000,215,33,(
    '0.003298 0.016909 0.0032984 0.027383 0.232241',
    '0.000011213 0.020665 -0.016084 0.022209 0.01971 0.0197101 0.040376 0.008606',
    '0.078802 0.038128 0.301543 0.0653 0.236243 0.076045 0.076966 0.14926',
    '0.019293 0.01945 0.029893 0.0096 0.017261'),(
    '0.027383 5.9129 0.08105 2.375281','0.103543 9.9807 0.12796 1.980441','0.185002 17.219 0.24614 1.062131'))),
    (198, profile(2980000,242,29,(
    '0.003298 0.022423 0.0032984 0.036784 0.2408',
    '0.000011213 0.020318 -0.020228 0.022462 0.019881 0.0198811 0.0402 0.00865',
    '0.078369 0.037499 0.306615 0.061979 0.244636 0.07472 0.066492 0.113457',
    '0.0215 0.021665 0.030368 0.008586 0.016418'),(
    '0.036784 5.2168 0.10041 2.117841','0.117971 7.867 0.14976 1.561951','0.187301 14.5452 0.28488 1.080151'))),
    (230, profile(2980000,281,36,(
    '0.00327 0.019294 0.0032704 0.05883 0.235068',
    '0.000011029 0.022855 -0.027209 0.020332 0.02444 0.0244401 0.047296 0.014274',
    '0.078042 0.037245 0.315226 0.076404 0.238822 0.074055 0.037689 0.081842',
    '0.023946 0.024131 0.037014 0.009541 0.015771'),(
    '0.05883 4.8191 0.08746 1.593371','0.095655 8.8583 0.14659 2.355861','0.189238 14.2498 0.25942 0.926521'))),
    (256, profile(2980000,300,34,(
    '0.003105 0.022395 0.0031054 0.089669 0.23957',
    '0.000009977 0.024605 -0.031009 0.019951 0.024889 0.0248891 0.049495 0.014914',
    '0.076186 0.035809 0.320617 0.077224 0.243393 0.070981 0.034074 0.056954',
    '0.025663 0.025855 0.037278 0.007739 0.014427'),(
    '0.089669 4.4587 0.09719 1.163321','0.121833 6.8447 0.1465 1.419671','0.189564 12.4522 0.26964 0.916031'))),
    (277, profile(2980000,322,40,(
    '0.002865 0.022182 0.0028654 0.081987 0.234652',
    '0.000008544 0.026367 -0.035705 0.018839 0.027861 0.0278611 0.054229 0.018442',
    '0.073453 0.034053 0.325679 0.087497 0.238182 0.067573 0.014718 0.03714',
    '0.027461 0.027657 0.041465 0.008735 0.012993'),(
    '0.081987 4.4613 0.09816 1.234051','0.082387 8.1522 0.17296 3.074851','0.187535 11.9455 0.26276 0.829931'))),
    (296, profile(2980000,337,35,(
    '0.00256 0.023884 0.0025604 0.075101 0.23364',
    '0.00000689 0.029186 -0.039189 0.020857 0.02817 0.0281701 0.057357 0.017742',
    '0.069384 0.032729 0.32896 0.092144 0.236816 0.065026 0.008278 0.022691',
    '0.030215 0.030413 0.040828 0.009157 0.013018'),(
    '0.075101 4.4125 0.1057 1.323561','0.075501 7.6756 0.18699 3.478531','0.18583 10.8139 0.25891 0.761781'))),
    (312, profile(2980000,347,29,(
    '0.00208 0.028531 0.0020804 0.068669 0.232388',
    '0.000004662 0.032109 -0.04167 0.024547 0.027694 0.0276941 0.059804 0.015421',
    '0.062827 0.031586 0.330236 0.095325 0.234911 0.062854 0.003755 0.011217',
    '0.033295 0.033485 0.040393 0.009343 0.013398'),(
    '0.068669 4.3739 0.12577 1.412921','0.068929 6.6338 0.19945 3.518131','0.183831 9.4685 0.27152 0.668351'))),
    (325, profile(2980000,355,26,(
    '0.00124 0.032496 0.0012404 0.060491 0.232685',
    '0.000001874 0.034588 -0.043726 0.026723 0.02681 0.0268101 0.061399 0.013449',
    '0.054311 0.039725 0.331017 0.09676 0.234257 0.079286 0.001047 0.003749',
    '0.035388 0.035553 0.040079 0.008986 0.012514'),(
    '0.060491 4.3226 0.14161 1.549951','0.060748 5.8083 0.19801 3.524311','0.190151 8.0782 0.26332 0.473871')))]


if __name__=="__main__":
    verify(cases)
