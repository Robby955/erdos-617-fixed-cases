"""Read only the five written tables and Lean sources. No generator or verify.py."""
from fractions import Fraction as Q
from math import factorial
from pathlib import Path
import re
import sys

if not __debug__:
    raise SystemExit('Assertions must be enabled')
root = Path(sys.argv[1])
note = (root/'PROOF.md').read_text()
files = root/'Cutoff298'
cutoff = 2_980_000
rho = Q(1,cutoff)

def rows(letter):
    return [[Q(x.strip()) for x in line.strip('|').split('|')[1:]]
            for line in note.splitlines() if line.startswith(f'| {letter} |')]

def rule(s,pattern):
    m = re.search(pattern,s)
    assert m is not None, pattern
    return [Q(t) for t in m.groups()]

def check(letter):
    base, zero, first, second, costs, upper, prices = rows(letter)
    a,cap,m,k,h,w,p,V,g,delta = base
    rad,lo,B,U,plus,minus,X = costs
    G1,G2,Gh,O1,O2 = upper
    lam,xi,sigma,gamma,H,q = prices
    def read(module):
        return (files/f'Case{letter}{module}.lean').read_text()
    numeric,profiles,state = map(read,['Numeric','Profiles','State'])

    assert rule(read('Core'),r'deficit : .*? ≤ ([.0-9]+)')==[delta]
    assert rule(profiles,r'discard : ([.0-9]+)\*')==[delta]
    assert rule(profiles,r'total : .*?\+([.0-9]+)\*loss')==[delta]
    penalty,tol= (Q(11),Q('.04')) if letter<='F' else (
        (Q('11.4'),Q('.05')) if letter<='H' else (Q(12),Q('.0625')))
    assert rule(numeric,r'([.0-9]+)\*Ω-β')==[penalty]
    assert rule(read('Reinsert'),r'hd : δ ≤ ([.0-9]+)')==[tol]
    # Compare numbers to source at the point where each is used.
    assert rule(numeric,r'def E .*? := \((\d+)\+h\)\^2/(\d+)')==[k+1,cutoff]
    for name,val in [('a',a),('pad',p),('g',g),('rad',rad)]:
        assert rule(numeric,rf'def {name} : ℝ := ([.0-9]+)')==[val]
    assert rule(numeric,r'def ratio .*?2\*([.0-9]+)/(\d+)')==[zero[4],h]
    assert rule(numeric,r'(\d+)\*([.0-9]+) ≤ \(1:ℝ\)')==[k-cap,m]
    assert rule(numeric,r'Real.log \(Sharp617.odds 0 pad ([.0-9]+)/Sharp617.odds 0 pad ([.0-9]+)\) ≤ ([.0-9]+)')==[V,w,zero[-1]]
    assert rule(numeric,r'\(([.0-9]+):ℝ\)\*\d+ ≤ ([.0-9]+) ∧ \(')==[zero[5],zero[4]]
    assert rule(read('Mark'),r'card ≤ (\d+)\)\s+\(cap')==[cap]
    assert rule(read('Mark'),r'H.card ≤ (\d+) ∧')==[k]
    sel = (files/'Selector.lean').read_text()
    assert (a,cap) in [(Q(x),Q(n)) for x,n in re.findall(r'([.0-9]+) < b i\).card ≤ (\d+)',sel)]
    assert rule(state,r'cheap .*? ≤ 2\*([.0-9]+)')==[U]
    assert rule(state,r'beta : (-[.0-9]+) ≤ .*?\n  top .*? ≤ ([.0-9]+)')==[lo,B]
    assert rule(state,r'def arrive[^\n]*\n[^\n]*?=> ([.0-9]+) ≤ .*?=> ([.0-9]+) ≤ ')==[lam,H]
    assert rule(state,r'\(s.C t\) x-([.0-9]+)\).*? x-([.0-9]+)\)')==[xi,gamma]
    assert rule(numeric,r'\(([.0-9]+):ℝ\)/\(1-1/2980000\) ≤ ([.0-9]+).*?rad ≤ ([.0-9]+)')==[U,plus,minus]
    assert rule(numeric,r'\(([.0-9]+):ℝ\)-([.0-9]+)/2 ≤ ([.0-9]+)\s*∧\s*([.0-9]+)\*')==[U,B,X,q]
    assert rule(numeric,r'theorem one_point .*?lo : ([.0-9]+)')==[sigma]
    assert rule(numeric,r'\(z-[.0-9]+\)\*max z \(([.0-9]+)-z\)')==[1-minus-gamma]
    assert rule(numeric,r'/max ([.0-9]+) \(([.0-9]+)-z\)')==[w,1-a-xi]
    assert [Q(t) for t in re.findall(r'Y\) ≤ ([.0-9]+) - ',state)[:3]]==[G1,G2,Gh]
    entries = re.findall(r'refine ⟨([0-9.,]+),\?_', profiles)
    for row,O,entry in zip([first,second],[O1,O2],entries,strict=True):
        _,v,T,D,total,M,L=row
        assert list(map(Q,entry.split(',')))==[v,T,D,total,M,O,L]
    # Explicit inequalities apply at the worst rho. Use the first 20 terms
    # of exp(L) as a lower bound instead of bounding log by an atanh series.
    assert 0 < a < w and 0 < m and 1 <= cap and k == cap+1//m and k+h<=cutoff
    assert a*a+rho<=g<w*w and p>=a+rho and 1-V-p>0
    assert 2*(1-V-rho-a)>1 and w<V and delta*(w+p)<rad*(1-w-p)
    assert rad+h*a<=1 and w>0 and rad<Q('.04')
    for j, row in enumerate([zero,first,second]):
        index,v,T,D,total,M,L=row
        assert index==j and v==j*lam and 0<=v<T<=V and w<=T
        assert (j==0 and T==w and D==0) or (j>0 and D*(1-T-p)>=delta*(T+p))
        assert L>0 and sum(L**i/factorial(i) for i in range(20))*(T-v)*(1-V-p)>(V-v)*(1-T-p)
        correction=(V-v)*L/(1-v-p)+(v+p)*(V-T)/(T-v)
        assert (total*(V-v)-1)*(1-v-p)>=delta*correction
        assert (M*(V-v)-m)*(1-v-p)>=a*correction
        assert 0<h*M<=total<h
    Q0=zero[4]
    u=2*Q0/h
    def error(j):
        return (k+1+j)**2*rho
    assert penalty*u<4
    for d in [rad,Q(1)]:
        assert (1-u)*(2*d-d*d-error(0)) > u*(max(d*d,(h*a)**2)+error(h))+2*g*Q0**2
    assert lo<=-rad**2-error(0)
    def four_omega(beta):
        return u*(beta+(rad+h*a)**2+error(h))+2*g*Q0**2
    assert four_omega(B)<=B
    assert penalty*four_omega(lo)-4*lo<=8*U and 2*U<=tol
    for j,G in [(1,G1),(2,G2),(h,Gh)]:
        assert 2*G>=B+max((rad+j*a)**2+error(j),-lo)
    for row,O in [(first,O1),(second,O2)]:
        total=row[4]
        assert 2*h*O>=2*total*Gh+h*g*total**2
    assert U<=(1-rho)*plus and plus+rad<=minus<1 and X>=U-B/2>=0
    assert sigma>V+a/(1-w-p) and 0<lam-xi<sigma and lam-xi>=rho
    assert 0<q<1-2*rho and q*(lam+a-rho-q/2)>a
    assert q/2+a/(1-w-p)-a+rho/2<=xi
    assert H==sigma+gamma and 2*(gamma-plus)>rho and 2*sigma<1-rho
    assert (2*(gamma+rad)-rho)*(sigma-rho/2)>U+rad
    b,c = 1-minus-gamma,1-a-xi
    switches = [sigma,b/2,c-w,1+plus]
    _,_,_,D1,Q1,M1,_ = first
    _,_,_,D2,Q2,M2,_ = second
    assert D1<sigma<b/2<c-w<1+plus
    # For each piece the denominator D is positive. Multiply by D before
    # applying convexity to test all z, with no mesh or rounding.
    one=[]
    for z in switches:
        D,E,f=z-D1,max(z,b-z),max(w,c-z)
        assert E>=D>0 and f>0 and (h-Q1)*f<=h*E
        one.append(((X+O1)/E+(G1+Q1*g)/f+M1*z)/D)
    D,E,f=1-minus-2*H-D2,1-2*H,1-a-2*(sigma+xi)
    assert E>=D>0 and f>0 and (h-Q2)*f<=h*E
    reserve=lam-xi-Q(1,10**6)
    assert 0<reserve<sigma and reserve+rho<=lam-xi
    assert rule(read('Unary'),r'def remaining .*? - ([.0-9]+)\) 0')==[reserve]
    assert rule(read('Unary'),r'def budget .*? - ([.0-9]+)\) 0')==[reserve]
    two=((X+O2)/E+(G2+2*Q2*g)/f+2*M2*(sigma-reserve))/D + g/f**2
    unadjusted=two+2*M2*reserve/D
    assert max(one)<Q('.99600') and two<Q('.99700')<1<unadjusted
    print(letter,'one',format(float(max(one)),'.12f'),'two',format(float(two),'.12f'),'without deduction',format(float(unadjusted),'.12f'))
    return a,cap,delta

prev,area,threshold=-1,Q(0),Q(1)
for letter in 'ABCDEFGHIJKL':
    a,cap,delta=check(letter)
    assert 0<a<=threshold and 0<delta==1-area and cap>prev
    area+=(cap-prev)*a
    prev,threshold=cap,a
assert area==Q(200057,200000)>1
print('Threshold coverage',area)
print('TABLE_AUDIT_OK')
