"""Audit the five manuscript tables independently, using rational inequalities."""
from fractions import Fraction as F
from pathlib import Path
import re
import sys
if not __debug__:
    raise SystemExit("Assertions must be enabled")

def read(note):
    rows={}
    for line in note.splitlines():
        if re.match(r"^\| [A-Z] \|",line):
            key,*values=map(str.strip,line.strip("|").split("|"))
            rows.setdefault(key,[]).append(list(map(F,values)))
    return rows

def log_ceil(x):
    # log x = m log 2 + log y, 1 <= y < 2. Integrate the series
    # for 2/(1-z^2) on [0,(y-1)/(y+1)] and bound the remainder.
    def small(y):
        z=(y-1)/(y+1)
        assert 0<=z<=F(1,3)
        return 2*sum(z**i/i for i in range(1,25,2)) + 2*z**25/(25*(1-z*z))
    m=0
    while x>=2:
        x/=2
        m+=1
    return m*small(F(2))+small(x)

def positive_cubic(fn,x,y,depth=0):
    # For a cubic on [0,1], evaluate at 0,1/3,2/3,1 and invert
    # the Bernstein evaluation matrix. Subdivide only if necessary.
    assert x<y
    a,b,c,d=[fn(x+(y-x)*i/3) for i in range(4)]
    p=27*b-8*a-d
    q=27*c-a-8*d
    B=(a,(2*p-q)/18,(2*q-p)/18,d)
    assert sum(v*w for v,w in zip(B,[1,3,3,1]))==8*fn((x+y)/2)
    if min(B)>0:
        return 1
    assert depth<12 and min(a,b,c,d)>0
    mid=(x+y)/2
    return positive_cubic(fn,x,mid,depth+1)+positive_cubic(fn,mid,y,depth+1)

def audit(source,cut):
    data=read((source/'PROOF.md').read_text())
    assert len(data)==len(re.findall('Model.get_state color', (source/'Cutoff298'/'Cutoff.lean').read_text()))
    rho=F(1,cut)
    areas=[]
    def reserved():
        # Integrate the largest forced tail count on each vertical layer.
        levels=sorted({F(0)}|{t for t,_ in areas})
        return sum((y-x)*max(n for t,n in areas if t>=y) for x,y in zip(levels,levels[1:]))
    max_two=F(0)
    total=0
    exceeded=0
    for letter,lines in data.items():
        base,zero,one,two,contact,fees,prices=lines
        alpha,tol= (F(11),F('.04')) if letter<='F' else (
            (F('11.4'),F('.05')) if letter<='H' else (F(12),F('.0625')))
        a,N,m,K,h,w,p,V,g,A=base
        eta,L,B,U,up,down,X=contact
        G1,G2,Gh,O1,O2=fees
        lam,xi,sig,gamma,H,arrival=prices
        assert A==1-reserved()>0 and (not areas or a<=areas[-1][0])
        assert N.denominator==h.denominator==K.denominator==1
        assert N>0 and K==N+1//m and K+h<=cut
        areas.append((a,N+1))
        assert 0<a<w<V and rho+a<=p and a*a+rho<=g<w*w
        assert 2*(V+a+rho)<1 and eta*(1-w-p)>A*(w+p)
        assert eta<1 and eta+h*a<=1 and G1<=G2<=Gh
        for j,(i,v,T,D,Q,M,log) in enumerate([zero,one,two]):
            assert i==j and v==j*lam and 0<=v<T<=V and T>=w
            assert 1>V+p and log_ceil((V-v)*(1-T-p)/((T-v)*(1-V-p)))<log
            J=(log/(1-v-p)+(v+p)*(V-T)/((T-v)*(V-v)))/(1-v-p)
            assert 0<M*h<=Q<h
            assert Q-1/(V-v)>=A*J and M-m/(V-v)>=a*J
            # Holding the current tables fixed, test what happens if we
            # use the constant denominator 1-V-p at every step. A partial
            # atanh series gives a strict lower bound on that estimate.
            z=(V-T)/(V+T-2*v)
            assert 0<z<1
            lower=2*sum(z**j/j for j in range(1,129,2))
            coarse=(lower+(v+p)*(1/(T-v)-1/(V-v)))/(1-V-p)
            assert 1/(V-v)+A*coarse>Q and m/(V-v)+a*coarse>M
            exceeded+=2
            assert (D==0 and T==w) if j==0 else (D*(1-T-p)>=A*(T+p))
        q=zero[4]
        u=2*q/h
        def err(j): return (K+j+1)**2*rho
        assert 0<u<1
        # d > eta would make the beta interval empty on each branch.
        for shift in (0,h*a):
            def sep(d):
                return (1-u)*(2*d-d*d-err(0))-u*((d-shift)**2+err(h))-2*g*q*q
            total+=positive_cubic(sep,eta,F(1))
        def four(beta): return u*(beta+(eta+h*a)**2+err(h))+2*g*q*q
        assert L<=-eta**2-err(0) and four(B)<=B and L<=B
        assert all(alpha*four(beta)-4*beta<=8*U for beta in [L,B])
        assert 0<2*U<=tol
        assert eta<=F(1,25) and up*(1-rho)>=U and down>=up+eta and X>=U-B/2>=0
        for j,G in [(1,G1),(2,G2),(h,Gh)]:
            assert 2*G>=B+(eta+j*a)**2+err(j)
        for row,O in [(one,O1),(two,O2)]:
            Q=row[4]
            assert O>=Gh*Q/h+Q*Q*g/2
        assert sig>V+a/(1-w-p) and 2*sig<1-rho and H==sig+gamma
        assert rho<=lam-xi<sig and 2*(gamma-up)>rho
        assert 0<arrival<1-2*rho and arrival*(lam+a-rho-arrival/2)>a
        assert xi>=arrival/2+a*(w+p)/(1-w-p)+rho/2
        assert (2*(gamma+eta)-rho)*(sig-rho/2)>U+eta
        # A direct uniform strict upper bound, stronger than endpoint checks
        # alone. Clear three positive affine denominators on each piece.
        D,Q,M=one[3:6]
        b=1-down-gamma
        c=1-a-xi
        pieces=[sig,b/2,c-w,1+up]
        assert pieces==sorted(pieces)
        for l,r in zip(pieces,pieces[1:]):
            def poly(z):
                d=z-D
                e=max(z,b-z)
                f=max(w,c-z)
                assert e>=d>0 and f>0 and (h-Q)*f<=h*e
                return (F('.996')*d-M*z)*e*f-(X+O1)*f-(G1+Q*g)*e
            total+=positive_cubic(poly,l,r)
        D,Q,M=two[3:6]
        d=1-down-2*H-D
        e=1-2*H
        f=1-a-2*(sig+xi)
        assert e>=d>0 and f>0 and (h-Q)*f<=h*e
        remainder=sig-lam+xi+F(1,1000000)
        assert 0<remainder<sig and remainder>=sig-lam+xi+rho
        cost=(X+O2)*f*f+(G2+2*g*Q+2*M*remainder*f)*e*f+g*d*e
        assert cost<F('.99700')*d*e*f*f
        assert (X+O2)*f*f+(G2+2*g*Q+2*M*sig*f)*e*f+g*d*e>d*e*f*f
        max_two=max(max_two,cost/(d*e*f*f))
        print(letter,'residual',A,'two-point',format(float(cost/(d*e*f*f)),'.12f'))
    assert reserved()>1
    print('Required deficit:',reserved(),'positive Bernstein pieces:',total)
    print('Largest two-point estimate:',max_two)
    assert exceeded==72
    print("Constant denominator misses all 72 Q and M allowances in these tables.")
    print("INDEPENDENT_ARITHMETIC_OK")
if __name__=='__main__':
    audit(Path(sys.argv[1]),int(sys.argv[2]))
