"""Check the printed interpolated padding, affine loads and two-stage contraction.

Run in a package with lean/New617, cases.txt, profiles.txt. The optional R argument
pins the expected cutoff independently of the one in Config.lean.
"""
import argparse
from fractions import Fraction as F
from pathlib import Path
import re
from types import SimpleNamespace

if not __debug__:
    raise RuntimeError("Run Python without -O to enable the rational assertions.")


def rounded_up(actual, bound, label):
    """The generator promises the least multiple of 10^-12 above the bound."""
    assert actual*10**12 % 1 == 0 and 0<=actual-bound<F(1,10**12), (label, actual, bound)


def scale(raw, key, j, mult, a, m, w, V, p, drift, A, N, lam, K, paid):
    values = re.findall(rf'^  {key} := ⟨([^⟩]+)⟩$',raw,re.M)
    assert len(values)==1, key
    v,b,h,c,cap,D,Q,T,B,R = (F(w.strip()) for w in values[0].split(','))
    assert 0<=v==j*lam<V and min(h,b,c,cap)>0 and min(D,Q,T,B)>=0
    assert b*(V-v)>=1 and B<=b
    rounded_up(b,1/(V-v),'b')
    if j==0:
        pw=p-drift*(V-w)
        assert D==0 and B<=h
        assert h*w*(1-w-pw)>=(w+pw)*(1-B*w)
        assert h*V*(1-V-p)>=(V+p)*(1-B*V)
        t=min(a/m,(1-V-p)/(V+p))
        fw=(w+pw)/(1-w-pw)
        assert t>0 and t*fw<1
        rounded_up(h,max(b/(1+t), fw*(1/w-b)/(1-t*fw)), 'affine h')
        rounded_up(B,max(0,b-h*t),'affine B')
    else:
        pv=p-drift*(V-v)
        assert w<=v and v+pv<1
        assert h*(1-p-V)*(1-pv-v)>=1+drift and A*(v+pv)<=D*(1-v-pv)
        rounded_up(h,(1+drift)/((1-p-V)*(1-pv-v)),'h')
        rounded_up(B,max(0,b-h*a/m),'B')
        rounded_up(D,A*(v+pv)/(1-v-pv),'D')
    assert max(h*a+B*m,b*m)<=cap<=1/mult and c>=mult*max(h,b)
    rounded_up(cap,max(h*a+B*m,b*m),'M')
    rounded_up(c,mult*max(h,b),'c')
    assert Q>=b*(1-paid)+max(0,h-b)*A
    assert T>=max(N+j+c*(1-paid),K+j+c*(1-paid-m*(K-N)))
    assert b*m<=B*m+h*a and R>=B*(1-paid)+max(0,h-B)*A
    rounded_up(Q,b*(1-paid)+max(0,h-b)*A,'Q')
    rounded_up(T,max(N+j+c*(1-paid),K+j+c*(1-paid-m*(K-N))),'T')
    rounded_up(R,B*(1-paid)+max(0,h-B)*A,'R')
    return SimpleNamespace(Q=lambda z: Q+b*z, RQ=lambda z: R+B*z, T=lambda z: T+c*z, M=cap, D=D)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("R", type=int, nargs="?")
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    src = args.root/'lean/New617'
    config = (src/'Config.lean').read_text()
    R = int(re.search(r"^abbrev eps : ℝ := 1/(\d+)$",config,re.M)[1])
    assert R>=1000 and (args.R is None or args.R==R)
    assert f'ncap : N ≤ {R}' in config
    assert 'def Scale.RQ (s : Scale) (d : ℝ) := s.R+s.B*d' in config
    assert 'def Scale.Q (s : Scale) (d : ℝ) := s.q+s.b*d' in config
    assert 'def Scale.T (s : Scale) (d : ℝ) := s.t+s.c*d' in config
    for line in (
        'def Scale.load (s : Scale) (a m : ℝ) := max (s.h*a+s.B*m) (s.b*m)',
        'glob : s.h*a+s.B*m ≤ s.M', 'Bb : s.B ≤ s.b',
        'small : (s.v = 0 ∧ s.D=0 ∧ s.B ≤ s.h ∧',
        'structure Fits (s : Scale) (a m w V p drift A n K paid j L : ℝ)',
        'drift : ℝ', 'dp : 0 ≤ drift', 'leftPad : eps ≤ p-drift*(V-w)',
        'leftSparse : a < (2*(p-drift*(V-w))-2*eps)*(1-w-(p-drift*(V-w)))',
        '(w+(p-drift*(V-w)))*(1-s.B*w) ≤ s.h*w*(1-w-(p-drift*(V-w)))',
        '(V+p)*(1-s.B*V) ≤ s.h*V*(1-V-p)) ∨',
        '(w ≤ s.v ∧ s.v+(p-drift*(V-s.v)) < 1 ∧',
        '1+drift ≤ s.h*(1-p-V)*(1-(p-drift*(V-s.v))-s.v)',
        'A*(s.v+(p-drift*(V-s.v))) ≤ s.D*(1-s.v-(p-drift*(V-s.v))))',
        'fc : Fits coarse a m w V p drift A N K paid 0 4.53',
        'fg : Fits base a m w V p drift A N K paid 0 6.0157',
        'fs : Fits single a m w V p drift A N K paid 1 1',
        'ft : Fits two a m w V p drift A N K paid 2 1',
        'g0 : β+η^2+2*η*a+eps*K*(K+1) ≤ 2*G',
        'g1 : x ≤ 2*(1-eps*(K+1))',
        'gs1 : G+a^2*single.RQ x+eps*single.Q x ≤ W',
        'rawCost : rawU ≤ 0.033', 'rawLo : rawU ≤ (0.06-η)*(1-eps)',
        'rawHi : rawU ≤ 0.035*(1-eps)', 'reduced : 0.55*rawU ≤ U',
        'mult : (1+plus)/(1-minus)+U/(1-minus)^2 ≤ factor',
        'fee : (factor-1)*U+2*U^2/((1-minus)*(1+plus)) ≤ factor*extra',
        'bet : 2*(Ub+6.0157*extra) ≤ (6.0157-1)*β',
        'credit1 : (P-1)*A ≤ single.D', 'credit2 : (P-1)*A ≤ two.D',
    ):
        assert line in config, line
    # A profile alone cannot distinguish the version with one credit from
    # the version with two. Check the printed setup obligations too.
    for name in ('l0', 'l1'):
        obligation = re.search(rf'^  {name} : OneTest (.*)$', config, re.M)[1]
        assert '+η' in obligation.split(') (1-γ')[0], (name, 'missing light credit')
    pair = config.split('  tpos :',1)[1].split('end CaseA',1)[0]
    assert pair.count('+2*η')==3, 'expected the additional pair credit in all three positions'
    sel = (src/'Selector.lean').read_text()
    assert f'(sz : {R} ≤ P.card)' in sel
    lines = (args.root/'cases.txt').read_text().splitlines()
    assert lines[0].split()=='case N A a step'.split()
    data = lines[1:]
    lines = (args.root/'profiles.txt').read_text().splitlines()
    assert lines[0].split()=='case k_lo k_hi m w sigma V lam q x cut'.split()
    profiles=[line.split() for line in lines[1:]]
    assert re.findall(r'^public import New617.Table(\d+)$',sel,re.M)==[str(i) for i in range(1,len(data)+1)]
    e=F(1,R)
    L=F('6.0157')
    L0=F('4.53')
    spent=F("0.16")
    rank=2
    ones=[]
    pairs=[]
    errors=[]
    stats=[]
    light_needs_credit = []
    pair_needs_credit = []
    light_floor, pair_floor = F(0), F(0)
    credit_slack=[]
    drifts=[]
    sparse_slack=[]
    payments=[]
    cursor=0
    for i,row in enumerate(data,1):
        case, seed, left, threshold, op = row.split()
        first=int(seed)
        assert int(case)==i and 1<=first<=R and rank<=first and 0<F(left)==1-spent
        assert op in ('ordinary','restart2','retry2')
        name='next_rank' if op=='ordinary' else 'next_rank_credit'
        end=first+int(op!='retry2')
        spent=spent+(end-rank)*F(threshold) if op=='ordinary' else F("0.16")+(end-2)*F(threshold)
        rank=end
        step=re.search(rf'have h{i} : Spent P d (\d+) \(?([-0-9.]+)\)? := by\s+have t := {name} sz nn no table{i} h{i-1} ',sel)
        assert step and int(step[1])==rank and F(step[2])==1-spent,i
        file=(src/f'Table{i}.lean').read_text()
        body,plan=file.split(f'def table{i} : Plan where')
        plan_data={name:F(value) for name,value in re.findall(r'^  (\w+) := ([0-9.]+)$',plan,re.M)}
        assert plan_data=={'N':first,'A':F(left),'a':F(threshold)}, i
        definitions=re.split(r'^def band(\d+_\d+) : Setup where$',body,flags=re.M)
        names=definitions[1::2]
        assert names and names==re.findall(r'Bands.step band(\d+_\d+)\b',plan) and plan.count('Bands.done')==1, i
        paid=F(0)
        next_k=first
        for num,(key,raw) in enumerate(zip(names,definitions[2::2],strict=True),1):
            assert key==f'{i}_{num}'
            fields=re.findall(r'^  (\w+) := ([0-9.]+)$',raw,re.M)
            params={name:F(value) for name,value in fields}
            assert len(params)==len(fields), (i,num,'repeated field')
            N,A,a,m,w,s,V,lam,q,x,K,p,pad,P,eta,g,xi,th,gam,U,beta,hi,lo,G,W,Ub,C1,C2,cut=(
                params[k] for k in 'N A a m w σ V lam q x K p pad P η g ξ θ γ U β plus minus G W Ub C1 C2 cut'.split())
            assert [i,N,K,m,w,s,V,lam,q,x,cut]==list(map(F,profiles[cursor])),(i,num)
            cursor+=1
            assert N==next_k<=K<R and K.denominator==1 and K==params['last']
            assert A==F(left) and a==F(threshold) and params['paid']==paid and 0<=paid<1
            assert min(a,m,w,V-w,lam,q,x)>0 and 0<s<F('0.5') and x<=F('.043') and K>=N
            assert e<=pad<=p<1-V and a<min(2*(pad-e)*(1-w-pad),2*(p-e)*(1-V-p))
            unit=F(1,10**12)
            for z,y in [(w,pad),(V,p)]:
                assert y%unit==0 and 2*y<=1-z+e
                assert 2*(y-unit-e)*(1-z-y+unit)<=F("1.000024")*a<2*(y-e)*(1-z-y)
            drift=params['drift']
            assert drift>=0 and drift%unit==0
            assert drift*(V-w)<=p-pad<(drift+unit)*(V-w), (i,num,'drift')
            pw=p-drift*(V-w)
            assert e<=pw and a<2*(pw-e)*(1-w-pw)
            drifts.append(drift)
            sparse_slack.append(min(2*(pw-e)*(1-w-pw),2*(p-e)*(1-V-p))-a)
            assert P>=1 and P*(1-w-pad)>=1 and 0<eta and eta>=min((P-1)*A, (P-1)*(1-paid)/P) and a*a+e<=g<w*w
            assert q+2*e<1 and q*(lam+a-e-q/2)>a and xi>=q/2+a*(P-1)+e
            assert 0<th<=lam-xi-e and lam-xi<s and w+a*P<s<V+a*P
            assert e<2*s and gam>0 and U+eta<=(gam-e)*(2*s-e)
            rawU, factor, extra = (params[k] for k in ('rawU','factor','extra'))
            # Guards must use the original partition estimate, before contraction.
            assert 0<rawU<=F('.033') and rawU<=(F('.06')-eta)*(1-e) and rawU<=F('.035')*(1-e)
            assert 0<hi and U<=hi*(1-e) and hi+eta<=lo<1
            rounded_up(U,11*rawU/20,'U')
            rounded_up(hi,U/(1-e),'plus')
            assert lo==hi+eta
            lower,upper=1-lo,1+hi
            assert 0<lower<=upper and factor>=1
            rounded_up(factor,upper/lower+U/lower**2,'factor')
            rounded_up(extra,((factor-1)*U+2*U**2/(lower*upper))/factor,'extra')
            rounded_up(beta,2*(Ub+L*extra)/(L-1),'beta')
            stats.append((rawU,U,beta,factor,extra))
            scales=[scale(raw,k,j,mult,a,m,w,V,p,drift,A,N,lam,K,paid)
                    for j,k,mult in [(0,'base',L),(1,'single',F(1)),(2,'two',F(1)),(0,'coarse',L0)]]
            base,one,two,coarse=scales
            for u in (x,1):
                assert 2*(max(u,L*a*base.RQ(u))**2+e*(base.T(u)**2-N))<(L-2)*(2*u-u*u-e*K*(K+1))
            for t, multiplier, cap in [(base,L,Ub),(coarse,L0,rawU)]:
                required=max((eta+a*multiplier*t.RQ(0))**2+e*(t.T(0)**2-N),
                             max(x,a*multiplier*t.RQ(x))**2+e*(t.T(x)**2-N))/2
                rounded_up(cap,required,'high moment' if t is base else 'raw moment')
            assert x<=2*(1-e*(K+1))
            rounded_up(G,(beta+eta**2+2*eta*a+e*K*(K+1))/2,'G')
            rounded_up(W,G+a**2*one.RQ(x)+e*one.Q(x),'W')
            assert 0<W<=C1
            for j,(t,C) in enumerate([(one,C1),(two,C2)],1):
                assert 2*U+max(x,eta+a*(t.RQ(x)+j))**2+e*(t.T(x)**2-N)<=2*C

            credit=(P-1)*A
            assert credit<=min(one.D,two.D), (i,num,credit,one.D,two.D)
            credit_slack.append((one.D-credit,two.D-credit))
            B=1-gam
            H=1-a-xi
            switch=H-cut
            assert s<=B/2<=switch<=1+hi and w<=cut<1-a-lam and V+a*P<B
            endpoints=[
                (s,B-s,H-s,s,th), (B/2,B/2,H-B/2,B/2,th),
                (switch,switch,cut,switch,th), (1+hi,1+hi,cut,1+hi,th),
                (switch,switch,w,switch,switch),
                (s,B-s,s-a*P,B-s+eta,th), (V+a*P,B-(V+a*P),V,B-(V+a*P)+eta,th)]
            for index,(z,E,f,d,deduction) in enumerate(endpoints):
                D=d-one.D
                assert min(D,E,f)>0 and D<=E
                price=(C1-W)/E+W/min(E,f)+one.M*(z-deduction)
                ratio=price/D
                assert ratio<1, (i,index)
                if index>=5 and price>=D-eta:
                    light_needs_credit.append((i,num,index))
                    light_floor=max(light_floor,(price-D+eta)/eta)
                ones.append((ratio,i,num,index))
            E=params['E2']
            f=H-s-lam
            D=1-2*(s+gam)+2*eta-two.D
            assert D>0 and 0<E<=min(f,1-2*s-2*e)
            price=C2/E+two.M*(s-th)
            ratio=price/D+g/f**2
            assert ratio<1, i
            if price>=(D-eta)*(1-g/f**2):
                pair_needs_credit.append((i,num))
                pair_floor=max(pair_floor,(price/(1-g/f**2)-D+eta)/eta)
            pairs.append((ratio,i,num))
            errors.append(2*U)
            next_k=int(K)+1
            paid+=m*(K+1-N)
        assert paid>1,i
        payments.append(paid)
    assert cursor==len(profiles) and spent>1
    assert re.findall(r'^  have h(\d+) : Spent P d ',sel,re.M)==[str(i) for i in range(len(data)+1)]
    assert f'obtain ⟨S,_,_,h⟩ := h{len(data)}\n' in sel
    print('R',R,'tables',len(data),'bands',cursor,'matching profiles',4*cursor)
    print('coverage',spent,'excess',spent-1,'minimum terminal band charge',min(payments))
    print('min and max drift, minimum interpolated sparse slack', min(drifts),max(drifts),float(min(sparse_slack)))
    print('maximum contracted ordered partition error',max(errors))
    print('max raw U, U, beta, factor, extra',*(str(max(col)) for col in zip(*stats)))
    print('single',len(ones),'maximum ratio',float(max(ones)[0]),'case, band and endpoint',max(ones)[1:])
    print('pair',len(pairs),'maximum ratio',float(max(pairs)[0]),'case and band',max(pairs)[1:])
    print('light bands failing without the added eta',len({(i,n) for i,n,_ in light_needs_credit}),
          'first case, band and endpoint',next(iter(light_needs_credit),None))
    print('pair bands failing without the added eta',len(pair_needs_credit),
          'first case and band',next(iter(pair_needs_credit),None))
    print('minimum credit1 and credit2 margins',*(str(min(x)) for x in zip(*credit_slack)))
    print('additional credit fraction lower endpoints, light and pair',
          float(light_floor),float(pair_floor))


if __name__=='__main__':
    main()
