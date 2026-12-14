def sparse_pad(z, a, epsilon):
    # Rational lower-root bisection at 10^-12 resolution with 24/1000000 reserve.
    scale = 10**12
    lo, hi = int(epsilon*scale), int((1-z+epsilon)*scale/2)
    while lo+1 < hi:
        mid = (lo+hi)//2
        m = a*0 + mid
        m /= scale
        if 1000000*(2*m-2*epsilon)*(1-z-m) > 1000024*a:
            hi = mid
        else:
            lo = mid
    return (a*0+hi)/scale

"""Generate explicit rational witnesses for Lean. Lean checks every field."""
from fractions import Fraction as F
from pathlib import Path
import re

S = 10**12
e, L = F(1,26500), F("6.0157")
def up(t):
    return F(-((-t*S)//1),S)
def literal(y):
    if isinstance(y,str):
        return y
    assert (y*S).denominator == 1 and y >= 0
    n=int(y*S)
    return f"{n//S}.{n%S:012d}".rstrip("0").rstrip(".")

def row(n,K,paid,A,a,m,w,s,V,lam,q,x,cut):
    p0=sparse_pad(w,a,e)
    p=sparse_pad(V,a,e)
    drift=-up(-(p-p0)/(V-w))
    pw=p-drift*(V-w)
    P=up(1/(1-w-p0))
    eta=up(min((P-1)*A,(1-1/P)*(1-paid)))
    g=up(a*a+e)
    xi=up(q/2+a*(P-1)+e)
    theta=lam-xi-up(e)
    def prof(j, scale=L):
        v=j*lam
        b=up(1/(V-v))
        pv=p-drift*(V-v)
        if j==0:
            fw=(w+pw)/(1-w-pw)
            t=min(a/m,(1-V-p)/(V+p))
            h=up(max(b/(1+t),fw*(1/w-b)/(1-t*fw)))
            B=up(max(0,b-h*t))
            disc=0
        else:
            h=up((1+drift)/((1-p-V)*(1-v-pv)))
            B=up(max(0,b-h*a/m))
            disc=up(A*(v+pv)/(1-v-pv))
            if disc < (P-1)*A:
                raise ValueError(f"credit{j} fails at band {n}..{K}")
        c=up(max(h,b)*(1 if j else scale))
        M=up(max(a*h+B*m,m*b))
        Q=up(b*(1-paid)+max(0,h-b)*A)
        T=up(max(n+j+c*(1-paid),K+j+c*(1-paid-m*(K-n))))
        R=up(B*(1-paid)+max(0,h-B)*A)
        code='⟨'+', '.join(map(literal,[v,b,h,c,M,disc,Q,T,B,R]))+'⟩'
        return code,R+B*x,T+c*x,R,T,Q+b*x
    base,Q,T,Q0,T0,_=prof(0)
    U=up(max((eta+a*L*Q0)**2+e*(T0**2-n),
             max(x,a*L*Q)**2+e*(T**2-n))/2)
    Ub=U
    L0=F('4.53')
    coarse,qc,tc,qc0,tc0,_=prof(0,L0)
    U=up(max((eta+a*L0*qc0)**2+e*(tc0**2-n),
             max(x,a*L0*qc)**2+e*(tc**2-n))/2)
    rawU=U
    U=up(F("0.55")*rawU)
    pl=up(U/(1-e))
    mi=pl+eta
    q0,C=1-mi,1+pl
    factor=up(C/q0+U/q0**2)
    extra=up(((factor-1)*U+2*U**2/(q0*C))/factor)
    beta=up(2*(Ub+L*extra)/(L-1))
    gamma=up((U+eta)/(2*s-e)+e)
    E2=-up(-min(1-2*s-2*e,1-a-s-xi-lam))
    G=up((beta+eta*eta+2*eta*a+e*K*(K+1))/2)
    single,q1,t1,_,_,raw1=prof(1)
    two,q2,t2,_,_,_=prof(2)
    W=up(G+a*a*q1+e*raw1)
    C1=max(W,up(U+(max(x,eta+a*(q1+1))**2+e*(t1**2-n))/2))
    C2=up(U+(max(x,eta+a*(q2+2))**2+e*(t2**2-n))/2)
    return [n,A,a,m,w,s,V,lam,q,x,K,p,p0,drift,P,eta,g,xi,theta,gamma,U,beta,pl,mi,G,W,coarse,Ub,base,single,two,C1,C2,cut,paid,K,E2,rawU,factor,extra]

def witness(i,j,fields,data):
        text="""set_option maxHeartbeats 12000000 in
def band%d_%d : Setup where
"""%(i,j)
        for field,y in zip(fields,data):
            text+=f"  {field} := {literal(y)}\n"
        for field in fields[len(data):]:
            if field in ['fc','fg','fs','ft']:
                code='by\n    constructor <;> norm_num [eps]'
            elif field in ['cneg','cpos',"cpos'",'bx',"bx'",'b1',"b1'",'uneg','upos',"upos'",'gs1','s0','s1','t0','t1']:
                code='by norm_num [eps,Scale.Q,Scale.RQ,Scale.T]'
            elif field in ['h0','h1','h2','h3','h4','l0','l1']:
                code='by norm_num [OneTest]'
            else:
                code='by norm_num [eps]'
            text+=f"  {field} := {code}\n"
        return text

def make():
    dst=Path("New617")
    fields=re.findall(r"^  (\w+'*) :", (dst/'Config.lean').read_text().split('structure Setup where')[1],re.M)
    cases=[r.split() for r in Path("../cases.txt").read_text().splitlines()[1:]]
    pieces=[r.split() for r in Path("../profiles.txt").read_text().splitlines()[1:]]
    assert set(int(x[0]) for x in pieces)==set(range(1,len(cases)+1))
    for i,(idx,n,A,a,_) in enumerate(cases,1):
        n,A,a=int(n),F(A),F(a)
        assert int(idx)==i
        text="""module
public import New617.Rank
@[expose] public section
noncomputable section
namespace CaseA
"""
        plan=f"""set_option maxHeartbeats 24000000 in
def table{i} : Plan where
  N := {n}
  a := {literal(a)}
  A := {literal(A)}
  ncap := by decide
  cover := by
"""
        paid=F(0)
        k=n
        payment='0'
        for j,(_,lo,hi,*rest) in enumerate((p for p in pieces if int(p[0])==i),1):
            lo,hi=int(lo),int(hi)
            assert lo==k and lo<=hi and 0<=paid<=1
            args=list(map(F,rest))
            data=row(lo,hi,paid,A,a,*args)
            text+=witness(i,j,fields,data)
            plan+=f"""    refine Bands.step band{i}_{j} rfl ?_ rfl rfl ?_
    · change ({literal(paid)}:ℝ) ≤ {payment}
      norm_num
"""
            m=args[0]
            payment=f'{literal(paid)}+{literal(m)}*((({hi}:ℕ):ℝ)+1-({lo}:ℕ))'
            k=hi+1
            paid+=m*(hi+1-lo)
        assert paid>1, (i,paid)
        plan+=f"""    apply Bands.done
    change (1:ℝ) < {payment}
    norm_num
end CaseA
"""
        f=dst/f'Table{i}.lean'
        if not f.exists() or f.read_text()!=text+plan:
            f.write_text(text+plan)

def selector():
    cases=[r.split() for r in Path('../cases.txt').read_text().splitlines()[1:]]
    steps=[r[-1] for r in cases]
    imports=''.join(f'public import New617.Table{n}\n' for n in range(1,len(steps)+1))
    code='module\npublic import New617.RankRestart\n'+imports+"""
@[expose] public section
open Finset
open scoped Classical
noncomputable section
namespace CaseA
set_option maxHeartbeats 12000000 in
theorem seed_exists {V : Type*} (P : Finset V) (d : V → ℝ)
    (sz : 26500 ≤ P.card) (nn : ∀ i ∈ P, 0 ≤ d i) (low : ∑ i ∈ P, d i < 1) :
    ∃ c T, Seed c P T d := by
  by_contra! no
  have h0 : Spent P d 0 1 := ⟨∅,empty_subset _,rfl,by simpa using low⟩
"""
    A=F(1)
    rank=0
    for i,(_,n,amount,a,op) in enumerate(cases,1):
        assert A==F(amount)
        a=F(a)
        n=int(n)
        assert 0<A and rank<=n
        new_rank=n if op=='retry' else n+1
        if op=='ordinary':
            name='next_rank'
            low=''
            literal_term=f'{literal(A)} - ((({n}:ℕ):ℝ)+1-({rank}:ℕ))*{literal(a)}'
            B=A-(n+1-rank)*a
        else:
            assert op in ['restart','retry']
            name='next_rank_'+op
            low=' low'
            point=f'(({n}:ℕ):ℝ)' if op=='retry' else f'((({n}:ℕ):ℝ)+1)'
            literal_term=f'1-{point}*{literal(a)}'
            B=1-new_rank*a
        bound=literal(B) if B>=0 else '(-'+literal(-B)+')'
        code+=f"""  have h{i} : Spent P d {new_rank} {bound} := by
    have t := {name} sz nn no table{i} h{i-1} (by decide) (by change {literal(A)} ≤ ({literal(A)} : ℝ); exact le_rfl){low}
    change Spent P d {new_rank} ({literal_term}) at t
    norm_num at t ⊢
    exact t
"""
        A=B
        rank=new_rank
    assert A<0
    code+=f'  obtain ⟨S,_,_,h⟩ := h{len(steps)}\n'
    code+='  have q : 0 ≤ ∑ i ∈ P \\ S, d i := sum_nonneg fun _ h => nn _ (mem_sdiff.mp h).1\n'
    code+='  linarith only [h,q]\nend CaseA\n'
    Path('New617/Selector.lean').write_text(code)
if __name__=='__main__':
    make()
    selector()
