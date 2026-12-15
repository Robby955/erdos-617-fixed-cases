"""Exact cross-check of generated numerical declarations, separate from both generators.

Pass one or more project paths with lean/, profiles.txt and cases.txt.
Read Setup, Fits and tables as a small arithmetic language. No supplied Python,
Lean or tactical code is executed. Kernel replay is a separate check.
"""
from fractions import Fraction as F
from pathlib import Path
from collections import Counter
from functools import lru_cache
from operator import add, sub, mul, truediv, lt, le, eq, and_, or_
import re
import sys

if not __debug__:
    raise ValueError("Assertions must be enabled")

PRIORITY = {"∨":1, "∧":2, "<":3, "≤":3, "=":3, "+":4, "-":4, "*":5, "/":5, "^":6}
OPS = {"∨":or_, "∧":and_, "<":lt, "≤":le, "=":eq, "+":add, "-":sub, "*":mul, "/":truediv,
       "^":lambda x,y: x**int(y) if y==2 else None}

@lru_cache(None)
def tokenize(expr):
    s=expr.replace('(last:ℝ)','last')
    tokens=re.findall(r'\w+(?:\.\w+)?|[()+*/^<≤=∧∨-]',s)
    assert ''.join(tokens)==''.join(s.split()),expr
    return [F(t) if t[0].isdigit() else t for t in tokens]+[None]

def parse(expr, env, *, argc=1):
    tok=tokenize(expr)
    i=0
    def term():
        nonlocal i
        t=tok[i]
        i+=1
        if t=='-':
            return -term()
        if t in ('min','max'):
            return (min if t=='min' else max)(term(),term())
        if t=='(':
            v=expression(1)
            assert tok[i]==')',expr
            i+=1
            return v
        if isinstance(t,F):
            return t
        if '.' in t:
            name,field=t.split('.')
            scale=env[name]
            if field in ('Q','T','RQ'):
                const,coeff={'Q':('q','b'),'T':('t','c'),'RQ':('R','B')}[field]
                return scale[const]+scale[coeff]*term()
            if field=='debit':
                A,paid,x=term(),term(),term()
                D=scale['D']
                return min(D,D*(1-paid+x)/(D+A))
            if field=='high':
                A,P,m,z=term(),term(),term(),term()
                step=z-scale['v']
                slack=1-z-env['eps']-m/2
                return step*(scale['h']*slack+scale['B'])+max(F(0),scale['D']/A-(P-1))*slack
            return scale[field]
        return env[t]
    def expression(minimum):
        nonlocal i
        ret=term()
        while PRIORITY.get(tok[i],0)>=minimum:
            op=tok[i]
            i+=1
            ret=OPS[op](ret,expression(PRIORITY[op]+1))
            assert ret is not None
        return ret
    result=expression(1) if argc==1 else tuple(term() for _ in range(argc))
    assert i==len(tok)-1,expr
    return result

def fields(text):
    lines=re.findall(r"^  (\w+'*) : (.*(?:\n    .*)*)$",text,re.M)
    assert len(lines)==len(dict(lines)) and len(lines)>12
    assert len(lines)==sum(line.startswith('  ') and not line.startswith('   ') for line in text.splitlines())
    return dict(lines)

def single(expr,v):
    C,W,M,θ,D,E,f,z=parse(expr.removeprefix("OneTest "),v,argc=8)
    # Include each positivity conjunct from OneTest. A failed old-rule comparison
    # is diagnostic. Every current Setup field must still satisfy this predicate.
    return min(D,E,f)>0 and max(C/E,(C-W)/E+W/f)+M*(z-θ)<D

def values(block):
    raw=re.findall(r'^  (\w+) := (.+)$',re.split(r'^  \w+ := by ',block,maxsplit=1,flags=re.M)[0],re.M)
    scales='v b h c M D q t B R rise'.split()
    return {k:(dict(zip(scales,map(F,t[1:-1].split(',')),strict=True)) if t.startswith('⟨') else F(t))
            for k,t in raw}

def bands(lean,R,initial):
    text=(lean/'StrongPair.lean').read_text()
    s=re.search(r'private def Tests .*?\n  l ≤ (\d+) .*?\n  u\*\(\d+-l\)\+(\d+)',text)
    P,slack=map(int,s.groups())
    grid=int(re.search(r'(\d+)\*\(2\*p\+A\) ≤ f\*r',text)[1])
    assert 0 < grid <= R and P>=initial*grid and R*slack>grid**2
    assert f'{grid-1}*r ≤ {grid}*(r-1)' in text and f'{grid}*{grid} < {slack}*r' in text
    claimed,den=map(int,re.search(r'\((\d+):ℝ\)/(\d+) <',text).groups())
    assert F(claimed,den)==initial
    assert f'test : f*s < 2*{grid-1}*t' in text
    pair_floor=int(re.search(r'private lemma parameters .*?[(]hr : (\d+) ≤ r',text)[1])
    assert grid<=pair_floor<=R and slack*pair_floor>grid*grid
    assert f'u*({P}-l)+{slack} ≤ w*w' in text
    right=list(map(int,re.findall(rf'by_cases h : {grid}\*m ≤ (\d+)\*r',text)))+[P]
    rows=[dict((k,int(v)) for k,v in re.findall(r'\((\w) := (\d+)\)',line))
          for line in text.splitlines() if 'exact band (' in line]
    pos=grid//9
    for row,u in zip(rows,right,strict=True):
        l,w,a,k=[row[key] for key in 'lwak']
        assert pos==l<u<=P and row.get('u',u)==u
        assert a>=u and u+w+2<=grid and w*w>=u*(P-l)+slack
        assert (2*w+2+a)*(a+1)<2*(grid-1)*(a-u)
        assert (grid+w+k)*(u+k+1)<2*(grid-1)*k
        assert 3*w+3*a+k+4<=grid
        pos=u
    assert pos==P
    print('Pair reserve',F(P,grid),'>=',initial,'using',len(rows),'closed intervals. Slack',slack)

def check(base):
    lean=base/'lean/New617'
    config=(lean/'Config.lean').read_text()
    flat=''.join(config.split())
    for formula in ['s.q+s.b*d', 's.t+s.c*d', 's.R+s.B*d',
                    '0<D∧0<E∧0<f∧C/E+M*(z-θ)<D∧(C-W)/E+W/f+M*(z-θ)<D']:
        assert formula in flat,formula
    assert 'mins.D((1-paid+x)*s.D/(s.D+A))' in flat
    if 's.high' in config:
        assert '(s.h*(z-s.v)+max0(s.D/A-P+1))*(1-m/2-eps-z)+s.B*(z-s.v)' in flat
    R=int(re.search(r'abbrev eps : ℝ := 1/(\d+)',config)[1])
    fits=fields(config.split('structure Fits ')[1].split('/--')[0])
    setup=fields(config.split('structure Setup where')[1].split('end CaseA')[0])
    selector=(lean/'Selector.lean').read_text()
    certs=[l.split() for l in (base/'cases.txt').read_text().splitlines()[1:]]
    header,*data=(base/'profiles.txt').read_text().splitlines()
    labels='m w σ V lam q x cut'.split()
    if 'ell' in setup:
        labels.append('ell')
    assert header.split()[:3]==['case','k_lo','k_hi']
    names={'sigma':'σ','L':'ell'}
    assert [names.get(col,col) for col in header.split()[3:]]==labels,header
    profiles=iter([l.split() for l in data])
    residual=F(certs[0][2])
    initial=1-residual
    rank=2
    assert f'(sz : {R} ≤ P.card)' in selector
    states=[(int(n), F(val)) for n,val in re.findall(r'have h\d+ : Spent P d (\d+) \(?([-0-9.]+)',selector)]
    assert len(states)==len(certs)+1 and states[0]==(rank,residual)
    assert set(lean.glob('Table[0-9]*.lean'))=={lean/f'Table{i}.lean' for i in range(1,len(certs)+1)}
    assert re.findall(r'have h(\d+) : Spent P d',selector)==[str(i) for i in range(len(states))]
    print('R',R)
    bands(lean,R,initial)
    records=[]
    violations=Counter()
    guard=[]
    payments=[]
    count=0
    for no,(row,n,A,a,op) in enumerate(certs,1):
        n,A,a=int(n),F(A),F(a)
        assert int(row)==no and rank<=n<=R and residual==A and A>0
        assert op in ('retry2','ordinary','restart2','down2')
        new=n+int(op not in ('retry2','down2'))-int(op=='down2')
        assert 2<=new<=n+1
        residual=A-a*(new-rank) if op=='ordinary' else 1-initial-a*(new-2)
        rank=new
        assert states[no]==(rank,residual)
        table=(lean/f'Table{no}.lean').read_text()
        body,tail=table.split(f'def table{no} : Plan where')
        assert dict((k,F(t)) for k,t in re.findall(r'^  ([NaA]) := ([0-9.]+)$',tail,re.M))==dict(N=n,a=a,A=A)
        intervals=list(re.finditer(r'^def (band\d+_\d+) : Setup where$',body,re.M))
        assert [m[1] for m in intervals]==re.findall(r'Bands.step (band\d+_\d+) ',tail)
        lo=n
        saved=F(0)
        for m in intervals:
            key=m[1]
            v=values(body[m.end():])
            assert v.keys()=={k for k,t in setup.items() if t in ('ℕ','ℝ','Scale')},key
            v['eps']=F(1,R)
            num,i,j,*args=next(profiles)
            assert int(num)==no and int(i)==lo==v['N'] and int(j)==v['last']
            assert tuple(map(F,args))==tuple(v[k] for k in labels),key
            assert v['a']==a and v['A']==A and saved>=v['paid']
            lo=int(j)+1
            saved=v['paid']+v['m']*(lo-int(i))
            failures=set()
            for k,t in setup.items():
                if t in ('ℕ','ℝ','Scale'): continue
                if t.startswith('Fits '):
                    params=parse(t[5:],v,argc=14)
                    env=dict(zip('s a m w V p drift A n K paid P j L'.split(),params,strict=True))
                    env['eps']=v['eps']
                    for name,f in fits.items():
                        assert parse(f,env) is True,(key,k,name)
                        count+=1
                    s=env['s']
                    if max(s['B']*(1-v['paid']),s['B']*(1-v['paid'])+(s['h']-s['B'])*A)>s['R']:
                        failures.add('load')
                elif t.startswith('OneTest '):
                    assert single(t,v),(key,k)
                else:
                    assert parse(t,v) is True,(key,k,t)
                count+=1
            if not parse('q/2+a*(P-1)+eps ≤ ξ',v): failures.add('arrival')
            if not parse('β+η^2+2*η*a+eps*K*(K+1) ≤ 2*G',v): failures.add('G')
            if not single('OneTest C1 W single.M θ (1-γ-(V+a*P)+η-single.D) (1-γ-(V+a*P)) V (V+a*P)',v):
                failures.add('light')
            if not parse('C2/E2+two.M*(σ-θ) + (1-2*(σ+γ)+2*η-two.D)*g/(1-a-σ-ξ-lam)^2 < 1-2*(σ+γ)+2*η-two.D',v):
                failures.add('pair')
            violations.update(failures)
            if failures: violations['any']+=1
            records.append(key)
            guard.append([parse(expr,v) for expr in (
                '1-a-V-lam+(q-2*a)/2-(lam+a-eps-q/2)', 'q-2*a*P','2-P','1-2*(lam+a)',
                'q/2+a*(P-1)+eps-ξ', 'q/2-a+a*P/2+eps-ξ')])
        assert saved>1
        payments.append(saved)
    assert next(profiles,None) is None and residual<0
    print(len(certs),'plans,',len(records),'intervals,',count,'arithmetic fields checked.')
    print('First rank',certs[0][1],'terminal rank',rank,'residual',residual,'minimum final payment',min(payments))
    print('Intervals failing selected 20000 rules at fixed witnesses',sorted(violations.items()))
    labels=['dense','room','small','half','20000 required ξ - ξ','19300 required ξ - ξ']
    for name,c in zip(labels,zip(*guard),strict=True):
        print(name,'min',min(c),'max',max(c),'negative',sum(t<0 for t in c),'positive',sum(t>0 for t in c))

if __name__=='__main__':
    if len(sys.argv)<2:
        sys.exit("Specify one or more package directories")
    for path in sys.argv[1:]:
        check(Path(path))
