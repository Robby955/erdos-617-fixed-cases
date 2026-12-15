"""Independent fixed-profile sensitivity to the extra charge on row deficit."""
import sys
import re
from collections import Counter
from fractions import Fraction as F
from pathlib import Path

if not __debug__:
    raise RuntimeError("Assertions must be active")

lean = Path(sys.argv[1]) / 'lean' / 'New617'
cfg = (lean/'Config.lean').read_text()
eps = F(re.search(r'abbrev eps : ℝ := (\S+)', cfg)[1])
L = F('4.53')
assert eps == F(1, 13500)
counts = Counter()
examples = []
seen = set()
for table in sorted(lean.glob('Table[0-9]*.lean')):
    for name, block in re.findall(r'def (band\d+_\d+) : Setup where\n(.*?)\n  cost := by', table.read_text(), re.S):
        assert name not in seen
        seen.add(name)
        values = dict(re.findall(r'^  (\w+) := (.+)$', block, re.M))
        A,a,m,x,d,N,H,tau,v,g,paid = [F(values[k]) for k in ('A','a','m','x','η','N','rawU','tilt','Bneg','surcharge','paid')]
        _,b,h,C,M,_,_,t,B,R = map(F, values['coarse'][1:-1].split(','))
        assert g >= 0 and tau >= 0 and L*b*m*tau <= a*(C+g)
        assert L*h*(1+tau) <= C+g and L*B*(1+tau) <= C
        assert v == 0 or (v == B and B*(1-paid)+max(0,h-B)*A <= R)
        assert C > 0 and a > 0 and m > 0 and h > 0 and b > 0 and B >= 0
        upper = min(C/(L*h)-1, a*C/(L*b*m))
        if B > 0:
            upper = min(upper, C/(L*B)-1)
        assert upper >= 0
        def tests(fee, tilt, slope):
            for z in (-d,0,x):
                Z=t+C*z+fee*A
                P=L*(R+slope*min(0,z)+B*max(0,z))
                # Nonnegativity ensures monotonicity for all smaller tilts at fee=0.
                assert P>=0 and Z-tilt*P>=0
                yield (z*z+eps*(Z*Z-N))/2
                yield ((a*P-min(0,z))**2+eps*((Z-tilt*P)**2-N))/2
        cost = max(tests(g,tau,v))
        assert 0 <= H-cost < F(1,10**12) and H <= F('.038')
        allowed_v = [F(0)]
        if B*(1-paid)+max(0,h-B)*A <= R:
            allowed_v.append(B)
        assert v in allowed_v
        no_fee = min(max(tests(0,upper,w)) for w in set(allowed_v))
        counts['bands permitting both distinct slopes'] += len(set(allowed_v))>1
        counts['bands'] += 1
        counts['positive surcharge'] += g>0
        counts['positive Bneg'] += v>0
        counts['no fee minimum exceeds chosen rawU'] += no_fee>H
        counts['no fee minimum exceeds 0.038'] += no_fee>F('.038')
        counts['surcharge strictly worse than no fee optimum by more than 1e-12'] += cost-no_fee > F(1,10**12)
        counts['surcharge zero but no fee optimum exceeds chosen rawU'] += g==0 and no_fee>H
        examples.append((no_fee-H,name,no_fee,H,g,tau,upper))
assert counts['bands']==len((lean.parent.parent/'profiles.txt').read_text().splitlines())-1
for key,count in counts.items():
    print(key, count)
print('largest improvement (gain,band,no-fee optimum,rawU,fee,tilt,best no-fee tilt)')
print(max(examples))
print([float(x) if isinstance(x,F) else x for x in max(examples)])
