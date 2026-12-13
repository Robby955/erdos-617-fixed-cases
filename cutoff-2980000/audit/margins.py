"""Generate the numerical checks directly from the tables in the manuscript."""
from pathlib import Path
import sys
source=Path(sys.argv[1])
note=(source/'PROOF.md').read_text()
header="""module
public import Solution

/- Section 6. Direct tests of the four one-point endpoints and the
two-point expression before and after the deduction in each case. -/
public section
namespace Endpoints
"""
print(header)
for case in 'ABCDEFGHIJKL':
    base,_,_,_,costs,upper,prices=[
        [val.strip() for val in line.strip('|').split('|')[1:]]
        for line in note.splitlines() if line.startswith(f'| {case} |')]
    w=base[5]
    _,_,_,_,plus,minus,X=costs
    G2=upper[1]
    lam,xi,sigma,gamma,_,_=prices
    print(f"""section
open Case{case} Case{case}.Model Case{case}.Model.State

theorem case{case} :
    one {sigma} < 0.99600 ∧
    one ((1 - {minus} - {gamma})/2) < 0.99600 ∧
    one (1 - a - {xi} - {w}) < 0.99600 ∧
    one (1 + {plus}) < 0.99600 ∧
    ({X} + second.O)/(twoD * twoE) +
      (({G2} + 2*g*second.Q)/twoF + second.B*(2*({sigma}-({lam}-{xi}-0.000001))))/twoD +
      g/twoF^2 < 0.99700 ∧
    1 < ({X} + second.O)/(twoD * twoE) +
      (({G2} + 2*g*second.Q)/twoF + second.B*(2*{sigma}))/twoD +
      g/twoF^2 := by
  norm_num [one, a, g, twoD, twoE, twoF, second, max_def]

#print axioms case{case}
end
""")
print('end Endpoints')
