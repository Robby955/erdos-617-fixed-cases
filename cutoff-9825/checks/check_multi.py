#!/usr/bin/env python3
"""Independent exact arithmetic check for the two-scale cubic endpoint witnesses."""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import re
import sys


def bernstein(values):
    """Invert the degree-four Bernstein evaluation matrix at i/4."""
    rows = [[Q(comb(4, j)*i**j*(4-i)**(4-j), 4**4) for j in range(5)] + [values[i]]
            for i in range(5)]
    for j in range(5):
        pivot = rows[j][j]
        rows[j] = [x/pivot for x in rows[j]]
        for i in range(5):
            if i != j:
                coef = rows[i][j]
                rows[i] = [x-coef*y for x, y in zip(rows[i], rows[j])]
    return [row[-1] for row in rows]


def certify(poly, low, high, depth=0):
    values = [poly((low*(4-i)+high*i)/4) for i in range(5)]
    if min(values) < 0:
        raise ValueError(f"negative slack on [{low},{high}]")
    if min(bernstein(values)) >= 0:
        return 1
    if depth >= 15:
        raise ValueError(f"could not certify [{low},{high}]")
    mid = (low+high)/2
    return certify(poly, low, mid, depth+1) + certify(poly, mid, high, depth+1)


def check_band(low, high, params, target, q0, C0):
    q, C, z, tau, c, t, t3, e, ell, a, b = params
    U = Q('.038')
    inner = 4*t+3*t3
    outer = 3*t+2*t3
    if not (q == q0 and C == C0 and t >= 0 and t3 >= 0 and 0 < z and z*z >= high*U and C <= tau*(C+z) and tau <= 1
            and 0 < c <= 1-z*z/(q*q) and 1 <= inner and t+t3 < 1 and ell >= 0 and a >= b >= 0):
        raise ValueError("inadmissible witness")
    # The two extreme products are attained at u=v and at a boundary of the unit square.
    # Evaluate symmetric sums without radicals via u^k+v^k=s(u^(k-1)+v^(k-1))-p(u^(k-2)+v^(k-2)).
    def gap(s, balanced, internal, r):
        p = s*s/4 if balanced else max(0, s-1)
        s2 = s*s-2*p
        s3 = s*s2-p*s
        A = a*s2-b*s3
        B = z*(a*s-b*s2)/q
        if internal:
            return inner*r+ell*p+(1-tau*r)*A-1
        return outer*r+e+ell*p-B-r*tau*A
    count = 0
    for x, y in [(Q(0), c), (c, Q(1)), (Q(1), Q(2))]:
        for balanced in (False, True):
            for r in (Q(0), Q(1)):
                count += certify(lambda s: gap(s, balanced, False, r), x, y)
            for lower in (True, False):
                count += certify(lambda s: gap(s, balanced, True, max(0, c-s) if lower else 1), x, y)
    # Bound x² by its secant exactly as in the Lean estimates. The remaining
    # univariate slack is affine on each side of the breakpoint target+0.84.
    def slack(x):
        m = max(target, x-Q('.84'))
        return m-t*(m+1-x)-t3*(m+Q('.84')-x)-e*x-2*ell*U*((low+high)*x-low*high)/(q*q)
    least = min(slack(x) for x in (low, high, target+Q('.84')) if low <= x <= high)
    if least <= 0:
        raise ValueError(f"final slack {least} is not positive")
    return count, least


def verify(source):
    found = re.findall(r'^lemma band([0-9]+) : Cubic ([0-9. ]+) := by$', source, re.M)
    if [int(i) for i, _ in found] != list(range(12)):
        raise ValueError("expected twelve cubic witnesses")
    first = list(map(Q, ("0", "1.548", "2.007", "2.22")))
    second = list(map(Q, ("0", ".755", ".897", ".941", ".975", "1.026", "1.108",
                          "1.223", "1.397", "1.66")))
    for rows, edges, target, q, C in [(found[:3], first, Q(".82"), Q(".915"), Q("1.053")),
                                      (found[3:], second, Q(".54"), Q(".945"), Q("1.032"))]:
        for (i, row), low, high in zip(rows, edges, edges[1:]):
            count, least = check_band(low, high, list(map(Q, row.split())), target, q, C)
            print(f"band {i} passed with {count} Bernstein intervals and slack ≥ {least}")


if __name__ == '__main__':
    if len(sys.argv) != 2:
        raise SystemExit("usage: python3 check_multi.py lean/New617/Multi.lean")
    verify(Path(sys.argv[1]).read_text())
