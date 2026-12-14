"""Rational interval replay with interpolated padding, affine loads and two contractions.

Read cases.txt and profiles.txt for the adaptive selection. The cutoff defaults to the
denominator of eps in Config.lean. No import from the generator or verifier.
"""
import argparse
from fractions import Fraction as Rat
from itertools import product
from pathlib import Path
import re


def sparse_pad(z, a, epsilon):
    scale = 10**12
    lo, hi = int(epsilon*scale), int((1-z+epsilon)*scale/2)
    while lo+1 < hi:
        mid = (lo+hi)//2
        m = Rat(mid, scale)
        if 1000000*(2*m-2*epsilon)*(1-z-m) > 1000024*a:
            hi = mid
        else:
            lo = mid
    return Rat(hi, scale)


scale = Rat(60157, 10000)
coarse = Rat(453, 100)
zero = Rat(0)
bins = {"excess": 0, "heavy": 0, "split": 0, "light": 0}


def certify(label, lo, hi, predicate, depth=0):
    if predicate(lo, hi):
        bins[label] += 1
        return
    if depth >= 40:
        raise ArithmeticError((label, lo, hi))
    mid = (lo + hi)/2
    certify(label, lo, mid, predicate, depth+1)
    certify(label, mid, hi, predicate, depth+1)


def ensure(condition, reason="A rational inequality failed"):
    if not condition:
        raise ArithmeticError(reason)


def verify_contraction():
    """Prove the two scalar ranges successively, with exact rational charges.

    At each stage mu ranges between target*rawU and prior*rawU.
    Bounding (mu-target*rawU)*(right*rawU-Z) below by zero makes the
    margin separately concave in mu and Z. Check the rectangle corners.
    """
    raw, q, C, L = map(Rat, (".033", ".94", "1.035", "1.4"))
    stages = [
        (".58", ".0303", ".1122", (
            (".72", ".1542", ".8704", ".307", ".066092", ".65709"),
            ("1.01", ".1826", ".8501", ".321", ".04611", ".56707"),
            ("1.18", ".1974", ".8399", ".362", ".011911", ".40194"),
            ("1.37", ".2127", ".8296", ".4", ".000094", ".2472"),
            ("1.8", ".2438", ".8094", ".458", "0", ".00206"),
            ("2", ".257", ".8011", ".451", "0", ".01017"),
        )),
        (".55", ".0231", ".065076", (
            (".65", ".1465", ".8761", ".293", ".085947", ".71791"),
            (".94", ".1762", ".8546", ".307", ".062952", ".62549"),
            ("1.1", ".1906", ".8445", ".352", ".018494", ".44644"),
            ("1.28", ".2056", ".8343", ".385", ".002441", ".30955"),
            ("1.58", ".2284", ".8193", ".465", "0", "0"),
        )),
    ]
    prior = Rat(1)
    bounds = []
    for target, h, E, intervals in stages:
        target, h, E = map(Rat, (target,h,E))
        ensure(0 < target < prior and h > 0 and E > 0)
        # The second E is valid only after establishing the first stage.
        ensure((2+L)*prior*raw <= E, "Insufficient bound on 3.4 mu")
        ensure((2-L)**3*2*E <= 27*L**2*h**2, "Concentration inequality")
        low = zero
        margins = []
        for j, row in enumerate(intervals):
            high, z, tau, t, kappa, ell = map(Rat, row)
            ensure(low < high and h < z and z*z >= high*raw)
            ensure(0 < tau <= 1 and C <= tau*(C+z))
            ensure(0 <= ell <= tau and t >= 0 and (coarse-1)*t >= 2*tau-ell)
            ensure(max(zero,1+tau-coarse*t)**2 <= 4*tau*kappa)
            for m,x in product((target,prior),(low,high)):
                mu, Z = m*raw, x*raw
                first = 2*z*Z
                overlap = (z+h)*Z + (L*mu)**2/(2*(z-h))
                numerator = first if j == 0 else overlap
                charge = numerator/q + t*(mu+raw-Z) + kappa*mu + 2*ell*(Z/q)**2
                loss = (mu*Z + (mu-target*raw)*(high*raw-Z))/q**2
                margins.append((mu-loss-charge)/raw)
            low = high
        ensure(low == 1+prior, "Stage does not cover all possible cross mass")
        ensure(min(margins)>0, "Contraction envelope failed")
        bounds.append(min(margins))
        prior = target
    ensure(prior == Rat(11,20))
    return bounds


def replay(parameters, left, unit, paid, a):
    n, kmax, m, w, sigma, V, lam, q, dmax, cut = parameters
    ensure(1 <= n <= kmax < 1/unit and 0<a<w and 0<m<1 and 0<sigma<Rat(1,2))
    ensure(0<=paid<1)
    slack = sparse_pad(w,a,unit)
    p = sparse_pad(V,a,unit)
    increase = (slack+w)/(1-slack-w)
    eta = min(left*increase,(1-paid)*(slack+w))
    xi = q/2 + increase*a + unit
    deduction = lam-unit-xi
    ensure(w<=cut<1-a-lam)
    ensure(0 < 2*lam < V and 0 < dmax <= Rat(43,1000))
    ensure(0 < deduction and lam-xi < sigma and w+a*(1+increase)<sigma<V+a*(1+increase))
    ensure(w*w > a*a+unit and (lam+a-unit-q/2)*q > a)
    ensure(unit <= slack <= p)
    ensure((2*slack-2*unit)*(1-w-slack)>a and (2*p-2*unit)*(1-V-p)>a)
    ensure(0 < w < V < 1-p and 0 < q < 1-2*unit)
    # The slope is rounded down. The value at w can therefore be larger
    # than slack. Keep slack in the credit and use the line in prefix costs.
    precision = 10**12
    drift = Rat((precision*(p-slack))//(V-w),precision)
    intercept = p-drift*V
    padding_w = intercept+drift*w
    ensure(0 <= drift and slack <= padding_w < slack+(V-w)/precision)
    # (2*padding(z)-2*unit)*(1-z-padding(z)) is concave with quadratic
    # coefficient -2*drift*(1+drift). Its V endpoint was checked above.
    ensure(a < 2*(padding_w-unit)*(1-w-padding_w))
    ensure(w <= lam)

    # Solve both endpoint inequalities for the slope h with B=b-t*h.
    # The coefficient t must be small enough to leave the V constraint valid.
    b0 = 1/V
    t = min(a/m, (1-V-p)/(V+p))
    denom = w*(1-w-padding_w-t*(w+padding_w))
    ensure(denom > 0)
    h0 = max(b0/(1+t), (w+padding_w)*(1-b0*w)/denom)
    B0 = max(zero,b0-h0*t)
    ensure(0 <= B0 <= min(h0,b0))
    # After substituting the interpolated padding, the quadratic term is
    # (1+drift)*(B0-h0). Concavity puts the minimum at an endpoint.
    slope1 = h0*(1-intercept)+B0*intercept-1-drift
    slope2 = (1+drift)*(B0-h0)
    ensure(slope2 <= 0 and all((slope2*z+slope1)*z >= intercept for z in (w,V)))

    def loads(j, d, multiplier=scale):
        blocked = j*lam
        if j == 0:
            ratio, slope = h0, B0
            lost = zero
            mul = multiplier
        else:
            # The reciprocal of the positive, decreasing affine denominator
            # is increasing and convex. Use its secant through blocked and V.
            remainder = 1-intercept-(1+drift)*blocked
            ensure(0 < 1-V-p < remainder < 1)
            ratio = (1/(1-V-p)-1/remainder)/(V-blocked)
            lost = left*(1/remainder-1)
            mul = 1
            slope = max(zero,1/(V-blocked)-ratio*a/m)
        b = 1/(V-blocked)
        ensure(0 <= slope <= b and b*m <= slope*m+ratio*a)
        cap = max(m*b, a*ratio+m*slope)
        ensure(cap*mul <= 1)
        peak = max(ratio, b)
        # Check every integer k covered by this band's lower and upper indices.
        count = max(K+j+mul*peak*(1+d-paid-m*(K-n)) for K in range(int(n),int(kmax)+1))
        # Compare the affine extrema as the remaining light deficit varies.
        def envelope(slope):
            return max(ratio*A+(1+d-paid-A)*slope for A in (zero, left))
        raw = envelope(b)
        weighted = envelope(slope)
        # These are separate affine bounds. When left > 1-paid+d, one
        # extrapolated endpoint need not respect ordering of realized loads.
        ensure(min(raw, weighted) >= zero)
        return count, a*(j+mul*weighted), raw, cap, lost, weighted

    def excess_ok(low, high):
        count, deficit = loads(0, high)[:2]
        required = (2*low-high**2-unit*kmax*(kmax+1))*(scale/2-1)
        return required > max(deficit,high)**2 + (count**2-n)*unit

    certify("excess", dmax, Rat(1), excess_ok)

    def error(multiplier):
        neg_count, neg_sum = loads(0, zero, multiplier)[:2]
        pos_count, pos_sum = loads(0, dmax, multiplier)[:2]
        return max((eta+neg_sum)**2+unit*(neg_count**2-n),
                   max(pos_sum,dmax)**2+unit*(pos_count**2-n))

    # Before improving the partition, the old lower and upper mass bounds
    # must already satisfy the hypotheses of the contraction certificate.
    original = error(coarse)/2
    raw_shift = original/(1-unit)
    ensure(0 < original <= Rat(".033"), "raw U guard")
    ensure(1-raw_shift-eta >= Rat(".94"), "raw lower mass guard")
    ensure(1+raw_shift <= Rat("1.035"), "raw upper mass guard")
    mu = original*Rat(11,20)
    upper = mu/(1-unit)
    lower = eta + upper
    ensure(lower<1 and 2*sigma>unit)
    gamma = (mu+eta)/(2*sigma-unit)+Rat("1.001")*unit
    ensure((gamma-unit)*(2*sigma-unit)>=mu+eta)
    # The preliminary excess test used the original denominator L−2. Only
    # now can we use the improved partition and the high-scale L−1 estimate.
    q0, C = 1-lower, 1+upper
    F = C/q0 + mu/(q0*q0)
    ensure(F >= 1)
    surcharge = mu - (mu-2*mu**2/(q0*C))/F
    beta = (error(scale) + 2*scale*surcharge)/(scale-1)
    ensure(dmax <= 2*(1-unit*(kmax+1)))
    contact = (beta+eta*(eta+2*a)+unit*kmax*(kmax+1))/2
    edge = a*a+unit

    def cost_data(j):
        k, mass, total, cap, lost, weighted = loads(j, dmax)
        cost = mu+(max(dmax,eta+mass)**2 + (k*k-n)*unit)/2
        return cost, contact+unit*total+a*a*weighted, cap, lost

    full, special, cap, discarded = cost_data(1)
    full = max(full, special)
    other = 1-gamma
    switch = 1-a-xi-cut
    ensure(sigma <= other/2 <= switch <= 1+upper)
    ensure(V+a*(1+increase) < other)
    ensure(left*increase <= discarded, "Insufficient single-point credit")
    ensure(eta<=discarded, "Light credit exceeds single loss")

    def one_point(low, high, heavy):
        if heavy:
            den = low-discarded
            partner = max(low, other-high)
            support = max(1-a-xi-high, cut)
        else:
            partner = other-high
            den = partner+eta-discarded
            support = low-a*(1+increase)
        if min(den, partner, support) <= 0:
            return False
        priced = (full-special)/partner + special/min(support,partner)
        return priced+cap*(high-deduction) < den

    def split(low, high):
        # A small support pays for its own contacts. The remaining fee starts at the switch.
        return low>discarded and (full-special)/low + special/min(w,low) + cap*(high-switch) < low-discarded

    certify("heavy", sigma, 1+upper, lambda lo, hi: one_point(lo,hi,True))
    certify("split", switch, 1+upper, split)
    certify("light", sigma, V+a*(1+increase), lambda lo, hi: one_point(lo,hi,False))

    pair, _, cap, discarded = cost_data(2)
    ensure(left*increase <= discarded, "Insufficient pair credit")
    den = 1-2*(sigma+gamma-eta)-discarded
    support = 1-a-sigma-lam-xi
    partner = min(1-2*sigma-2*unit,support)
    ensure(0<den and 0<partner<=support)
    ensure(pair*support**2 < partner *
           (den*(support**2-edge) - cap*(sigma-deduction)*support**2))
    return original, mu, beta, q0, C


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("R", type=int, nargs="?")
    parser.add_argument("--root", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    R = args.R
    project = args.root/"lean/New617"
    if R is None or (project/"Config.lean").exists():
        config = (project/"Config.lean").read_text()
        actual = int(re.search(r"^abbrev eps : ℝ := 1/(\d+)$",config,re.M)[1])
        ensure(R is None or R==actual)
        R = actual
    ensure(R>=1000)
    margin = verify_contraction()
    lines = (args.root/"cases.txt").read_text(encoding="ascii").splitlines()
    ensure(lines[0].split()=="case N A a step".split())
    raw = (args.root/"profiles.txt").read_text(encoding="ascii").splitlines()
    ensure(raw[0].split()=="case k_lo k_hi m w sigma V lam q x cut".split())
    bands = [line.split() for line in raw[1:]]
    ensure(R >= 3000)
    one_credit=Rat(".1111111111")
    pair=Rat(".16")
    ensure(one_credit < Rat(1,9) and pair == Rat(4,25) and R>=19000)
    ranks = [pair/2,pair/2]
    num = 0
    minimum = None
    statistics = []
    for i,line in enumerate(lines[1:],1):
        case, first, budget, threshold, method = line.split()
        n, left, a = int(first), Rat(budget), Rat(threshold)
        ensure(int(case)==i and len(ranks)<=n<=R and 0<left==1-sum(ranks))
        paid = Rat(0)
        expected = n
        while num<len(bands) and int(bands[num][0])==i:
            row = bands[num]
            ensure(len(row)==11)
            lo, hi = map(int,row[1:3])
            ensure(expected==lo and lo<=hi)
            params = list(map(Rat,row[1:]))
            try:
                statistics.append(replay(params,left,Rat(1,R),paid,a))
            except ArithmeticError as exc:
                raise ArithmeticError(f"Case {i}, k from {lo} to {hi}, paid {paid} failed") from exc
            paid += params[2]*(hi-lo+1)
            expected = hi+1
            num += 1
        ensure(paid>1)
        minimum = paid if minimum is None else min(minimum,paid)
        if method=='ordinary':
            ranks.extend([a]*(n+1-len(ranks)))
        else:
            ensure(method in ('restart1','retry1','restart2','retry2'))
            q=int(method[-1])
            reserve=one_credit if q==1 else pair
            ranks=[reserve/q]*q+[a]*(n+int(method.startswith('restart'))-q)
    ensure(num==len(bands))
    ensure(sum(ranks)>1, f"Incomplete rank coverage: spent {sum(ranks)} of 1")
    print("Rational interval audit passed for",len(lines)-1,"cases and",num,"bands at R =",R)
    print("Verified intervals",bins)
    print("Minimum normalized margins for 0.58, 0.55",*margin)
    original, mu, beta, q0, C = zip(*statistics)
    print("Max raw U, mu, beta", *(f"{float(max(s)):.12f}" for s in (original,mu,beta)))
    print("Min and max tightened mass bounds",float(min(q0)),float(max(C)))
    print("Minimum terminal band charge",minimum,"rank coverage",sum(ranks))


if __name__ == "__main__":
    main()
