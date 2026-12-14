"""Recheck all printed rational witnesses and reconstruct the rank proof independently."""

import collections
import os
import re
from fractions import Fraction as F
from pathlib import Path
from types import SimpleNamespace

if not __debug__:
    raise SystemExit("Run this check without -O")
os.chdir(Path(__file__).resolve().parent)
src = Path("lean/New617")
sel = (src / "Selector.lean").read_text()
data = Path("cases.txt").read_text().splitlines()
assert data.pop(0).split() == ["N", "a", "m", "w", "sigma", "V", "lambda", "q", "x"]
cfg = (src / "Config.lean").read_text()
R = int(re.search(r"abbrev eps : ℝ := 1/(\d+)", cfg)[1])
assert R == 139900
assert len(data) == 79 == len(list(src.glob("Table*.lean")))
assert set(re.findall(r"^public import New617.Table(\d+)$", sel, re.M)) == set(
    str(i) for i in range(1, len(data) + 1)
)
assert "Spent P d 0 1" in sel and f"⟨S,_,_,h⟩ := h{len(data)}" in sel
moves = Path("steps.txt").read_text().splitlines()
print("Step counts", dict(collections.Counter(moves)))
assert len(moves) == len(data) and set(moves) <= {"ordinary", "restart", "retry"}
ranks = set()
e = F(1, R)
L = F("6.1")
spent = F(0)
rank = 0
profiles = 0
ones = []
pairs = []
for i, row in enumerate(data, 1):
    raw = (src / f"Table{i}.lean").read_text()
    assert f"def table{i} : Setup where" in raw
    params = {name: F(value) for name, value in re.findall(r"^  (\w+) := ([0-9.]+)$", raw, re.M)}
    (
        N,
        A,
        a,
        m,
        w,
        s,
        V,
        lam,
        q,
        x,
        K,
        p,
        pad,
        P,
        eta,
        g,
        xi,
        th,
        gam,
        U,
        beta,
        hi,
        lo,
        G,
        W,
        C1,
        C2,
    ) = (
        params[k]
        for k in "N A a m w σ V lam q x K p pad P η g ξ θ γ U β plus minus G W C1 C2".split()
    )
    assert [N, a, m, w, s, V, lam, q, x] == list(map(F, row.split()))
    assert N.denominator == 1 and 1 <= N <= R and N >= rank and 0 < A == 1 - spent
    # A retry keeps N elements. A restart and an ordinary step keep N + 1.
    prev_rank = rank
    rank = int(N) + int(moves[i - 1] != "retry")
    method = moves[i - 1]
    seed = f"next_rank{'_' + method if method != 'ordinary' else ''} sz nn no table{i} h{i - 1} "
    assert seed in sel, seed
    spent = (spent + a * (rank - prev_rank)) if method == "ordinary" else a * rank
    step = re.search(rf"have h{i} : Spent P d (\d+) \(?([-0-9.]+)\)? := by", sel)
    assert step and int(step[1]) == rank and F(step[2]) == 1 - spent and spent > 1 - A
    ranks.add(int(N))
    assert (
        min(a, m, w, V - w, lam, q, x) > 0
        and 0 < s < F("0.5")
        and x <= F(".043")
        and K >= N + 1 / m
    )
    # These are the two sparse-set inequalities used by the proof.
    assert e <= pad <= p < 1 - V and a < min(
        2 * (pad - e) * (1 - w - pad), 2 * (p - e) * (1 - V - p)
    )
    assert (
        P >= 1
        and P * (1 - w - pad) >= 1
        and 0 < eta
        and eta >= (P - 1) * A
        and a * a + e <= g < w * w
    )
    assert q + 2 * e < 1 and q * (lam + a - e - q / 2) > a and xi >= q / 2 + a * (P - 1) + e
    assert 0 < th <= lam - xi - e and lam - xi < s and w + a * P < s < V + a * P
    assert gam > hi + e / 2 and U + eta < (2 * (gam + eta) - e) * (s - e / 2)
    assert (
        0 < 2 * U <= F(".068")
        and beta * (L - 2) >= 4 * U
        and 0 < hi
        and U <= hi * (1 - e)
        and hi + eta <= lo < 1
    )
    # Three load estimates for zero, one or two prescribed vertices.
    scales = []
    for j, k in enumerate(["base", "single", "two"]):
        vs = re.search(rf"  {k} := ⟨([^⟩]+)⟩", raw)[1]
        v, b, h, c, cap, D, Q, T = [F(w.strip()) for w in vs.split(",")]
        mult = L if j == 0 else F(1)
        assert 0 <= v == j * lam < V and min(h, b, c, cap) > 0 and min(D, Q, T) >= 0
        assert b * (V - v) >= 1
        if j == 0:
            assert D == 0 and all(h * z * (1 - z - p) >= z + p for z in [w, V])
        else:
            assert (
                v + p < 1 and h * (1 - p - V) * (1 - p - v) >= 1 and A * (v + p) <= D * (1 - v - p)
            )
        assert max(h * a, b * m) <= cap <= 1 / mult and c >= mult * max(h, b)
        assert Q >= max(b, b + (h - b) * A) and T >= N + j + max(c, 1 / m)
        scales.append(
            SimpleNamespace(
                Q=lambda d, Q=Q, b=b: Q + b * d, T=lambda d, T=T, c=c: T + c * d, M=cap, D=D
            )
        )
        profiles += 1
    base, one, two = scales
    for u in [x, 1]:
        assert 2 * (max(u, L * a * base.Q(u)) ** 2 + e * base.T(u) ** 2) < (L - 2) * (
            2 * u - u * u - e * K * (K + 1)
        )
    assert (
        max(
            (eta + a * L * base.Q(0)) ** 2 + e * base.T(0) ** 2,
            max(x, a * L * base.Q(x)) ** 2 + e * base.T(x) ** 2,
        )
        <= 2 * U
    )
    assert (
        beta + max(eta + a, x) ** 2 + e * (K + 2) ** 2 <= 2 * G and 0 < G + g * one.Q(x) <= W <= C1
    )
    for j, (t, C) in enumerate([(one, C1), (two, C2)], 1):
        assert 2 * U + max(x, eta + a * (t.Q(x) + j)) ** 2 + e * t.T(x) ** 2 <= 2 * C
    # Check the six single endpoints and the pair bound using exact fractions.
    B = 1 - lo - gam
    H = 1 - a - xi
    assert s <= B / 2 <= H - w <= 1 + hi
    for z, E, f, d in [
        (s, B - s, H - s, s),
        (B / 2, B / 2, H - B / 2, B / 2),
        (H - w, H - w, w, H - w),
        (1 + hi, 1 + hi, w, 1 + hi),
        (s, B - s, s - a * P, B - s),
        (V + a * P, B - (V + a * P), V, B - (V + a * P)),
    ]:
        D = d - one.D
        assert min(D, E, f) > 0
        ratio = ((C1 - W) / E + W / min(E, f) + one.M * (z - th)) / D
        assert ratio < 1
        ones.append((ratio, int(N)))
    E = 1 - 2 * (s + gam)
    f = H - s - lam
    D = E - lo - two.D
    assert 0 < D <= E <= f
    ratio = (C2 / E + two.M * (s - th)) / D + g / f**2
    assert ratio < 1
    pairs.append((ratio, int(N)))
assert len(ranks) == 27 and rank == 75 and 1 - spent == F("-0.00505573")
print("Distinct ranks", len(ranks), "final rank", rank, "residual bound", 1 - spent)
print("Tables", len(data), "matching profiles", profiles)
for name, tests in [("single", ones), ("pair", pairs)]:
    mx, n = max(tests)
    print(name, len(tests), "maximum ratio", float(mx), "N", n)
