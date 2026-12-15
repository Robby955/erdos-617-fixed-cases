# A uniform cutoff of 13,500 for the Erdős–Gyárfás balanced colouring conjecture

Rob Sneiderman · 15 December 2026

For every integer $r\ge13{,}500$, colour the edges of $K_{r^2+1}$ from a palette of $r$ colours. Some $r+1$ vertices span edges of at most $r-1$ colours. Unused colours are allowed. This proves $R\le13{,}500$ for the [least uniform threshold of 101a](https://teorth.github.io/optimizationproblems/constants/101a.html) and adds 3,500 integer cases to the 17,000 bound. The conjecture asks for $R=3$.

This account follows the reconstructed sources. `lean/Bound.lean` proves the claim on unordered edges, counts colours on increasing pairs and bounds the least threshold. `lean/Result.lean` permits arbitrary values on loops, which the conclusion ignores.

The argument uses [Jack Larmer’s](https://github.com/jacklarmer/erdos-617/blob/7e4ea144cb951fffea8f8f923d44999d8ae58ebc/eight.md) pivot method, the row counting argument of [Cinna Davis and OpenAI GPT-6.3 Astra](https://github.com/1337isnot1337/solved-conjectures/blob/250bf8d4286e43fd883d6e790e95654d91333eee/research/bounty-continuation-2026-11-21/erdos617/simultaneous/README.md), [André Röhrig’s fractional matching method](https://github.com/AndreRoehrig/optimization-constants-certificates/tree/08f9d3795bdcbfa2bdba6e7b618c4f0b4083fdf8/balanced-coloring-200000) and [my two-row exchange and rank tests at 20,000](https://github.com/Robby955/erdos-617-fixed-cases/blob/cutoff-20000/cutoff-20000/Argument.md). It retains [wanli1145’s](https://github.com/wanli1145/erdos-617-cutoff-17000/tree/a25bdef7621d8f5017abedc499c74dc741a4c023) cap on weighted loads, signed cross-edge estimate, refinements for one and two prescribed vertices, and integer certificate method at 17,000. The principal changes here concern how much of a light row is already occupied and how large two different sums of loads can be at once.

## From pivots to rows

Suppose the conclusion fails. Each colour graph has independence number at most $r$. The pivot argument gives a monochromatic set of $r$ vertices. A larger monochromatic set would already give the conclusion. Every outside vertex must see each of the other $r-1$ colours on its edges to the pivots. For each such colour call a vertex seeing it twice a double. Each outside vertex is a double for at most one colour, so averaging gives a colour graph $G$ with at most $r$ doubles (`lean/Cutoff298/Supports.lean`).

Put $\rho=1/r\le\varepsilon=1/13500$ and $\mu(S)=\rho |S|$. The singleton row $C_i$ contains pivot $i$ and the outside vertices adjacent in $G$ to just that pivot. It is a clique, since two nonadjacent members could replace $i$ in the independent set of pivots. Each deficit $d_i=1-\mu(C_i)$ is nonnegative and their sum is less than one. Also each set $S$ contains at least $(r-1)(|S|-r)$ unordered nonedges of $G$, since deleting one endpoint of every edge of any one of the other colours leaves an independent set for that colour.

`lean/New617/StrongPair.lean` uses 60 integer intervals to find two rows with combined deficit above $0.1632$. A rank test seeks $N$ exceptional rows leaving individual deficits at most $a$ and total deficit at most $A$. When the total bound is available, failure on the $N$ largest deficits gives $N+1$ deficits above $a$. Keeping the original pair and taking $m-2$ additional rows from these leaves less than

$$
0.8368-(m-2)a,\qquad 2\le m\le N+1.
$$

This uses the pair only once, even on a return to a smaller rank. The 70 tests in `lean/New617/Selector.lean` use ranks 20 and 21. Failure throughout would give a final residual below $0.8368-18(0.054865387)=-0.150776966$.

A double is inside the exceptional set if both its pivot neighbours belong to it. Add a pivot whenever the mass of newly internal doubles would exceed the current limit. Each added mass is counted once. Across the tests, 820 intervals in the size of this set certify that continuing to the end would require mass at least $1.0000140257$. Doubles have mass at most one. Thus growth stops, leaving $k$ exceptional indices and $r-k$ light rows (`lean/New617/Rank.lean`).

## Already assigned vertices

In one light row let $C$ be the clique, $B=C\cup X$ the enlarged row with $X$ disjoint from $C$, and $Y$ its possible arrivals from outside $B$. Write $d=1-\mu(C)\le a$ and $x=\mu(X)\le Pd$. Vertices in $X$ miss at most mass $V$ of $C$, while arrivals meet at least mass $\lambda$ of $C$. Put $t=\lambda+a-\varepsilon-q/2$. The certificate checks

$$
1\le P\le2,\quad 2aP\le q,\quad 2(\lambda+a)\le1,\quad
a<qt,\quad t\le1-a-V-\lambda+(q-2a)/2.
$$

`jointLight` in `lean/New617/Arrival.lean` gives $\mu(Y)+2(\mu(B)-1)\le q-2a$. Otherwise take $Z\subseteq Y$ of mass $z$ just above $b=q-2(a-d)-2x\ge0$, with $z\le b+\rho$. Assign credit $c=t+x/2$ on $Z$ and $c+t-(q-2a)/2$ on $X$. The contact bounds give, for either kind of vertex, credit plus missed mass in $C$ plus $(x+z-\rho)/2$ at most $1-\rho$. The nonedge bound on $C\cup X\cup Z$ therefore limits total normalized credit to $(1-\rho)d$. But the credit equals

$$
(2x+z)t+\frac{x}{2}(x+z-q+2a)>d.
$$

Indeed $x\le2d$ makes the second term nonnegative and the first exceeds $qt-2(a-d)t>d$ since $0<t\le1/2$. This removes $aP$ from the previous sufficient lower bound on the arrival discount $\xi$, leaving $q/2-a+\varepsilon$.

## Coupled loads and the final count

Let $w_i\le m$ be the mass of the residual pool for light pivot $i$, which includes every neighbour still outside the enlarged light rows. Here $m$ is a mass bound. Use the coarse load $q_i=L\max(hd_i+B w_i,bw_i)$, where $L=4.53$ and $B,b$ are now scalar coefficients. Set $Q=\sum_i q_i d_i/a$. For $\tau,\delta\ge0$ require

$$
Lbm\tau\le a(c+\delta),\quad Lh(1+\tau)\le c+\delta,\quad
LB(1+\tau)\le c,\quad Lb\le c.
$$

In the first branch use $d_i\le a$, and in the second use $w_i\le m$. Both give

$$
q_i(1+\tau d_i/a)\le(c+\delta)d_i+cw_i.
$$

Summing with the mass budget gives $k+\sum_i q_i\le T(z)+\delta A-\tau Q$, where $T$ is affine and $z$ bounds the excess of the remaining mass over $k$. Large weighted load now lowers the allowable total. For negative excess $z$, the bound $Q\le L(R_0+Bz)$ uses the certified intercept $R_0$ only if the mass estimate justifies it at both deficit endpoints $0,A$. Otherwise we use $Q\le LR_0$. Convexity reduces the resulting quadratic estimate to five evaluations (`lean/New617/Base.lean` and `lean/New617/Loads.lean`).

Fractional matching and a penalized partition estimate now split the remaining vertices into $k$ rows. Since $k\ge10$ and the mass is at most $k+0.12$, a lightest part has mass at most $1.012$. The reinsertion bound permits an initial unordered error of $0.038$. Two overlap estimates shorten the allowance successively to $0.67$ and $0.60$ times its original value (`lean/New617/Refined.lean`).

Finally write $F(v)$ for a vertex’s total arrival credit. A vertex whose credit covers the mass of its nonneighbours in the row pays for all those nonedges. Otherwise the single-vertex test bounds the mass of its nonneighbours in the row by $\sigma$, so it can pay a fraction $F(v)/\sigma$ of each. When both endpoints use fractions, the pair test gives $F(u)+F(v)\ge\sigma$. Hence the within-row nonedge count, scaled by $\rho^2$, is at most $\rho\sum_v F(v)$. Applying the nonedge bound to each row enlarged by its arrivals gives a lower bound larger by $(1-\rho)\rho$, since the rows partition mass $r+\rho$. This contradiction completes the proof (`lean/New617/Close.lean` and `lean/Cutoff298/FinishSum.lean`).
