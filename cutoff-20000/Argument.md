# A cutoff of 20,000 for the Erdős–Gyárfás balanced colouring conjecture

Rob Sneiderman · 14 December 2026

For every integer $r\ge 20{,}000$, every colouring of the edges of $K_{r^2+1}$ with $r$ available colours has $r+1$ vertices whose edges miss a colour.

This note gives the change to [the 26,500 argument](https://github.com/Robby955/erdos-617-fixed-cases/blob/cutoff-26500/cutoff-26500/Argument.md). It retains [André Röhrig’s fractional matching and joint Turán estimate](https://github.com/AndreRoehrig/optimization-constants-certificates/tree/08f9d3795bdcbfa2bdba6e7b618c4f0b4083fdf8/balanced-coloring-200000). The pivot setup follows [Jack Larmer](https://github.com/jacklarmer/erdos-617/blob/7e4ea144cb951fffea8f8f923d44999d8ae58ebc/eight.md). See also [Cinna Davis and Astra on simultaneous removal](https://github.com/1337isnot1337/solved-conjectures/blob/250bf8d4286e43fd883d6e790e95654d91333eee/research/bounty-continuation-2026-11-21/erdos617/simultaneous/README.md).

## Two rows

Suppose there is no such set. Fix a target colour and $r$ independent pivots as in the earlier proof. A vertex's supports are the pivots in its closed neighbourhood in the target graph. Each vertex has one or two supports. Let $C_i$ be the clique of vertices supported only at pivot $i$. Write $D$ for the number of vertices with two supports and $d_i=r-|C_i|$ for the integer shortfalls. We have $D\le r$ and

$$
d_i\ge 0,\qquad \sum_i d_i=D-1<r.
$$

Let $m,n$ be the largest two shortfalls, at distinct pivots. The key inequality is $m+n>4r/25$. Once those two rows are set aside, the sum of the normalized shortfalls on all other rows is less than $0.84$. The bound on $D$ stays the same.

## Assigning vertices and marking outsiders

Call a vertex of $C_i$ a hole for $x$ if it lies outside the closed neighbourhood of $x$. Every subset $S$ contains at least $(r-1)(|S|-r)$ unordered missing pairs in the target colour. Indeed, each of the other colours has independence number at most $r$, so deleting an endpoint of each edge of that colour must remove at least $|S|-r$ vertices.

Suppose $p^2>r+mn$. Applying the missing-pair bound to $C_i\cup C_j$ bounds the number of edges between the two cliques by $r+d_i d_j$. Thus any two lists of $p$ vertices in distinct rows contain a nonadjacent pair across the lists.

Here is the replacement argument used twice below. Suppress a set $F$ of pivots. An independent set $X$ larger than the number of remaining pivots cannot have $p$ common holes in every suppressed row. Otherwise take a minimal subset $Y$ of $X$ with fewer remaining supports than vertices. Write $K$ for its remaining supports. Minimality gives $|K|=|Y|-1$ and every pivot in $K$ supports at least two members of $Y$ (a pivot used just once would disappear on deleting that vertex). Since each vertex has at most two supports, at most two suppressed pivots support members of $Y$. For each of these choose a common hole, choosing a nonadjacent pair if there are two. The enlarged independent set now has more vertices than supports. Adding all unused pivots contradicts the independence bound.

Suppressing all pivots and taking $X=\{x\}$ lets us assign each vertex to a row where it has fewer than $p$ holes. Keep $C_i$ in its own assigned part $B_i$. In row $i$ mark the vertices outside $B_i$ with at most $H_i$ holes in $C_i$, giving a set $M_i$. Choose $2(H_i+1)\ge r-d_i+p$. If two nonadjacent vertices of $B_i$ are unmarked everywhere, in every other row they have at least $p$ common holes. Suppress every pivot except $i$ and apply the replacement argument to this pair. Consequently every missing pair within any part has a marked endpoint.

## Counting missing pairs

For each row put $d=d_i$, $H=H_i$. Choose a common $A$ and a row-dependent $K$ with $p\le H$ such that

$$
2(r-1)(J+1)>2(r-1)d+2q(J+1)+J(J+1)
$$

for $(q,J)=(p,A),(H,K)$, and $2p+3A+K+2H+2\le 2r$. Adding $J+1$ outsiders with at most $q$ holes each to $C_i$ would contradict the missing-pair bound. Thus $a=|B_i\setminus C_i|\le A$ and $a+b\le K$ for $b=|M_i|$.

Let $e_i$ count unordered missing pairs in $B_i$. Apply the bound to $B_i\cup M_i$ and subtract the pairs meeting $M_i$. This gives

$$
e_i\ge (r-1)(|B_i|-r)+b\left(r-1-H-a-\frac{b-1}{2}\right)
\ge (r-1)(|B_i|-r)+b(p+A).
$$

Each vertex has at most $p+A$ holes in its assigned part. Counting missing pairs at marked endpoints gives $\sum_i e_i\le (p+A)\sum_i |M_i|$. The lower bounds exceed this by at least $r-1$, since the parts cover $r^2+1$ vertices.

## The parameters and the rank tests

[DeficitLinear.lean](New617/DeficitLinear.lean) first applies the preceding contradiction with all shortfalls at most $\lfloor r/9\rfloor$, so $m>r/9$. Suppose $m+n\le 4r/25$. In the following table $l\le 10000m/r\le u$. Take $p=\lceil wr/10000\rceil$, $A=\lfloor ar/10000\rfloor$, $K=d+\lfloor kr/10000\rfloor$ and $H=\lfloor(r-d+p-1)/2\rfloor$.

| l | u | w | a | k |
|---:|---:|---:|---:|---:|
| 1111 | 1321 | 807 | 1572 | 2843 |
| 1321 | 1415 | 633 | 1658 | 3115 |
| 1415 | 1471 | 527 | 1707 | 3293 |
| 1471 | 1511 | 448 | 1741 | 3424 |
| 1511 | 1546 | 378 | 1770 | 3549 |
| 1546 | 1582 | 302 | 1799 | 3673 |
| 1582 | 1600 | 185 | 1795 | 3363 |

[StrongPair.lean](New617/StrongPair.lean) checks $p^2>r+mn$ and all the counting inequalities for every $0\le d\le m$, including rounding, for $r\ge 19{,}000$. This proves the two-row inequality. The rest of the proof uses $r\ge 20{,}000$.

A failed rank test with parameters $N,t$ gives at least $N+1$ normalized shortfalls above $t$. For a retry at rank $N$ we keep the original pair and choose $N-2$ other rows above $t$. The remaining sum is less than $0.84-(N-2)t$. [RankCredit.lean](New617/RankCredit.lean) accounts for the possible overlap with the pair.

The first 28 failures would give successively tighter bounds at rank 20. The last four would raise the rank one at a time to 24 and leave the sum outside these rows at most $-0.0198814514$. All shortfalls are nonnegative, so one of the [32 tests](cases.txt) succeeds. For each test the cost of traversing its entire list of [growth intervals](profiles.txt) is at least $1.0000903375$. Growth therefore stops. The replacement and partition estimates from the earlier argument then give the contradiction. The [replay instructions](README.md) reconstruct the full Lean proof.
