# A cutoff of 25 million for Erdős 617

Robert Sneiderman · 13 December 2026 · [Lean theorem](src/Cutoff25.lean) · [Replay instructions](README.md)

**Theorem.** If $r$ is an integer at least $`25\,000\,000`$, then in every $r$-edge-coloring of $`K_{r^2+1}`$ some $r+1$ vertices miss a color.

The proof follows [Cinna Davis and OpenAI GPT-6.3 Astra](https://github.com/1337isnot1337/solved-conjectures/blob/600008a40f9d618cc0627f9271f0be5ce72ed2e6/research/bounty-continuation-2026-11-21/erdos617/cutoff.md), building on [jacklarmer's pivot method](https://github.com/jacklarmer/erdos-617/blob/7e4ea144cb951fffea8f8f923d44999d8ae58ebc/cutoff8.md). The changes are a finite reciprocal estimate retaining the upper endpoint, a deterministic proof of the pair-penalty lemma with more slack, and a simultaneous choice of the row caps, prices and contact bounds. All terminating decimals are exact. I used OpenAI Codex for the argument, formalization, checks and writing. The accompanying [arithmetic check](verify25.py) uses rational inequalities.

## 1. Normalization and pivot rows

Suppose otherwise. A set of $r+1$ vertices independent in one color misses that color. A clique of that size in one color misses every other color. Thus each color graph has independence and clique numbers at most $r$. Write $`n=r^2+1`$. A sparsest color has $`2e\le rn`$. If its largest clique has order at most $r-1$, [Abiad, Kumar and Pragada, Theorem 3.1](https://arxiv.org/abs/2609.00210) and Cauchy–Schwarz give

```math
\alpha\ge\sum_x\frac{2}{\deg(x)+r}\ge\frac{2n^2}{2e+rn}\ge n/r>r.
```

Fix a monochromatic clique of size $r$ with vertices $`f_i`$. Each outside point sees every other color on its edges to the clique. Only one of these colors can repeat and then only twice. Choose a different color with the fewest such repeats, and call its graph $G$. The number $t$ of repeats in this color is at most $`\lfloor(r^2-r+1)/(r-1)\rfloor=r`$.

The support of $x$ consists of those $i$ with $`f_i\in N[x]`$ in $G$. The pivots form an independent set. Each support has size one or two, with exactly $t$ doubles. The vertices supported on $`\{i\}`$ form a clique $`C_i`$ containing $`f_i`$, since a nonadjacent pair could replace $`f_i`$.

Use $`\rho=1/r`$, $`u(U)=\rho|U|`$, and multiply pair counts by $`\rho^2`$. Write $W(U)$ for unordered internal nonedges and $`e_*(U,B)`$ for edges across disjoint sets, both normalized. Put $`\Phi(U)=2u(U)-u(U)^2+2W(U)`$. For every $U$,

```math
W(U)\ge(1-\rho)(u(U)-1).
```

Indeed each other color has at least $`|U|-r`$ edges, by deleting a vertex per edge. For $u(U)=l+z$ with integer $`l\ge1`$ and $`|z|\le1`$,

```math
\Phi(U)\ge l-z^2+2\max(z,0)-\rho(l+1)^2.
```

For each other color apply the two integer tangents to the Turán bound, $`r\binom l2+rz(l-1)`$ and $`r\binom l2+rzl`$, and substitute the larger one.

Write $`a_i=1-u(C_i)\ge0`$. Then $`\sum_i a_i=(t-1)\rho<1`$. Applying the first bound to two rows gives $`e_*(C_i,C_j)\le a_i a_j+\rho(1-a_i-a_j)`$.

## 2. Assigning doubles

Set $a=.00185$, $m=.012$, $w=.022$, $p=.001851$, $V=.191$ and $g=.000003463$. Take as a seed all indices with $`a_i>a`$, or a single index if there are none. There are at most $540$ seed indices. Among supersets $H$ of this seed, maximize the mass of doubles supported inside $H$ minus $`m|H|`$. Comparing with the seed bounds the number of additional indices by $1/m$, hence by $83$ after rounding down. Thus the number $k$ of heavy indices in $H$ lies between one and $623$. Adding any light index cannot improve the score, so the mass of doubles joining it to $H$ is at most $m$. At least 59 light indices remain. Two light cliques have edge mass at most $`a^2+\rho\le g`$.

Write $`c_i(x)=u(C_i\cap N[x])`$. At a light clique, outside points of mass $q$ each missing mass at most $`z\le V`$ satisfy

```math
q(1-z-\rho/2-q/2)\le(1-\rho)a_i,\qquad q\le a_i/(1-z-p).
```

The first bound counts missing pairs after adjoining those points, allowing every new pair to be missing. It holds for every subset. A subset of mass in $`(2a,2a+\rho]`$ violates it since $`2a(1-V-a-\rho)>a`$. Thus $`q\le2a`$ and $`a+\rho\le p`$ gives the second bound.

Allow $`\lfloor ra_i/(1-w-p)\rfloor`$ extra vertices at light index $i$. Assign each light-light double to a support index where it misses mass less than $w$. Otherwise the two sets it misses have product mass at least $`w^2>g`$ and contain a nonadjacent pair across the rows. The double, that pair and the untouched pivots give $r+1$ independent vertices. The allowance suffices by the preceding bound. Then consider light-heavy doubles at each light index in increasing order of missed mass, filling the allowance and stopping before the missed mass exceeds $V$. Write $`P_i`$ for all assigned vertices, $`p_i=u(P_i)`$ and $`B_i=C_i\cup P_i`$.

The remaining set $Y$ has mass $k+d$, where

```math
d=\rho+\sum_{\mathrm{light}}(a_i-p_i),\qquad -.02444\le d\le1.
```

Use the allowance for the lower bound and $`t\le r`$ for the upper. Each $`y\in Y`$ has at most one light support $i(y)$. When present, put $`b_y=1-a_{i(y)}-c_{i(y)}(y)`$. All doubles missing at most $w$ fit, so $`b_y\ge w`$. The mass $`m_i`$ of points in $Y$ with $i(y)=i$ is at most $m$, and $`\sum m_i\le1`$ since they are doubles.

## 3. Reciprocals

For $`w\le z\le V`$ the mass $`F_i(z)`$ with $i(y)=i$ and $`b_y\le z`$ satisfies

```math
F_i(z)\le a_i\frac{z+p}{1-z-p}.
```

If nonzero, the allowance was filled with points missing at most $z$. Its mass is at least $`a_i`$, since $`ra_i`$ is integral. Apply the preceding subset bound to the union and subtract $`a_i`$.

In the base case keep all points. In either extension case discard points with defined $i(y)$ and $`b_y\le T`$. For retained points write $`t_y=1/(b_y-v)`$ when defined and zero otherwise. The table bounds discarded mass $D$, $`M_i=\rho\sum_{i(y)=i}t_y\le M`$, $`\sum M_i\le Q`$, and $`\log((V-v)/(T-v))\le L`$.

| Prescribed points | $v$ | $T$ | $D$ | $Q$ | $M$ | $L$ |
|---|---:|---:|---:|---:|---:|---:|
| 0 | 0 | .022 | 0 | 8.006 | .068 | 2.1613 |
| 1 | .059 | .073 | .081 | 15.17 | .105 | 2.2438 |
| 2 | .118 | .133 | .1559 | 23.525 | .1826 | 1.5825 |

Use the cumulative bound at $T$ for discards. For reciprocals raise the lower truncation of $`b_y`$ from $T$ to $V$ in steps between consecutive values. On a step $l$ to $u$, the decrease in the weighted sum is at most $`F_i(l)(1/(l-v)-1/(u-v))`$. Since $`1-(l-v)/(u-v)\le\log((u-v)/(l-v))`$, summing gives

```math
 M_i\le\frac{m_i}{V-v}+\frac{a_i}{1-V-p}
 \left[L+(v+p)\left(\frac1{T-v}-\frac1{V-v}\right)\right].
```

Here the negative endpoint is retained. Apply the bounds on $`m_i,a_i`$ and their sums. Each row satisfies $`59M\le Q`$.

## 4. Pair costs and contacts

For distinct retained $y,z$ define

```math
\omega_{yz}=t_y c_{i(y)}(z)+t_z c_{i(z)}(y)+g t_y t_z.
```

Omit terms involving an undefined index. Write $`\Omega=\rho^2\sum_{y<z}\omega_{yz}`$, with any ordering, and $`g_i=e_*(C_i,Y)`$ using all of $Y$. Including extra nonnegative terms gives

```math
\Omega\le\sum_i M_i g_i+gQ^2/2.
```

In the base row, every independent $`I\subseteq Y`$ satisfies $`|I|-\omega(I)\le k`$, where $`\omega(I)`$ is the **unscaled** sum on unordered pairs in $I$. Use the pivot in every light row absent from the supports of $I$. For each remaining light row designate one supporting witness $`y\in I`$, distinct across rows, and choose uniformly and independently in $`C_{i(y)}\setminus N[y]`$. Untouched pivots have no conflicts. A changed row conflicts with another $`z\in I`$ with probability at most $`t_yc_{i(y)}(z)`$. Two changed rows conflict with probability at most $`gt_yt_z`$. Thus the expected number of conflicts is at most $`\omega(I)`$. Deleting at most one endpoint per conflict leaves at most $r$ independent vertices, which proves the bound.

Write $`\Phi(Y)=k+\beta`$. The [deterministic partition lemma](PARTITION.md) gives $`\beta\le4\Omega`$. For $h$ light indices $S$, put $`A_S=\sum_{i\in S}a_i`$ and $`E_h=(624+h)^2/25\,000\,000`$. The two potential bounds on $Y$ and on $`Y\cup\bigcup_{i\in S}C_i`$ give

```math
2\max(d,0)-d^2-E_0\le\beta,\qquad
2\sum_{i\in S}g_i\le\beta+(d-A_S)^2+E_h .
```

Indeed each clique adds at most one before subtracting twice its contacts. We need only $`h\le59`$, so $`d-A_S\in[-1,1]`$.

Since $`M_i\le Q/59`$ and $`\sum M_i\le Q`$, transferring weight from smaller to larger contacts bounds $`\sum M_i g_i`$ by $Q/59$ times the sum of the 59 largest contacts. Hence with $Q=8.006$,

```math
\beta\le4\Omega\le(2Q/59)(\beta+\max(d^2,(d-59a)^2)+E_{59})+2gQ^2 .
```

For $`d\in[.02444,1]`$ replace the maximum by the larger of $`d^2,(59a)^2`$. Substitution of the lower bound on $`\beta`$ gives a contradiction for each branch by concavity of the difference and strict positivity at both ends. Thus $`|d|\le.02444`$. Use $`(.02444+59a)^2`$ for the squared remainder. Rearrangement gives

```math
-.01618\le\beta\le .01425,\qquad 12\Omega-\beta\le .0341.
```

For the last inequality the coefficient of $`\beta`$ is $`6Q/59-1<0`$. The sums of any 1, 2 and 59 contacts are bounded by $.01529,.01536,.02538$ respectively. Applying the same transfer to the other rows gives $`\Omega\le .007,.0111`$ respectively.

## 5. Primary rows and credits

The partition lemma gives $k$ parts of $Y$ with total internal nonedge mass at most $.01705$. Minimize this mass over all $k$-partitions, allowing empty parts. Write $`H_j`$ for the resulting parts, $`z_j=u(H_j)-1`$, $`\mu_j=W(H_j)`$ and $`\mu=\sum\mu_j`$. Then

```math
(1-\rho)\sum_j\max(z_j,0)\le\mu,\qquad -.0415\le z_j\le .017051.
```

Use $`\sum z_j=d`$ for the lower bound. Thus no part is empty. The edge mass $X$ between different parts satisfies $`2X=2\mu-\beta-\sum z_j^2`$, so $`X\le .02515`$.

The primary rows are these parts and the light $`B_i`$. Let $A(x)$ be the missing mass in the primary row of $x$, excluding $x$. In $`B_i`$ it is at most $`V+p_i<.194`$. In $`H_j`$ moving $x$ to any other part would remove $`\rho A(x)`$ and add $`\rho`$ times the missing mass there. Hence every other part has missing mass at least $A(x)$ for $x$.

At every row other than its own give $x$ the following credits, summing to $F(x)$. At a light row with $`c_i(x)\ge .059`$ give $`c_i(x)-.032`$. At a heavy part with $`c'_j(x)=u(N[x]\cap H_j)\ge .277`$ give $`c'_j(x)-.083`$. Such points are arrivals at that row.

For a light row, any subset of arrivals of mass $s$ satisfies

```math
s(.059+a_i-\rho/2-s/2)\le(1-\rho)a_i
```

by adjoining it to $`C_i`$. A subset with $`.06<s\le .06+\rho`$ violates this, even at $`a_i=a`$, the worst case since $`s<1-\rho`$. Hence total arrival mass $`q\le .06`$. Against $`B_i`$ each arrival misses at most $`1-a_i-c_i(x)+p_i`$. Add $`(q-\rho)/2`$ for other arrivals. The total is at most $`1-\rho`$ minus its credit.

At a heavy part with $`z=z_j`$, the analogous bound is

```math
s(.277-z-\rho/2-s/2)\le\mu_j-(1-\rho)z.
```

If $`z+q/2+\rho/2>.083`$, take a subset just above $`2(.083-z)-\rho`$ by at most $`\rho`$. This threshold is positive. The left side is at least $`(2(.083-z)-\rho)(.194-\rho/2)`$. For $`z\ge-.02444`$ this exceeds $`.01705-(1-\rho)z`$ by checking the endpoint and comparing slopes. For smaller $z$ the other parts consume at least $`(1-\rho)(-.02444-z)`$ of $`\mu`$, so the right side is at most $.01705+.02444$. This again gives a contradiction. Thus $`z+q/2+\rho/2\le .083`$, which gives the same credit rule.

Apply the first nonedge bound to each primary row enlarged by its arrivals and sum. The primary rows have total mass $`r+\rho`$. Their total internal nonedge mass $`W_0`$ satisfies

```math
 W_0\ge(1-\rho)\rho+\rho\sum_x F(x).
```

## 6. Extending prescribed points

Call $x$ deficient if $`F(x)<A(x)`$. First prescribe one deficient point in $Y$ with $`A(x)\ge .194`$ and require a representative of every row. Next prescribe two nonadjacent deficient points in the same primary row and require all rows except that one. In either case an independent choice together with the prescribed set $R$ has $r+1$ members.

Use the corresponding table row. In each required heavy part choose independently and uniformly from retained vertices outside $`N[R]`$. Let all list masses be at least $`D_1`$ and all but at most one at least $`D_2\ge D_1`$. Let $S$ consist of the required light support indices of $R$. Its size is at most $`|R|`$, since a member of a light primary row has the exempt index in its support in the two-point case. For $`i\in S`$ choose independently and uniformly in $`C_i\setminus N[R]`$, of mass at least $f$.

Elsewhere use the pivot unless a chosen heavy representative has that light support. In this case designate one such representative $y$ as witness. Choose independently in $`C_{i(y)}\setminus N[y]`$ after blocking, for each prescribed point, up to $`\lfloor .059r\rfloor`$ of its neighbors there. Fix these blocked sets in advance, taking all available up to the quota. The list mass is at least $`b_y-v>0`$. The residual contact per prescribed point is zero below $.059$, otherwise at most $`c_i(x)-.059+\rho\le c_i(x)-.032`$. The row is outside that point's primary row, so the residuals sum to at most its credits.

The probability of any conflict is at most

```math
\frac{X+\Omega}{D_1D_2}
+\frac1{D_1}\left(\frac{\sum_{i\in S}g_i+|S|gQ}{f}
+M\sum_{x\in R}F(x)\right)+\binom{|S|}{2}\frac{g}{f^2}.
```

Indeed each heavy candidate has selection probability at most $`\rho/D_1`$, each distinct pair at most $`\rho^2/(D_1D_2)`$, including zero for a common part. Condition on the heavy choices. Heavy-heavy conflicts cost $X$ after scaling. Witness rows avoid their own witnesses and the remaining conflicts with heavy choices and other witness rows are covered by the selected pair costs. A row in $S$ against heavy choices uses $`g_i`$, and against witness rows uses $g/f$ times the selected witness weights. Their expected total is at most $`Q/D_1`$, or $`M/D_1`$ for a fixed index, the latter paying for the residual contacts. Two rows in $S$ cost at most $`g/f^2`$. Unchanged pivots have no conflicts. The estimate never assumes independence after witness designation.

For one point put $`z=A(x)\ge .194`$. Contacts in other heavy parts are at most $z+.083$, and in light cliques at most $z+.032$, by deficiency and the thresholds. The move bound, the size bounds and $`b_x\ge w`$ when defined give

```math
D_1=z-.081,\quad D_2=\max(z,.8755-z)-.081,\quad f=\max(.022,.96615-z).
```

Only the point's own heavy part may need $`D_1`$. Substituting gives

```math
\frac{.03215}{D_1D_2}+\frac{(.01529+15.17g)/f+.105z}{D_1}<1.
```

Subtract one from the left side and multiply by $`D_1`$. The result is convex between the switches at $.43775$ and $.94415$, since it is affine plus positive multiples of reciprocals of positive affine functions. Check the four endpoints including $.194$ and $1.017051$. Thus every deficient point has $`A(x)<.194`$.

For two points, each contact in other heavy parts is at most $.277$ and in required light cliques at most $.226$. Use $`D_1=D_2=1-.0415-2(.277)-.1559=.2486`$ and $f=1-a-2(.226)=.54615$. The bound is

```math
\frac{.03625}{.2486^2}+\frac{(.01536+2(23.525)g)/.54615+.1826(.388)}{.2486}
+\frac{g}{.54615^2}<1.
```

Thus two deficient vertices in a primary row must be adjacent. Every missing pair in a primary row has a nondeficient endpoint. Charge it there. Each endpoint pays at most $`\rho F(x)`$, so $`W_0\le\rho\sum_x F(x)`$, contradicting Section 5.
