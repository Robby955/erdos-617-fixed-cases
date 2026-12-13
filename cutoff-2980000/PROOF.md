# A cutoff of 2.98 million for Erdős 617

Robert Sneiderman · 13 December 2026 · [Lean theorem](Solution.lean) · [Replay instructions](README.md)

**Theorem.** If $r$ is an integer at least $`2\,980\,000`$, then in every $r$-edge-coloring of $`K_{r^2+1}`$ some $r+1$ vertices miss a color.

The proof follows [Cinna Davis and OpenAI GPT-6.3 Astra](https://github.com/1337isnot1337/solved-conjectures/blob/600008a40f9d618cc0627f9271f0be5ce72ed2e6/research/bounty-continuation-2026-11-21/erdos617/cutoff.md), building on [jacklarmer's pivot method](https://github.com/jacklarmer/erdos-617/blob/7e4ea144cb951fffea8f8f923d44999d8ae58ebc/cutoff8.md). The [25-million argument](https://github.com/Robby955/erdos-617-fixed-cases/releases/tag/cutoff-2026-12-13) uses one threshold for every pivot configuration. Here a failed test tells us how much of the total deficit has already been spent. We use the remainder to bound the assignment error, the discarded mass and the sum of reciprocal weights. The same potential controls crossing and contact costs, and two disjoint lists share one loss from discarding vertices. We keep the variable denominator in the reciprocal estimate and use three sets of coefficients in the [partition lemma](PARTITION.md). All terminating decimals are exact. The [arithmetic check](verify.py) uses rationals. The Lean proof is independent of that script.

## 1. Normalization and pivot rows

Suppose otherwise. A set of $r+1$ vertices independent in one color misses that color. A clique of that size in one color misses every other color. Thus each color graph has independence and clique numbers at most $r$. Write $`n=r^2+1`$. A sparsest color has $`2e\le rn`$. Here is the [argument used in Lean](Cutoff298/Pivot.lean) for the sparse-color step, following the method of [Abiad, Kumar and Pragada](https://arxiv.org/abs/2609.00210). Write $J$ for the sparsest graph. Maximize

```math
r\sum_x(2w_x-w_x^2)-2\sum_{\{x,y\}\in E(J)}w_xw_y
```

over the unit cube. At a positive coordinate, maximizing the single quadratic gives $`rw_x+\sum_{y\sim x}w_y=r`$. Multiplying by $`w_x`$ and summing shows that the maximum is $`r\sum_x w_x`$. Testing all coordinates equal to $1/2$ gives at least $rn/2$.

Choose a largest independent set $I$ of positive-weight vertices, maximizing its weight among ties. Every positive vertex lies in a closed neighborhood of a center in $I$. The positive vertices covered only by a particular center $i$ form a clique, since otherwise two of them replace $i$. Each such positive vertex has weight at most $`w_i`$ by the tie rule. If there were no clique of size $r$, at most $r-1$ positive vertices would be covered only by $i$. Count the full weight of each closed neighborhood and add $`w_i`$ per positive vertex covered only by $i$. This counts at least twice every positive weight, at cost at most $`w_i+\sum_{y\sim i}w_y+(r-1)w_i=r`$ per center. Hence $`n\le2\sum_x w_x\le r|I|\le r^2`$, a contradiction.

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

Use the first row of the following table for which at most $N$ indices have $`a_i>a`$. The column $`\Delta`$ bounds the sum of the deficits at the indices with $`a_i\le a`$. Write $K$ for the upper bound on the final number of heavy indices and $h$ for the number used in the contact estimate. Put $`\rho_0=1/2\,980\,000`$.

| Case | $a$ | $N$ | $m$ | $K$ | $h$ | $w$ | $p$ | $V$ | $g$ | $`\Delta`$ |
|---|---|---|---|---|---|---|---|---|---|---|
| A | 0.003318 | 8 | 0.011631 | 93 | 42 | 0.016849 | 0.0033184 | 0.219812 | 0.000011345 | 1 |
| B | 0.00331 | 27 | 0.01231 | 108 | 41 | 0.017628 | 0.0033104 | 0.220967 | 0.000011292 | 0.970138 |
| C | 0.003298 | 61 | 0.013485 | 135 | 39 | 0.019453 | 0.0032984 | 0.22315 | 0.000011213 | 0.907248 |
| D | 0.003298 | 107 | 0.014858 | 174 | 36 | 0.022897 | 0.0032984 | 0.227307 | 0.000011213 | 0.795116 |
| E | 0.003298 | 156 | 0.016909 | 215 | 33 | 0.027383 | 0.0032984 | 0.232241 | 0.000011213 | 0.643408 |
| F | 0.003298 | 198 | 0.022423 | 242 | 29 | 0.036784 | 0.0032984 | 0.2408 | 0.000011213 | 0.481806 |
| G | 0.00327 | 230 | 0.019294 | 281 | 36 | 0.05883 | 0.0032704 | 0.235068 | 0.000011029 | 0.34329 |
| H | 0.003105 | 256 | 0.022395 | 300 | 34 | 0.089669 | 0.0031054 | 0.23957 | 0.000009977 | 0.23865 |
| I | 0.002865 | 277 | 0.022182 | 322 | 40 | 0.081987 | 0.0028654 | 0.234652 | 0.000008544 | 0.15792 |
| J | 0.00256 | 296 | 0.023884 | 337 | 35 | 0.075101 | 0.0025604 | 0.23364 | 0.00000689 | 0.097755 |
| K | 0.00208 | 312 | 0.028531 | 347 | 29 | 0.068669 | 0.0020804 | 0.232388 | 0.000004662 | 0.049115 |
| L | 0.00124 | 325 | 0.032496 | 355 | 26 | 0.060491 | 0.0012404 | 0.232685 | 0.000001874 | 0.015835 |

**Why a row always applies.** Write $`t_j,N_j`$ for the thresholds and caps in table order, starting at $j=1$, and set $`N_0=-1`$. The thresholds are nonincreasing. If test $j$ fails, at least $`N_j+1`$ deficits exceed $`t_j`$. In decreasing order of deficit, the entries at ranks $`N_{j-1}+2`$ through $`N_j+1`$ then contribute at least $`(N_j-N_{j-1})t_j`$. These blocks are disjoint. Failure of all twelve tests would imply

```math
1>\sum_i a_i\ge\sum_{j=1}^{12}(N_j-N_{j-1})t_j
=\frac{200057}{200000}>1.
```

At the first success $j$, every earlier block consists of deficits strictly above the current threshold. Hence

```math
\sum_{a_i\le t_j}a_i\le\Delta_j
=1-\sum_{\ell<j}(N_\ell-N_{\ell-1})t_\ell.
```

The [Lean proof](Cutoff298/Selector.lean) avoids sorting. It tracks $`F(t)=\sum_i\min(t,a_i)`$. After failure at $t$ with cap $N$, for $`0\le s\le t`$ we have $`F(s)\le F(t)-(N+1)(t-s)`$ and $`\sum_{a_i\le s}a_i\le F(t)-(N+1)t`$. These estimates also work when two successive thresholds are equal. Deficits equal to the threshold stay on the light side of the test.

Start with the indices satisfying $`a_i>a`$, or one arbitrary index if there are none. Among supersets $H$ of this seed, maximize the mass of doubles supported inside $H$ minus $`m|H|`$. Comparing with the seed bounds the number of additional indices by $`\lfloor 1/m\rfloor`$, since all doubles have mass at most one. Thus $`1\le k=|H|\le N+\lfloor1/m\rfloor=K`$. Call the indices outside $H$ light. Adding any one of them cannot improve the score, so the mass of doubles joining it to $H$ is at most $m$. There are at least $h$ light indices. Two light cliques have edge mass at most $`a^2+\rho\le g<w^2`$.

Write $`c_i(x)=u(C_i\cap N[x])`$. At a light clique, outside points of mass $q$ each missing mass at most $`z\le V`$ satisfy

```math
q(1-z-\rho/2-q/2)\le(1-\rho)a_i,\qquad q\le a_i/(1-z-p).
```

The first bound counts missing pairs after adjoining those points, allowing every new pair to be missing. It holds for every subset. A subset of mass in $`(2a,2a+\rho]`$ violates it since $`2a(1-V-a-\rho)>a`$. Thus $`q\le2a`$ and $`a+\rho\le p`$ gives the second bound.

Allow $`\lfloor ra_i/(1-w-p)\rfloor`$ extra vertices at light index $i$. Assign each light-light double to a support index where it misses mass less than $w$. Otherwise the two sets it misses have product mass at least $`w^2>g`$ and contain a nonadjacent pair across the rows. The double, that pair and the untouched pivots give $r+1$ independent vertices. The allowance suffices by the preceding bound. Then consider light-heavy doubles at each light index in increasing order of missed mass, filling the allowance and stopping before the missed mass exceeds $V$. Write $`P_i`$ for all assigned vertices, $`p_i=u(P_i)`$ and $`B_i=C_i\cup P_i`$.

The remaining set $Y$ has mass $k+d$, where

```math
d=\rho+\sum_{\mathrm{light}}(a_i-p_i),\qquad -\eta\le d\le1,\qquad \eta>\Delta\left(\frac1{1-w-p}-1\right).
```

The allowance gives $`p_i\le a_i/(1-w-p)`$. The light indices are a subset of those with $`a_i\le a`$, so their deficits sum to at most $`\Delta`$. This gives the lower bound using Section 4. The upper bound follows from $`t\le r`$. Each $`y\in Y`$ has at most one light support $i(y)$. When present, put $`b_y=1-a_{i(y)}-c_{i(y)}(y)`$. All doubles missing at most $w$ fit, so $`b_y\ge w`$. The mass $`m_i`$ of points in $Y$ with $i(y)=i$ is at most $m$, and $`\sum m_i\le1`$ since they are doubles.

## 3. Reciprocals

For $`w\le z\le V`$ the mass $`F_i(z)`$ with $i(y)=i$ and $`b_y\le z`$ satisfies

```math
F_i(z)\le a_i\frac{z+p}{1-z-p}.
```

If nonzero, the allowance was filled with points missing at most $z$. Its mass is at least $`a_i`$, since $`ra_i`$ is integral. Apply the preceding subset bound to the union and subtract $`a_i`$.

For each row let $`\psi(x)=(x-v)/(1-x-p)`$. In the base case keep all points. In either extension case discard points with defined $i(y)$ and $`b_y\le T`$. For retained points write $`t_y=1/(b_y-v)`$ when defined and zero otherwise. The table gives upper bounds on the discarded mass $`D_j`$, $`M_i=\rho\sum_{i(y)=i}t_y\le M`$, $`\sum M_i\le Q`$, and $`\log(\psi(V)/\psi(T))\le L`$.

The subscript $j=0,1,2$ counts prescribed points. We use $`v_j=j\lambda`$, with $`\lambda`$ the light contact threshold from Section 5. Write $`D_j,Q_j,M_j,L_j,T_j`$ for its columns. In particular $`M_j`$ in a numerical bound is the common cap on the weights of individual light indices.

| Case | $j$ | $`v_j`$ | $`T_j`$ | $`D_j`$ | $`Q_j`$ | $`M_j`$ | $`L_j`$ |
|---|---|---|---|---|---|---|---|
| A | 0 | 0 | 0.016849 | 0 | 7.5511 | 0.06288 | 2.800601 |
| A | 1 | 0.078322 | 0.098965 | 0.113938 | 13.1996 | 0.10255 | 2.069441 |
| A | 2 | 0.156644 | 0.179012 | 0.222988 | 22.8732 | 0.2075 | 1.089361 |
| B | 0 | 0 | 0.017628 | 0 | 7.3905 | 0.06549 | 2.761331 |
| B | 1 | 0.078248 | 0.099046 | 0.110623 | 12.9284 | 0.10646 | 2.072001 |
| B | 2 | 0.156496 | 0.179129 | 0.216488 | 22.3124 | 0.21415 | 1.099341 |
| C | 0 | 0 | 0.019453 | 0 | 7.0639 | 0.06982 | 2.673601 |
| C | 1 | 0.078116 | 0.09932 | 0.103747 | 12.3598 | 0.11285 | 2.071271 |
| C | 2 | 0.156232 | 0.179517 | 0.202964 | 21.1922 | 0.22423 | 1.110541 |
| D | 0 | 0 | 0.022897 | 0 | 6.5284 | 0.0742 | 2.530911 |
| D | 1 | 0.078203 | 0.100545 | 0.092136 | 11.3242 | 0.11881 | 2.050691 |
| D | 2 | 0.156406 | 0.181223 | 0.179914 | 19.3097 | 0.23116 | 1.107931 |
| E | 0 | 0 | 0.027383 | 0 | 5.9129 | 0.08105 | 2.375281 |
| E | 1 | 0.078802 | 0.103543 | 0.076966 | 9.9807 | 0.12796 | 1.980441 |
| E | 2 | 0.157604 | 0.185002 | 0.14926 | 17.219 | 0.24614 | 1.062131 |
| F | 0 | 0 | 0.036784 | 0 | 5.2168 | 0.10041 | 2.117841 |
| F | 1 | 0.078369 | 0.117971 | 0.066492 | 7.867 | 0.14976 | 1.561951 |
| F | 2 | 0.156738 | 0.187301 | 0.113457 | 14.5452 | 0.28488 | 1.080151 |
| G | 0 | 0 | 0.05883 | 0 | 4.8191 | 0.08746 | 1.593371 |
| G | 1 | 0.078042 | 0.095655 | 0.037689 | 8.8583 | 0.14659 | 2.355861 |
| G | 2 | 0.156084 | 0.189238 | 0.081842 | 14.2498 | 0.25942 | 0.926521 |
| H | 0 | 0 | 0.089669 | 0 | 4.4587 | 0.09719 | 1.163321 |
| H | 1 | 0.076186 | 0.121833 | 0.034074 | 6.8447 | 0.1465 | 1.419671 |
| H | 2 | 0.152372 | 0.189564 | 0.056954 | 12.4522 | 0.26964 | 0.916031 |
| I | 0 | 0 | 0.081987 | 0 | 4.4613 | 0.09816 | 1.234051 |
| I | 1 | 0.073453 | 0.082387 | 0.014718 | 8.1522 | 0.17296 | 3.074851 |
| I | 2 | 0.146906 | 0.187535 | 0.03714 | 11.9455 | 0.26276 | 0.829931 |
| J | 0 | 0 | 0.075101 | 0 | 4.4125 | 0.1057 | 1.323561 |
| J | 1 | 0.069384 | 0.075501 | 0.008278 | 7.6756 | 0.18699 | 3.478531 |
| J | 2 | 0.138768 | 0.18583 | 0.022691 | 10.8139 | 0.25891 | 0.761781 |
| K | 0 | 0 | 0.068669 | 0 | 4.3739 | 0.12577 | 1.412921 |
| K | 1 | 0.062827 | 0.068929 | 0.003755 | 6.6338 | 0.19945 | 3.518131 |
| K | 2 | 0.125654 | 0.183831 | 0.011217 | 9.4685 | 0.27152 | 0.668351 |
| L | 0 | 0 | 0.060491 | 0 | 4.3226 | 0.14161 | 1.549951 |
| L | 1 | 0.054311 | 0.060748 | 0.001047 | 5.8083 | 0.19801 | 3.524311 |
| L | 2 | 0.108622 | 0.190151 | 0.003749 | 8.0782 | 0.26332 | 0.473871 |

Apply the cumulative bound at $T$ for discards. For the reciprocal sum, truncate $`b_y`$ below at $T$ and raise the truncation to $V$, stopping at every intermediate value of $`b_y`$. For consecutive stops $l<u$ write $`d=1/(l-v)-1/(u-v)`$ and $`c=1-v-p`$. The decrease in the sum for row $i$ is at most $`F_i(l)d`$. The [finite step estimate](Cutoff298/Sharp.lean) keeps the denominator $`1-l-p`$ until after using the identity

```math
\frac{l+p}{1-l-p}\,d
=\frac{v+p}{c}\,d+\frac{1-\psi(l)/\psi(u)}{c^2}
\le\frac{v+p}{c}\,d+\frac{\log(\psi(u)/\psi(l))}{c^2}.
```

The inequality uses $`\log x\le x-1`$ at $`x=\psi(l)/\psi(u)>0`$. Both terms telescope. At $V$ the remaining sum is at most $`m_i/(V-v)`$, which gives

```math
M_i\le\frac{m_i}{V-v}+\frac{a_i}{1-v-p}
\left[\frac{L}{1-v-p}+(v+p)\left(\frac1{T-v}-\frac1{V-v}\right)\right].
```

Write $`J`$ for the coefficient of $`a_i`$ in this bound. Summing over light rows uses $`\sum_i m_i\le1`$ and $`\sum_i a_i\le\Delta`$. Thus our table checks

```math
Q_j\ge\frac1{V-v}+\Delta J,\quad
M_j\ge\frac m{V-v}+aJ,\quad
D_j\ge\Delta\frac{T+p}{1-T-p}\quad(j=1,2\text{ for }D_j).
```

In the base case $`D_0=0`$. Each row satisfies $`hM\le Q`$.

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

Write $`\Phi(Y)=k+\beta`$. The [deterministic partition lemma](PARTITION.md) gives $`\beta\le4\Omega`$. For $j$ light indices $S$, put $`A_S=\sum_{i\in S}a_i`$ and $`E_j=\rho_0(K+1+j)^2`$. The two potential bounds on $Y$ and on $`Y\cup\bigcup_{i\in S}C_i`$ give

```math
2\max(d,0)-d^2-E_0\le\beta,\qquad
2\sum_{i\in S}g_i\le\beta+(d-A_S)^2+E_j .
```

Indeed each clique adds at most one before subtracting twice its contacts. We need only $`j\le h`$, so $`d-A_S\in[-1,1]`$ since $`\eta+ha\le1`$.

In each reciprocal estimate, $`M_i\le Q/h`$ and $`\sum M_i\le Q`$. Moving weight to larger contacts bounds $`\sum_i M_i g_i`$ by $Q/h$ times the sum of the $h$ largest contacts. In the base case, with $`u=2Q_0/h`$ and pair cost $`\Omega_0`$, we get

```math
\beta\le4\Omega_0\le u(\beta+\max(d^2,(d-ha)^2)+E_h)+2gQ_0^2.
```

The following bounds use $`\ell`$ and $B$ for the lower and upper bounds on $`\beta`$ and $U$ for the upper bound on the total nonedge mass in the partition.

| Case | $`\eta`$ | $`\ell`$ | $B$ | $U$ | $`p_+`$ | $`p_-`$ | $`X_0`$ |
|---|---|---|---|---|---|---|---|
| A | 0.020717 | -0.003395 | 0.019892 | 0.017536 | 0.0175361 | 0.038254 | 0.00759 |
| B | 0.020882 | -0.004423 | 0.02001 | 0.017614 | 0.0176141 | 0.038497 | 0.007609 |
| C | 0.021254 | -0.006659 | 0.020352 | 0.017859 | 0.0178591 | 0.039114 | 0.007683 |
| D | 0.021523 | -0.010741 | 0.021197 | 0.018589 | 0.0185891 | 0.040113 | 0.007991 |
| E | 0.020665 | -0.016084 | 0.022209 | 0.01971 | 0.0197101 | 0.040376 | 0.008606 |
| F | 0.020318 | -0.020228 | 0.022462 | 0.019881 | 0.0198811 | 0.0402 | 0.00865 |
| G | 0.022855 | -0.027209 | 0.020332 | 0.02444 | 0.0244401 | 0.047296 | 0.014274 |
| H | 0.024605 | -0.031009 | 0.019951 | 0.024889 | 0.0248891 | 0.049495 | 0.014914 |
| I | 0.026367 | -0.035705 | 0.018839 | 0.027861 | 0.0278611 | 0.054229 | 0.018442 |
| J | 0.029186 | -0.039189 | 0.020857 | 0.02817 | 0.0281701 | 0.057357 | 0.017742 |
| K | 0.032109 | -0.04167 | 0.024547 | 0.027694 | 0.0276941 | 0.059804 | 0.015421 |
| L | 0.034588 | -0.043726 | 0.026723 | 0.02681 | 0.0268101 | 0.061399 | 0.013449 |

If $`\eta\le d\le1`$, bound the maximum from above by $`\max(d^2,(ha)^2)`$. For either $`Z=d^2`$ or $`Z=(ha)^2`$ the quantity

```math
(1-u)(2d-d^2-E_0)-u(Z+E_h)-2gQ_0^2
```

is concave and strictly positive at both endpoints, contradicting the lower bound on $`\beta`$. Now $`|d|\le\eta`$. Let $`C=(\eta+ha)^2+E_h`$. For cases A–F, G–H and I–L respectively, let $`(P,\epsilon)`$ be $`(11,.04)`$, $`(11.4,.05)`$ and $`(12,.0625)`$. These are the coefficient on unordered pairs and the permitted error in the partition lemma. The table satisfies

```math
\ell\le-\eta^2-E_0,\quad u(B+C)+2gQ_0^2\le B,\quad Pu/4<1.
```

Consequently $`\ell\le\beta\le B`$ and

```math
P\Omega_0-\beta\le(Pu/4-1)\ell+(Pu/4)C+(P/2)gQ_0^2\le2U\le\epsilon.
```

Put $`\tau=(B-\beta)/2\ge0`$. For $`j=1,2,h`$ we use $`2G_j\ge B+(\eta+ja)^2+E_j`$. The sum of any $j$ contacts is at most $`G_j-\tau`$. For fewer contacts this follows by padding with other indices. With $`O_j\ge Q_jG_h/h+gQ_j^2/2`$, the weighted bound above therefore gives $`\Omega_j\le O_j-(Q_j/h)\tau`$ for $j=1,2$.

| Case | $`G_1`$ | $`G_2`$ | $`G_h`$ | $`O_1`$ | $`O_2`$ |
|---|---|---|---|---|---|
| A | 0.01175 | 0.011867 | 0.025862 | 0.009117 | 0.017053 |
| B | 0.012328 | 0.012451 | 0.026041 | 0.009156 | 0.016983 |
| C | 0.013627 | 0.01376 | 0.026546 | 0.00927 | 0.016943 |
| D | 0.016104 | 0.016251 | 0.027904 | 0.009497 | 0.017058 |
| E | 0.019293 | 0.01945 | 0.029893 | 0.0096 | 0.017261 |
| F | 0.0215 | 0.021665 | 0.030368 | 0.008586 | 0.016418 |
| G | 0.023946 | 0.024131 | 0.037014 | 0.009541 | 0.015771 |
| H | 0.025663 | 0.025855 | 0.037278 | 0.007739 | 0.014427 |
| I | 0.027461 | 0.027657 | 0.041465 | 0.008735 | 0.012993 |
| J | 0.030215 | 0.030413 | 0.040828 | 0.009157 | 0.013018 |
| K | 0.033295 | 0.033485 | 0.040393 | 0.009343 | 0.013398 |
| L | 0.035388 | 0.035553 | 0.040079 | 0.008986 | 0.012514 |

## 5. Primary rows and credits

Since $`d\le\eta<.04`$, the partition lemma applies with $`\delta=2U\le\epsilon`$. It gives $k$ parts of $Y$ with total internal nonedge mass at most $U$. Minimize this mass over all $k$-partitions, allowing empty parts. Write $`H_j`$ for the resulting parts, $`z_j=u(H_j)-1`$, $`\mu_j=W(H_j)`$ and $`\mu=\sum\mu_j`$. Then

```math
(1-\rho)\sum_j\max(z_j,0)\le\mu\le U,\qquad
\sum_j\max(-z_j,0)\le U/(1-\rho)+\eta\le p_-.
```

Indeed $`\sum z_j=d`$. Also $`U/(1-\rho)\le p_+`$, so $`-p_-\le z_j\le p_+`$, and every **pair** of distinct rows has total mass at least $`2-p_-`$. All parts are nonempty. The edge mass $X$ between different parts satisfies $`2X=2\mu-\beta-\sum z_j^2`$, giving $`X\le U-B/2+\tau\le X_0+\tau`$.

The primary rows are these parts and the light $`B_i`$. Let $A(x)$ be the missing mass in the primary row of $x$, excluding $x$. In $`B_i`$ it is at most $`V+p_i<\sigma`$. In $`H_j`$ moving $x$ to any other part would remove $`\rho A(x)`$ and add $`\rho`$ times the missing mass there. Hence every other part has missing mass at least $A(x)$ for $x$.

At each primary row other than its own, $x$ is an arrival if it has contact at least $`\lambda`$ with a light clique, or at least $`H_*=\sigma+\gamma`$ with a heavy part. In the light case give it credit $`c_i(x)-\xi`$, and in the heavy case give it credit $`c'_j(x)-\gamma`$ where $`c'_j(x)=u(N[x]\cap H_j)`$. Give zero credit otherwise. Let $F(x)$ be its total credit.

| Case | $`\lambda`$ | $`\xi`$ | $`\sigma`$ | $`\gamma`$ | $`H_*`$ | $`q_0`$ |
|---|---|---|---|---|---|---|
| A | 0.078322 | 0.038836 | 0.223462 | 0.065044 | 0.288506 | 0.077533 |
| B | 0.078248 | 0.038711 | 0.224613 | 0.064915 | 0.289528 | 0.077278 |
| C | 0.078116 | 0.038468 | 0.226788 | 0.065048 | 0.291836 | 0.07678 |
| D | 0.078203 | 0.038233 | 0.230961 | 0.06546 | 0.296421 | 0.076286 |
| E | 0.078802 | 0.038128 | 0.236243 | 0.0653 | 0.301543 | 0.076045 |
| F | 0.078369 | 0.037499 | 0.244636 | 0.061979 | 0.306615 | 0.07472 |
| G | 0.078042 | 0.037245 | 0.238822 | 0.076404 | 0.315226 | 0.074055 |
| H | 0.076186 | 0.035809 | 0.243393 | 0.077224 | 0.320617 | 0.070981 |
| I | 0.073453 | 0.034053 | 0.238182 | 0.087497 | 0.325679 | 0.067573 |
| J | 0.069384 | 0.032729 | 0.236816 | 0.092144 | 0.32896 | 0.065026 |
| K | 0.062827 | 0.031586 | 0.234911 | 0.095325 | 0.330236 | 0.062854 |
| L | 0.054311 | 0.039725 | 0.234257 | 0.09676 | 0.331017 | 0.079286 |

For a light row, any subset of arrivals of mass $s$ satisfies

```math
s(\lambda+a_i-\rho/2-s/2)\le(1-\rho)a_i
```

by adjoining it to $`C_i`$. If the total arrival mass $q$ exceeded $`q_0`$, take a subset with $`q_0<s\le q_0+\rho`$. Since $`s<1-\rho`$, the inequality is weakest at $`a_i=a`$. This contradicts $`q_0(\lambda+a-\rho-q_0/2)>a`$. Each arrival misses mass at most $`1-a_i-c_i(x)+p_i`$ in $`B_i`$. Charge half its possible missing mass to other arrivals, namely $`(q-\rho)/2`$. The resulting sum is at most $`1-\rho`$ minus its credit because

```math
q_0/2+a/(1-w-p)-a+\rho/2\le\xi.
```

At a heavy part with $`z=z_j`$, the analogous bound is

```math
s(H_*-z-\rho/2-s/2)\le\mu_j-(1-\rho)z.
```

If $`z+q/2+\rho/2>\gamma`$, take a subset just above $`2(\gamma-z)-\rho`$ by at most $`\rho`$. This threshold is positive since $`2(\gamma-p_+)>\rho`$. The left side is at least $`(2(\gamma-z)-\rho)(\sigma-\rho/2)`$. For $`z\ge-\eta`$ this exceeds $`U-(1-\rho)z`$ by the endpoint test

```math
(2(\gamma+\eta)-\rho)(\sigma-\rho/2)>U+\eta
```

and the slope comparison $`2\sigma<1-\rho`$. For smaller $z$ the other parts consume at least $`(1-\rho)(-\eta-z)`$ of $`\mu`$, so the right side is at most $`U+\eta`$. Thus $`z+q/2+\rho/2\le\gamma`$. Adding the half-charge for other arrivals to the missing mass in this part again gives at most $`1-\rho`$ minus its credit.

Apply the first nonedge bound to each primary row enlarged by its arrivals and sum. The primary rows have total mass $`r+\rho`$. Their total internal nonedge mass $`W_0`$ satisfies

```math
 W_0\ge(1-\rho)\rho+\rho\sum_x F(x).
```

## 6. Extending prescribed points

Call $x$ deficient if $`F(x)<A(x)`$. First prescribe one deficient point in $Y$ with $`A(x)\ge\sigma`$ and require a representative of every row. Next prescribe two nonadjacent deficient points in the same primary row and require all rows except that one. In either case an independent choice together with the prescribed set $R$ has $r+1$ members.

Use the corresponding table row from Section 3. In each required heavy part choose independently and uniformly from retained vertices outside $`N[R]`$. Let each such mass be at least $D>0$ and each distinct pair of masses have sum at least $D+E$ where $`E\ge D`$. Their product is at least $DE$, by expanding $`(x-D)(y-D)\ge0`$ for the two masses $x,y$.

Let $S$ consist of the required light support indices of $R$. Its size is at most $`|R|`$, since a member of a light primary row has the exempt index in its support in the two-point case. For $`i\in S`$ choose independently and uniformly in $`C_i\setminus N[R]`$, of mass at least $f$.

Elsewhere use the pivot unless a chosen heavy representative has that light support. In this case designate one such representative $y$ as witness. Choose independently in $`C_{i(y)}\setminus N[y]`$ after blocking, for each prescribed point, up to $`\lfloor \lambda r\rfloor`$ of its neighbors there. Fix these blocked sets in advance, taking all available up to the quota. The list mass is at least $`b_y-v>0`$. Put $`\theta=\lambda-\xi-10^{-6}`$. The tables give $`0<\theta<\sigma`$. At each light index $i$, let $`F_i^*(x)`$ be the credit of $x$ at that row, zero if $x$ is not an arrival. The residual contact is zero when $`c_i(x)\le\lambda`$. Otherwise it is at most $`c_i(x)-\lambda+\rho\le F_i^*(x)-\theta`$, since $`\rho\le10^{-6}`$.

Consequently the sum of the residual contacts of $x$ is at most

```math
\sum_{i\text{ light}}\max(F_i^*(x)-\theta,0)\le
\max(F(x)-\theta,0)=:B(x).
```

If any term on the left is positive, that term alone accounts for the deduction of $`\theta`$. The remaining terms are bounded by the corresponding credits. When all terms vanish the same bound holds. This [deduction](Cutoff298/Residual.lean) uses only one allowance per prescribed point, regardless of how many light rows are used.

The probability of any conflict is at most

```math
\frac{X+\Omega}{DE}
+\frac1{D}\left(\frac{\sum_{i\in S}g_i+|S|gQ}{f}
+M\sum_{x\in R}B(x)\right)+\binom{|S|}{2}\frac{g}{f^2}.
```

Indeed each heavy candidate has selection probability at most $`\rho/D`$, each distinct pair at most $`\rho^2/(DE)`$, including zero for a common part. Condition on the heavy choices. Heavy-heavy conflicts cost $X$ after scaling. Witness rows avoid their own witnesses and the remaining conflicts with heavy choices and other witness rows are covered by the selected pair costs. A row in $S$ against heavy choices uses $`g_i`$, and against witness rows uses $g/f$ times the selected witness weights. Their expected total is at most $`Q/D`$, or $`M/D`$ for a fixed index, the latter paying for the residual contacts. Two rows in $S$ cost at most $`g/f^2`$. Unchanged pivots have no conflicts. The estimate never assumes independence after witness designation.

Here $j=|R|$ and $`\Omega,Q,M`$ use the $j$th estimate. Section 4 bounds the numerator $`X+\Omega`$ by $`X_0+O_j+(1-Q_j/h)\tau`$, whereas the contact sum is at most $`G_j-\tau`$. Whenever $`(1-Q_j/h)f\le E`$, the terms involving $`\tau`$ have nonpositive sum. This is the [balance step](Cutoff298/CaseAOne.lean).

**One point.** Use $`B(x)\le F(x)`$. Put $`z=A(x)\ge\sigma`$, $`b=1-p_- -\gamma`$ and $`c=1-a-\xi`$. Contacts in other heavy parts are at most $`z+\gamma`$, and in light cliques at most $`z+\xi`$, by deficiency and the thresholds. Before discards, the move bound gives mass at least $z$ in every heavy list, and the size bound gives at least $b-z$ in every part other than its own. Discarding removes mass at most $`D_1`$ from **two lists combined**, since the lists are disjoint. Thus take

```math
D=z-D_1,\quad E=\max(z,b-z),\qquad f=\max(w,c-z).
```

The bound for $f$ uses the available list at its light support when present. Since $`0<Q_1<h`$, the difference $`E-(1-Q_1/h)f`$ is minimized at $b/2$, where it is nonnegative. The resulting probability is bounded by

```math
\frac{X_0+O_1}{DE}+
\frac{(G_1+Q_1g)/f+M_1z}{D}<1.
```

Subtract one and multiply by $D$. On each interval between the switches, the result is affine plus positive multiples of reciprocals of positive affine functions, hence convex. Check the four endpoints $`\sigma,b/2,c-w,1+p_+`$ in that order. Since an independent choice of size $r+1$ is impossible, every deficient point has $`A(x)<\sigma`$.

**Two points.** The first step gives $`F(x)<\sigma`$ for each prescribed point. Thus $`B(x)\le\sigma-\theta`$. Now each contact in another heavy part is at most $`H_*`$ and in a required light clique at most $`\sigma+\xi`$. The combined mass bound in Section 5 and the common discard set give

```math
D=1-p_- -2H_*-D_2,\quad E=1-2H_*,\qquad f=1-a-2(\sigma+\xi).
```

Indeed each list starts with mass at least $`1-p_-`$, two start with at least $`2-p_-`$ in total, and the two prescribed points cost at most $`2H_*`$ per list. The numerical checks give $`D>0,\ f>0,\ (1-Q_2/h)f\le E`$ and

```math
\frac{X_0+O_2}{DE}+
\frac{(G_2+2Q_2g)/f+2M_2(\sigma-\theta)}{D}+
\frac{g}{f^2}<1.
```

Across all twelve cases, the largest of the four one-point endpoint values is below $0.996$, and the largest two-point value is below $0.997$. With the same parameters, replacing $`2M_2(\sigma-\theta)`$ by $`2M_2\sigma`$ makes the displayed bound exceed one in every case. [Endpoint calculations](audit/Endpoints.lean) check both expressions. The [rational check](verify.py) reduces each logarithm to arguments in $[1,2]$ by dividing out powers of two. It bounds $`\log x`$ with $`2\sum_{j=0}^{63}t^{2j+1}/(2j+1)`$ for $t=(x-1)/(x+1)$ and a tail of at most $2t^{129}/(129(1-t^2))$. The [Lean calculations](Cutoff298/CaseANumeric.lean) use the first 20 terms of the exponential series and prove the inequalities directly.

A nonadjacent pair as prescribed would therefore give an independent set of size $r+1$. Thus two deficient vertices in a primary row must be adjacent. Every missing pair in a primary row has a nondeficient endpoint. Charge it there. Each endpoint pays at most $`\rho F(x)`$, so $`W_0\le\rho\sum_x F(x)`$, contradicting Section 5.
