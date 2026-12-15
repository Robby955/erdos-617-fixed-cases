# A uniform cutoff of 9,825 for the Erdős–Gyárfás balanced colouring conjecture

For every integer $r\ge9{,}825$, colour the edges of $K_{r^2+1}$ from a palette of $r$ colours. Some $r+1$ vertices span edges of at most $r-1$ colours. Unused colours are allowed. This proves $R\le9{,}825$ for the least uniform threshold of 101a. Compared with [wanli1145’s 12,500 bound](https://github.com/teorth/optimizationproblems/pull/851), this covers another 2,675 values of $r$. The conjecture asks for $R=3$.

This account follows the reconstructed sources. `lean/Bound.lean` proves the claim on unordered edges, counts colours on increasing pairs and bounds the least threshold. `lean/Result.lean` permits arbitrary values on loops, which the conclusion ignores.

The argument uses Jack Larmer’s pivot method, the row counting argument of Cinna Davis and OpenAI GPT-6.3 Astra, André Röhrig’s fractional matching method and Rob Sneiderman’s two-row exchange and rank tests at 20,000. It retains [wanli1145’s](https://github.com/wanli1145/erdos-617-cutoff-17000/tree/a25bdef7621d8f5017abedc499c74dc741a4c023) cap on weighted loads, signed cross-edge estimate, refinements for one and two prescribed vertices, and integer certificate method at 17,000. Starting from [the 13,500 proof](https://github.com/Robby955/erdos-617-fixed-cases/tree/19ce5d361a30b1a718a563b1630e0bcb6d7d6087/cutoff-13500), we change the estimate for the cost of a partition. The key step evaluates the same fractional assignment at two scales. Together the two inequalities control how much of the cost can come from pairs in different rows.

## From pivots to rows

Suppose the conclusion fails. Each colour graph has independence number at most $r$. The pivot argument gives a monochromatic set of $r$ vertices. Every outside vertex must see each of the other $r-1$ colours on its edges to the pivots. For each such colour call a vertex seeing it twice a double. Each outside vertex is a double for at most one colour, so averaging gives a colour graph $G$ with at most $r$ doubles (`lean/Cutoff298/Supports.lean`).

Put $\rho=1/r\le\varepsilon=1/9825$ and $\mu(S)=\rho |S|$. The singleton row $C_i$ contains pivot $i$ and the outside vertices adjacent in $G$ to just that pivot. It is a clique, since two nonadjacent members could replace $i$ in the independent set of pivots. Each deficit $d_i=1-\mu(C_i)$ is nonnegative and their sum is less than one. Also each set $S$ contains at least $(r-1)(|S|-r)$ unordered nonedges of $G$, by applying the independence bound to each other colour.

`lean/New617/StrongPair.lean` uses 52 integer intervals to find two rows with combined deficit above $0.1629$. The integer proof works on a grid of 9,750 units and gives the stronger lower bound $1589/9750$. Since $r\ge9825>9750$, rounding a vertex up costs at most one grid unit. Also $9750^2<9676\cdot 9825$, which pays for the extra vertex in the product inequality. A rank test seeks $N$ exceptional rows leaving individual deficits at most $a$ and total deficit at most $A$. When the total bound is available, failure on the $N$ largest deficits gives $N+1$ deficits above $a$. Keeping the original pair and taking $m-2$ additional rows from these leaves less than

$$
0.8371-(m-2)a,\qquad 2\le m\le N+1.
$$

Each retry starts afresh from the pair. The first 65 of the 99 tests in `lean/New617/Selector.lean` use $N=18$, and the remaining 34 use $N=17$. The transition at test 65 takes $m=17$, so the next test can use the smaller rank. If the last test also failed, taking $m=18$ would leave a sum of nonnegative deficits strictly below $0.8371-16(0.0526972717)=-0.0060563472$.

A double is internal to the exceptional set if both its pivot neighbours belong to it. Add a pivot whenever the mass of newly internal doubles would exceed the current limit. Each added mass is counted once. Across the tests, 803 intervals in the size of this set certify that continuing to the end would require mass at least $1.0005771631$. Doubles have mass at most one. Thus growth stops, leaving $k$ exceptional indices and $r-k$ light rows (`lean/New617/Rank.lean`).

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

## Two bounds on the loads

Let $w_i\le m$ be the mass of the residual pool for light pivot $i$, which includes every neighbour still outside the enlarged light rows. Here $m$ is a mass bound. Use the coarse load $q_i=L\max(hd_i+B w_i,bw_i)$, where $L=4$ and $B,b$ are now scalar coefficients. Set $Q=\sum_i q_i d_i/a$. For $\tau,\delta\ge0$ require

$$
Lbm\tau\le a(c+\delta),\quad Lh(1+\tau)\le c+\delta,\quad
LB(1+\tau)\le c,\quad Lb\le c.
$$

In the first branch use $d_i\le a$, and in the second use $w_i\le m$. Both give

$$
q_i(1+\tau d_i/a)\le(c+\delta)d_i+cw_i.
$$

Summing with the mass budget gives $k+\sum_i q_i\le T(z)+\delta A-\tau Q$, where $T$ is affine and $z$ bounds the excess of the remaining mass over $k$. Large weighted load now lowers the allowable total. For negative excess $z$, the bound $Q\le L(R_0+Bz)$ uses the certified intercept $R_0$ only if the mass estimate justifies it at both deficit endpoints $0,A$. Otherwise we use $Q\le LR_0$. Convexity reduces the resulting quadratic estimate to five evaluations (`lean/New617/Base.lean` and `lean/New617/Loads.lean`).

## Two prices for one partition

Let $Y$ be the set left after filling the light rows. For $x,y\in Y$ take the cost $c(x,y)$ of two simultaneous requests, counting contacts between a proposed replacement and the other request, and contacts between the replacements. This is the symmetric cost defined in `lean/New617/Pivots.lean`. Write

$$
P_Y=\frac{\rho^2}{2}\sum_{x,y\in Y}c(x,y),\qquad
\Phi(Y)=2\mu(Y)-\rho^2\#\{(x,y)\in Y^2:x=y\text{ or }xy\in E(G)\}.
$$

For the same assignment of requests, the moment estimate gives

$$
4P_Y\le U_0+\frac{\Phi(Y)-k}{2},\qquad
3P_Y\le 0.84U_0+\frac{\Phi(Y)-k}{2},
$$

with $0<U_0\le0.038$. To obtain the second inequality multiply the loads by $3/4$. The bound on $k$ plus total load then becomes three quarters of the old bound plus $K/4$, where $K$ bounds $k$. The deficit-weighted sum scales by $3/4$ as well. The same moment lemma applies at scale three. The certificate checks five further endpoint inequalities for the smaller allowance (see `auxiliaryMoment` in `lean/New617/Base.lean`).

The first price gives a partition into $k$ heavy rows. Its cost $M$ is $\rho^2$ times the number of unordered nonedges within rows. The new partition estimate allows $M\le1.38U_0$ after reinsertion (see `lean/Cutoff298/CaseAReinsert.lean`). Minimize $M$ over partitions. Moving one vertex cannot decrease it. We now improve the bound on this minimum using both prices.

Set the cost of an edge to one and that of a nonedge to $\min(1,c(x,y))$. Let $I,O$ count the resulting nonedge costs within and across heavy rows respectively, and let $Z$ count all costs across heavy rows, in the same unordered units as $M$. Comparing with $\Phi(Y)$ gives

$$
4I+3O+Z\le M+U_0,\qquad
3I+2O+Z\le M+0.84U_0.
$$

In particular $Z\le M+0.84U_0$. The second inequality is especially useful when much of the total cost lies between rows.

## A cubic weight on the endpoints

Suppose each heavy row has mass in $[q,C]$ and $Z\le z^2$. Here $q$ is a lower bound for the row masses. For a vertex $x$ let $u_x$ be its total modified cost to other rows, scaled by $\rho$, divided by $q$ and capped at one. Write $A_x$ for the mass of its nonneighbours in its own row and $w_x$ for the sum of its capped nonedge costs over all heavy rows, scaled by $\rho$. The extension tests for one and two points in `lean/New617/Extension.lean` give

$$
A_x^2\le Z+w_x A_x,\qquad
1-Z/q^2\le h+u_x+u_y
$$

where the second inequality applies to a missing pair in a single row and $h$ is its capped cost. If $\tau\le1$ and $C\le\tau(C+z)$, the first inequality implies $A_x\le z+\tau w_x$.

The proof in `lean/New617/Multi.lean` chooses $g(u)=u(a_0-b_0u)$ and $f(u)=u g(u)$ with $a_0\ge b_0\ge0$. Put $F=f(u)+f(v)$ and $B=z(g(u)+g(v))/q$. The scalar bounds on $[0,1]^2$ are

$$
\begin{aligned}
 B&\le e+\ell uv,\\
 B+\tau F&\le e+3t+2t_3+\ell uv,\\
 1+\tau h F&\le F+(4t+3t_3)h+\ell uv
     &&\text{if }1-z^2/q^2\le h+u+v.
\end{aligned}
$$

Use the first two on cross pairs and the third on internal missing pairs. The terms involving $F$ from the internal missing pairs sum to $\rho\sum_x f(u_x)A_x$. The bound on $A_x$ pays for this with the terms involving $B$ and $\tau F$ on the other side, since $q u_x$ is at most the scaled cost to other rows. Also $\rho\sum_x u_x\le2Z/q$. The two price inequalities then give

$$
M\le t(M+U_0-Z)+t_3(M+0.84U_0-Z)+eZ+2\ell Z^2/q^2.
$$

For fixed $s=u+v$ the scalar bounds are affine in $uv$ and $h$ separately. Test $uv$ at $\max(0,s-1)$ and $s^2/4$, and $h$ at its endpoints. After substitution the degree in $s$ is at most four. The source proves nonnegativity by polynomial identities with nonnegative Bernstein coefficients on subintervals.

Three intervals for $Z/U_0$ with $(q,C)=(0.915,1.053)$ give $M\le0.82U_0$. This improves the row bounds to $(0.945,1.032)$. Nine more intervals then give $M\le0.54U_0$. The remaining extension tests use the certified upper bound $U\ge0.54U_0$ (see `lean/New617/Refined.lean`).

## Choosing the prefix estimate after prescribing vertices

To try extending a prescribed independent set of $j=1$ or $2$ vertices, block at most mass $v=j\lambda$ of the candidate replacements in each ordinary light row. The fractional matching proof processes requests in order of increasing option mass. A prefix up to mass $z$ retains at least $z-v$ options in its last list if $z\ge v$. For shorter lists we can use the prefix ending at $v$.

For each $v$, choose a slope $s\ge0$ and put

$$
p_z=p-s(V-z),\qquad e_z=1-z-p_z,\qquad f_z=(z+p_z)/e_z.
$$

On $[v,V]$ we need $e_z>0$ and $a<2(p_z-\varepsilon)e_z$. The latter right side is concave, so both tests reduce to the endpoints. The prefix bound in `lean/Cutoff298/Fill.lean` gives $T+c_i\le d_i f_z$, where $T$ is prefix mass and $c_i=\max(0,\mu(B_i)-1)\le(P-1)d_i$.

The load at this scale is at least $hd_i+Bw_i$. Its $Bw_i$ term helps even when the prefix is small. For the allowance $D$ and total deficit budget $A$, require $f_v\le D/A$ and

$$
1+s\le e_v\big((h+B(1-P))e_z+B(z+p_z)\big).
$$

The last right side is affine, so again it suffices to test the endpoints. Since $f_z-f_v=(1+s)(z-v)/(e_v e_z)$, this gives

$$
f_z\le D/A + \big(h+B(f_z-P+1)\big)(z-v).
$$

Write $l=z-v$. If $Bl\ge1$, then $Bw_i l\ge T$. Otherwise use $T\le w_i$ and $c_i\le(P-1)d_i$ to obtain

$$
T+c_i\le (1-Bl)d_i f_z + Bl(w_i+c_i)
\le d_i D/A+(hd_i+Bw_i)l.
$$

This is the estimate used in `lean/New617/Loads.lean`. The scale with no prescribed vertices keeps its own prefix test.

## Prefixes beyond the filling threshold

The prefix estimate for $z\le V$ uses the choice of vertices assigned to the light row. A different count applies when the last list has mass $z\ge V$. Previously it sufficed to require $b(V-v)\ge1$ and use the load bound $bw_i$ for every such prefix. This can be wasteful near $V$, where there may be few requests in the prefix.

Let $T$ be the prefix mass and $H=1-m/2-\varepsilon$. Each request in the prefix misses at most mass $z$ of the original clique. None belongs to that clique, since each has a nonempty option list. Applying the nonedge bound to the clique together with the prefix gives

$$
T(H-z)\le (1-\rho)d_i\le d_i.
$$

Indeed the normalized credit $H-z$ meets the per-vertex bound because $T\le m$ and $\rho\le\varepsilon$. Put $\alpha=\max(0,D/A-P+1)$. The available allowance is at least $\alpha d_i$, including at the scales with $D=0$. For $z\ge V$ define

$$
Q(z)=\big(h(z-v)+\alpha\big)(H-z)+B(z-v).
$$

When $Q(z)\ge1$, multiplying by $T$ and using $T\le w_i$ gives

$$
T\le\alpha d_i+(hd_i+Bw_i)(z-v).
$$

This pays for the prefix. At $z\ge v+1/b$ the bound $bw_i$ suffices on its own. Between $V$ and $v+1/b$, $Q$ is a concave quadratic, so one need only check its endpoints. The certificate also checks $v+1/b\le H$ in this branch. The argument is in `Fits.large_or_high`, `prefix_floor` and `prefix_large` in `lean/New617/Loads.lean`.

## Bounding discarded mass two ways

Let $D_0=\sum_i d_i$, let $d$ be the mass outside the light rows minus $k$, and put $b=\max(0,-d)$. Write $L_0$ for mass discarded by fractional matching. Here $D\ge(P-1)A$, so the full $c_i$ can be deducted from the allowance on each row. Since $\sum_i c_i\ge b$, summing yields $L_0+b\le D_0D/A$.

Each request loses at most its own mass, so we also have $L_0\le\sum_i w_i$. The frame bounds $D_0+\sum_i w_i$ by $1-\mathrm{paid}+d$, where $\mathrm{paid}$ is the interval’s guaranteed mass of internal doubles. Thus $L_0+b\le1-\mathrm{paid}+x-D_0$ because $d+b=\max(d,0)\le x$. Multiplying the first bound by $A$ and the second by $D$ cancels $D_0$. Using $D_0\le A$ as well gives

$$
L_0+b\le\min\left(D,\frac{(1-\mathrm{paid}+x)D}{A+D}\right).
$$

`lean/New617/Route.lean` proves this inequality. `lean/New617/Sampling.lean` uses it for the mass remaining in one list or a disjoint pair of lists. The original $D$ still controls the row allowances. Only the loss in the extension tests changes.

## One prescribed vertex and two heavy rows

Consider a prescribed vertex $x$ in a light row, with mass $z\ge\sigma$ of nonneighbours in that row. We are in the case where its total credit is less than $z$. If $L$ is its total light-row credit, put $t=\max(\sigma,z-L)$. The heavy rows together have at most $t$ credit available from $x$.

Let $n_j$ be the mass of neighbours of $x$ in heavy row $H_j$ and $\delta_j$ its discount. The credit to that row is $n_j-\delta_j$ when this difference reaches $\sigma$, and zero otherwise. Thus $n_j-\delta_j\le t$. For two distinct heavy rows there is a better joint estimate,

$$
(n_j-\delta_j)+(n_k-\delta_k)\le t+\sigma.
$$

If one difference is below $\sigma$, apply the individual bound to the other. Otherwise their sum is itself bounded by the total heavy credit. In either case, using $\delta_j\le\mu(H_j)-1+\gamma-\eta+b$ with $b=\max(0,-d)\le\eta$ as above, the sum of the two available list masses is at least

$$
(1-\gamma-t+\eta-b)+(1-\gamma-\sigma).
$$

This makes the second term independent of $t$. The proof in `lean/New617/Single.lean` uses that bound at both ends of the interpolation in `lean/New617/Tests.lean`. The one-list estimate still uses $t$ and the matching loss is charged once on the two disjoint lists.

## Final count

Write $F(v)$ for a vertex’s total arrival credit. A vertex whose credit covers the mass of its nonneighbours in the row pays for all those nonedges. Otherwise the single-vertex test bounds the mass of its nonneighbours in the row by $\sigma$, so it can pay a fraction $F(v)/\sigma$ of each. When both endpoints use fractions, the pair test gives $F(u)+F(v)\ge\sigma$. Hence the within-row nonedge count, scaled by $\rho^2$, is at most $\rho\sum_v F(v)$. Applying the nonedge bound to each row enlarged by its arrivals gives a lower bound larger by $(1-\rho)\rho$, since the rows partition mass $r+\rho$. This contradiction completes the proof (`lean/New617/Close.lean` and `lean/Cutoff298/FinishSum.lean`).
