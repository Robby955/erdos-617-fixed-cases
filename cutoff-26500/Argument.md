# A uniform bound of 26,500 for Erdős 617

Rob Sneiderman

For every integer $r\ge 26{,}500$, every coloring of the edges of $K_{r^2+1}$ with $r$ available colors has $r+1$ vertices missing a color. Thus the least uniform threshold in [problem 101a](https://teorth.github.io/optimizationproblems/constants/101a.html) is at most $26{,}500$. The conjectured threshold of $3$ remains open.

The proof builds on [André Röhrig’s bound of 200,000](https://github.com/AndreRoehrig/optimization-constants-certificates/tree/08f9d3795bdcbfa2bdba6e7b618c4f0b4083fdf8/balanced-coloring-200000) and [my bound of 139,900](https://github.com/Robby955/erdos-617-fixed-cases/releases/tag/cutoff-139900). It retains Röhrig’s fractional matching, random selection of rows, joint Turán estimate and endpoint averaging. The main changes concern how to grow the set of heavy indices, how much a replacement costs and how to bound the missing pairs in a partition.

## Choosing the indices

Suppose the conclusion fails. The pivot reduction gives a color graph $G$ and an independent set of $r$ pivots. Every vertex has one or two pivots in its closed neighborhood. Call these its supports. Give each vertex mass $\rho=1/r$ and put $\varepsilon=1/26500$. The vertices supported only on $i$ form a clique $C_i$ of mass $1-a_i$. The vertices with two supports, called doubles, have total mass at most one. Counting all vertices gives

$$
a_i\ge0,\qquad \sum_i a_i=\operatorname{mass}(\text{doubles})-\rho<1.
$$

A rank test $(N,a,A)$ asks for $N$ heavy indices such that the remaining deficits are at most $a$ individually and at most $A$ in total. If the total bound is attainable, the $N$ largest deficits attain it. Adding indices to the heavy set preserves that bound. Failure then forces at least $N+1$ deficits above $a$. We can retry at rank $N$ with outside budget $1-Na$, or advance to $N+1$ with budget $1-(N+1)a$. Each update replaces the previous budget. The first test starts at rank $19$ with budget one.

For a successful test, grow the heavy set. When it has size $k$, the incoming mass at a light index counts doubles shared with the heavy set. On an integer interval $[n,K]$ stop if every incoming mass is at most $m$. Otherwise add an index exceeding $m$. This makes more than $m$ mass of doubles internal to the heavy set. Those doubles cannot be counted again. If earlier intervals guarantee internal mass $t$, the guarantee at $k$ is $t+m(k-n)$. Continuing past $K$ costs a further $m$, so the whole interval costs $m(K-n+1)$.

There are 34 rank tests with 427 intervals in all. The smallest total cost of traversing a test’s entire list of intervals is $1.0013664174$. Thus growth always stops. If every rank test failed, the last one would force 26 deficits above $0.0384707692$, giving

$$
\sum_i a_i>26\cdot0.0384707692=1.0002399992.
$$

This proves coverage. `Rank.lean`, `RankRestart.lean` and `Selector.lean` check the argument for arbitrary deficits satisfying the initial bounds.

## Replacement lists

Fill the light rows starting with $C_i$, assigning doubles with two light supports and some of the incoming doubles. Write $B_i$ for the filled rows and $Y$ for the vertices left over. Put $d=\operatorname{mass}(Y)-k$. A vertex in $Y$ adjacent to a light pivot $i$ needs a replacement for that pivot. Its list consists of its nonneighbors in $C_i$. Let $m_i\le m$ be the mass needing replacements at $i$. Counting doubles gives

$$
\sum_{i\ \mathrm{light}}(a_i+m_i)\le 1-t-m(k-n)+d.
$$

Thus bounds on $k+j+c\sum_i(a_i+m_i)$ reduce to the two endpoints in $k$.

Consider a nonempty prefix consisting of lists of mass at most $z$, with $w\le z\le V$. In `Fill.lean` its mass plus $(\operatorname{mass}(B_i)-1)_+$ is at most $a_i f(z)$, where

$$
p_z=p-\nu(V-z),\quad \nu\ge0,\qquad f(z)=\frac{z+p_z}{1-z-p_z}.
$$

The allowance can be smaller for short lists. The required inequality $a<2(p_z-\varepsilon)(1-z-p_z)$ holds throughout the interval by concavity and the endpoint tests. The denominator is positive since $V+p<1$.

Serving the shortest lists first, use column load

$$
L_i=\max(h a_i+B m_i,\ b m_i).
$$

For $0\le B\le b$ and $(b-B)m\le ha$ we have both $L_i\le h a_i+b m_i$ and $a_iL_i\le a(h a_i+B m_i)$. The latter improves the deficit-weighted sum. To serve a prefix with capacity $zL_i$, use its two bounds $m_i$ and $a_i f(z)$. It suffices that

$$
hz(1-z-p_z)\ge(z+p_z)(1-Bz).
$$

The difference is concave for $h\ge B$. When up to mass $v$ is blocked, allow a loss of $Da_i/A$ before subtracting the filled row’s excess. The conditions $D\ge Af(v)$ and $h(1-V-p)(1-v-p_v)\ge1+\nu$ suffice because

$$
f(z)-f(v)=\frac{(1+\nu)(z-v)}{(1-z-p_z)(1-v-p_v)}.
$$

For $z>V$ use $b(V-v)\ge1$. These are the prefix bounds in `Loads.lean`.

## A partition of the residual set

Write $\Phi(Y)$ for twice the mass of $Y$ minus the mass of ordered adjacent or equal pairs, and $\beta=\Phi(Y)-k$. Each unordered pair has mass $\rho^2$. The fractional replacement argument gives nonnegative pair costs $c$ such that

$$
|I|-\sum_{xy\in\binom{I}{2}}c(x,y)\le k
$$

for every independent $I\subseteq Y$. Indeed, restoring the light pivots would give $|I|+r-k$ vertices. Some choice has at most the expected number of conflicts, and removing one endpoint per conflict leaves an independent set.

For a scale $L$, insert the light cliques independently with probabilities $q_i=L\cdot L_i\le1$. The integer Turán estimates for the other colors, averaged over the choices, bound the expected mass of ordered edges between distinct selected cliques or between a selected clique and $Y$ by

$$
\beta+\left(d-\sum_i q_i a_i\right)^2+
\rho\left(\left(k+\sum_i q_i\right)^2-k\right).
$$

This is `Weighted.lean`. The two load bounds control the two squares separately. At scale $6.0157$, `Base.lean` first gives $-\eta\le d\le x\le0.043$, using the lower bound from the fill step. At scale $4.53$ the resulting unordered cost $\Omega=\rho^2\sum_{xy\in\binom{Y}{2}}c(x,y)$ satisfies

$$
4.53\Omega\le U_0+\beta/2,\qquad 0<U_0\le0.033.
$$

The partition lemma applies since $\Phi(Y)-2(4.53)\Omega\ge k-2U_0$. It successively takes closed neighborhoods or sets aside a vertex with large penalty. For each vertex set aside it reserves $2.086\rho$ in ordered missing-pair mass. This suffices to reinsert the vertex into a part of mass at most $1.043$, which exists by averaging. The resulting $k$ parts have unordered internal missing-pair mass at most $U_0$.

## Improving the missing-pair bound

Minimize that mass over all $k$-part partitions and call the minimum $\mu$. The hereditary inequality for every vertex set $S$ is

$$
\operatorname{miss}(S)\ge(1-\rho)(\operatorname{mass}(S)-1),
$$

where $\operatorname{miss}$ counts unordered missing pairs by mass. Each part therefore has mass between $1-\eta-U_0/(1-\rho)$ and $1+U_0/(1-\rho)$. The tables ensure the common bounds $q=0.94$ and $C=1.035$.

Charge each edge one and each nonedge $\min(1,c(x,y))$. Let $Z$ be the total charge across parts, and $I,O$ the internal and external nonedge charges, all weighted by $\rho^2$. Comparing the potential with the cost bound gives

$$
4.53I+3.53O+Z\le\mu+U_0.
$$

For each vertex let $A_x$ be its missing mass in its own part, $w_x$ its incident nonedge charge and $v_x$ its cross-part charge divided by $q$ and capped at one. Incident charges use weight $\rho$. Every $k+1$ distinct vertices have total unweighted charge at least one by the independent-set bound. Hence

$$
A_x^2\le Z+w_xA_x,\qquad
1-Z/q^2\le \min(1,c(x,y))+v_x+v_y
$$

for each internal missing pair $xy$, with the first inequality valid for every $x$. For the first, prescribe $x$ and sample a nonneighbor in every part. Moving $x$ cannot improve the partition, so each list has mass at least $A_x$ when $A_x>0$. For the second, prescribe both endpoints and sample each other part.

Fix $0<h<z$ with $Z\le z^2$. In part $i$ let $u_i$ be its missing-pair mass, $s_i$ the mass with $A_x>h$ and $b_i=\rho\sum_{x\in i}(A_x-h)_+$. A missing pair counts twice in the sum over high vertices only when both endpoints are high. Thus

$$
b_i\le u_i+s_i^2/2-hs_i,\qquad b_i\le2u_i-hs_i.
$$

Take $0<E\le122.5h^2$ with $E\ge3.4\mu$. If $b_i>1.4u_i$, splitting at $s_i=\sqrt{2u_i}$ gives $b_i\le2u_i-h\sqrt{2u_i}$. The inequality $E(0.3y-h)\le0.49y^3$ follows for $y\ge0$ from $(y-5h)^2(y+10h)\ge0$. Setting $y=\sqrt{2u_i}$ gives $E(b_i-1.4u_i)\le b_i^2$, which also holds when $b_i\le1.4u_i$. Since $\sum_i b_i\le2\mu$, summing gives

$$
\left(\sum_i b_i\right)^2-\sum_i b_i^2\le(1.4\mu)^2.
$$

Only products from different parts remain. On a cross-part pair the sum of the two truncated values $\min(A_x,z)$ and $\min(A_y,z)$ is at most $z+h+(A_x-h)_+(A_y-h)_+/(z-h)$. Since each pair has charge at most one,

$$
\rho\sum_x\min(A_x,z)v_x
\le\frac1q\min\left(2zZ,(z+h)Z+\frac{(1.4\mu)^2}{2(z-h)}\right).
$$

Choose $\tau\le1$ with $C\le\tau(C+z)$. Then $A_x\le\min(A_x,z)+\tau w_x$. Summing the two-point estimate with the edge charges in `Charge.lean` gives

$$
(1-Z/q^2)\mu\le \rho\sum_x\min(A_x,z)v_x+t'(\mu+U_0-Z)+\kappa\mu+2\ell Z^2/q^2.
$$

The conditions in `Toll` include $0\le\ell\le\tau$, $3.53t'\ge2\tau-\ell$ and $(1+\tau-4.53t')_+^2\le4\tau\kappa$. `Shrink.lean` tests the two stages below by bounding squares by their chords and the mixed product by an affine upper bound on each rectangle in $(\mu/U_0,Z/U_0)$.

| Starting bound | $h$ | $E$ | Endpoints for $Z/U_0$ | Result |
|---|---:|---:|---|---|
| $\mu\le U_0$ | 0.0303 | 0.1122 | 0, 0.72, 1.01, 1.18, 1.37, 1.8, 2 | $\mu\le0.58U_0$ |
| $\mu\le0.58U_0$ | 0.0231 | 0.065076 | 0, 0.65, 0.94, 1.1, 1.28, 1.58 | $\mu\le0.55U_0$ |

With the improved bound, `Refined.lean` recomputes the part-size bounds and tests the same partition against the costs at scale $6.0157$ to bound $\beta$.

## Closing the count

The filled light rows and the $k$ parts of $Y$ form $r$ rows. An outside vertex earns credit for sufficiently many neighbors in a row. In a light row the credit is its contact mass in $C_i$ minus $\xi$ once that mass reaches $\lambda$. In a residual part of mass $1+z_i$ put

$$
s_i'=u_i-(1-\rho)z_i,\qquad
\gamma_i=z_i+\varepsilon+\frac{s_i'}{2\sigma-\varepsilon}.
$$

Here the credit is contact mass minus $\gamma_i$ once contact reaches $\sigma+\gamma_i$.

Write $\delta=\max(0,-d)\le\eta$. The positive excesses of the filled light rows sum to at least $\delta$. In both prescribed-vertex arguments the tables ensure each excess is at most its row’s loss allowance, so the total loss is at most $D-\delta$. For any subset of the residual rows, its total slack is at most both $U+(1-\rho)\delta$ and $U-(1-\rho)\sum z_i$, where $U$ is the certified upper bound on $\mu$ after refinement. Splitting at $\sum z_i=-\delta$ lets one or two rows share the same slack bound. The $\delta$ terms cancel against the saving in the replacement loss.

For a vertex $x$ write $F_x$ for its total credit and $M_x$ for its missing mass in its own row. Call $x$ deficient if $F_x<M_x$. Prescribing one vertex and seeking a representative of every row gives $M_x<\sigma$ for every deficient vertex. Prescribing a missing pair of deficient vertices in one row and seeking representatives of all other rows gives $F_x+F_y\ge\sigma$. In each case the opposite inequality would give an independent set of size $r+1$. The one-point estimates use both integer Turán bounds on $Y\cup C_i$ for a marked light clique (`Sharp.lean`). `Tests.lean` uses convexity of reciprocals between the one-point breakpoints and a separate two-point inequality. The largest ratios of the left to right sides in the tables are below $0.999801$ and $0.999802$ respectively.

Assign weight $F_x/\sigma$ to deficient vertices and one to the others. On each internal missing pair the two weights sum to at least one. At each vertex its weight times $M_x$ is at most $F_x$. Thus total internal missing-pair mass is at most $\rho\sum_x F_x$. But the hereditary inequality applied to each row enlarged by its credited outsiders gives a lower bound of

$$
\rho\sum_x F_x+(1-\rho)\rho,
$$

since the original rows partition mass $r+\rho$. This contradiction finishes the proof in `Close.lean` and `FinishSum.lean`. The three theorems in `Bound.lean` give the missing color, the equivalent palette bound on increasing pairs, and the bound on the least uniform threshold.
