# A deterministic pair-penalty lemma

This replaces the random-priority step in [Davis and Astra's partition argument](https://github.com/1337isnot1337/solved-conjectures/blob/600008a40f9d618cc0627f9271f0be5ce72ed2e6/research/bounty-continuation-2026-11-21/erdos617/penalized-partition.md). The Lean proof ends at [Model.penalized](Cutoff298/CaseAReinsert.lean).

Let $G$ be a finite simple graph on $Y$. Give each vertex mass $`0<\rho\le .001`$ and each unordered pair a symmetric nonnegative cost $`\omega_{xy}`$ with diagonal zero. Write $`\omega(I)`$ for the sum over unordered pairs in $I$, $`\Omega(I)=\rho^2\omega(I)`$, $`u(I)=\rho|I|`$, $W(I)$ for $`\rho^2`$ times the number of internal nonedges and $`\Phi(I)=2u(I)-u(I)^2+2W(I)`$.

Use one of the following choices of $`(A,B,\epsilon,t,s_0)`$ throughout. Here $A$ multiplies the ordered pair sum, so the main proof uses $P=2A$.

- Cases A–F use $`(5.5,4.4,.04,.95,.8)`$.
- Cases G–H use $`(5.7,4.4,.05,.949,.776)`$.
- Cases I–L use $`(6,4.5,.0625,.929,.75)`$.

**Lemma.** Suppose $`|I|-\omega(I)\le k`$ for every independent $I$. Then $`\Phi(Y)-4\Omega(Y)\le k`$. If $k$ is a positive integer, $`u(Y)\le k+.04`$ and $`\Phi(Y)-2A\Omega(Y)\ge k-\delta`$ with $`\delta\le \epsilon`$, there is a partition into $k$ nonempty parts with

```math
\sum_S\big[(1-u(S))^2+2W(S)\big]\le\delta .
```

## Residual problem

On the remaining set $U$ let $`h_x\ge0`$ and assume

```math
|I|-\omega(I)-\sum_{x\in I}h_x\le K
```

for every independent $`I\subseteq U`$. Write $`D_x=u(N[x]\cap U)`$, $`w_x=\rho\sum_{y\in U}\omega_{xy}`$, and

```math
P_{A,B}(U,h)=\Phi(U)-2A\Omega(U)-B\rho\sum_{x\in U}h_x .
```

Here $A$ is the coefficient on the **ordered** pair sum. Deleting a vertex $x$ increases $P$ by $`\rho(2D_x-2-\rho+2Aw_x+Bh_x)`$ and preserves the cap $K$.

Alternatively take $v$ minimizing $`2D_x+Aw_x+Bh_x`$, put $`S=N[v]\cap U`$, $s=u(S)$, $`U'=U\setminus S`$, and $`h'_y=h_y+\omega_{vy}`$. The new cap is $`K-1+h_v`$ by adjoining $v$ to each residual independent set. Put $`w'_v=\rho\sum_{y\in U'}\omega_{vy}`$, and $`B(S)=(1-s)^2+2W(S)`$. Then

```math
P_{A,B}(U,h)-P_{A,B}(U',h')
\le 1-B(S)+(B-A\rho)w'_v-Asw_v-Bsh_v.
```

Indeed the difference of the $`\Phi`$ terms is $`2s+s^2-2W(S)-2\rho\sum_{x\in S}D_x`$. In the decrease of $`2\Omega`$ count $`\rho\sum_{x\in S}w_x`$ **and** the reverse incidences from $U'$ to $v$, of mass $`\rho w'_v`$. The vertex penalties decrease by $`\rho\sum_{x\in S}h_x-w'_v`$. Apply minimality on $S$.

## The cap implies a potential bound

Induct on $`|U|`$ to show $`P_{2,2}\le K`$. The empty case follows from the cap on the empty set. Choose the minimizing $v$ for $(2,2)$. If deleting it increases the potential or leaves it unchanged, use induction. Otherwise $`2w_v+h_v\le1-s+\rho/2`$. Use the neighborhood step. Since $`s\ge\rho`$ and $`w'_v\le w_v`$,

```math
(2-2\rho)w'_v-2sw_v-2sh_v+h_v
\le(1-s-\rho)(2w_v+h_v)\le(1-s)^2.
```

The last inequality is immediate if the first factor is negative. Otherwise use the preceding bound on $`2w_v+h_v`$. The decrease is at most $`1-h_v`$, as needed. Initially $h=0$, which proves the first conclusion.

## Extracting the parts

Write $`P=P_{A,B}`$. Keep a remaining part count $l$ and a nonnegative accumulated cost $b$ with $K=l+b$ and

```math
l+2b-\epsilon\le P\le P_{2,2}\le l+b.
```

Initially $l=k,b=0$. In particular $`b\le\epsilon`$. If $U$ is empty then $l=0$. Otherwise take a minimizing vertex $v$ as above. When $`2w_v+h_v\ge t`$, discard $v$ for later. This increases $P$ by at least $`\rho(Bt-2-\rho)\ge2.17\rho`$ since $`A\ge B`$. If $l=0$, the singleton cap gives $`h_v\ge1-b\ge1-\epsilon>t`$, so this case applies.

Otherwise use the neighborhood step. Replacing the residual potential by $`P_{2,2}(U',h')`$ recovers at least $`(B-2)w'_v`$ from the vertex penalties. Using the new cap and the invariant gives

```math
(1-s)^2\le\epsilon+(2-As)w_v+(1-Bs)h_v.
```

For $`s\le2/A`$ the right side is at most $`\epsilon+t(1-As/2)`$, strictly too small since $`\epsilon+t<1`$ and $`tA/2\ge2`$. For larger $s$ the coefficients are nonpositive, so $`s\ge1-\sqrt{\epsilon}\ge s_0`$. Now $`As_0\ge B`$ and $`Bs_0\ge2`$. The original neighborhood estimate gives

```math
P(U,h)-P(U',h')\le 1-B(S)-2h_v.
```

Record $S$ and replace $(l,b)$ by $`(l-1,b+h_v)`$. This preserves the invariant and decreases the slack $l+b-P$ by at least $B(S)$. The slack starts at most $`\delta`$ and stays nonnegative. Hence the recorded parts plus $`2.17\rho`$ per discarded vertex cost at most $`\delta`$.

Reinsert each discarded vertex into a currently smallest part. Its mass $s$ before insertion is at most $`(k+.04)/k\le1.04`$. Even if every new pair is missing, the cost increases by at most $`\rho(4s-2+\rho)\le2.161\rho`$. The available credit suffices.
