# The Erdős–Gyárfás balanced-coloring conjecture

## A cutoff of 1,760 · 15 December 2026

For every integer $r \ge 1{,}760$, every colouring of the edges of $K_{r^2+1}$ with $r$ available colours has $r+1$ vertices whose edges miss a colour. This adapts [Robert F. Tilley Jr.’s proof and Lean sources for 1,900](https://doi.org/10.5281/zenodo.25251931). The proof excludes a receiving row from the pool of senders and bounds two error terms at the same endpoint.

[Argument](cutoff-1760/Argument.md) · [Lean statement](cutoff-1760/proof/Statement.lean) · [Replay instructions](cutoff-1760/README.md) · [Attribution](cutoff-1760/NOTICE.md)

## A cutoff of 9,825 · 15 December 2026

For every integer $r\ge9{,}825$, every colouring of the edges of $K_{r^2+1}$ with $r$ available colours has $r+1$ vertices whose edges miss a colour. Evaluating the same fractional assignment at two scales sharpens the partition estimate in the 13,500 proof.

[Argument](cutoff-9825/Argument.md) · [Lean statements](cutoff-9825/Challenge.lean) · [Replay instructions](cutoff-9825/README.md)

## A cutoff of 13,500 · 15 December 2026

For every integer $r \ge 13{,}500$, any colouring of the edges of $K_{r^2+1}$ with $r$ available colours has $r+1$ vertices whose edges miss a colour. This extends [wanli1145’s proof for 17,000](https://github.com/wanli1145/erdos-617-cutoff-17000/tree/a25bdef7621d8f5017abedc499c74dc741a4c023). The two main changes are a sharper count of arrivals at light rows and a joint bound on two sums of loads.

[Argument](cutoff-13500/Argument.md) · [Lean statements](cutoff-13500/Challenge.lean) · [Replay instructions](cutoff-13500/README.md)

## A cutoff of 20,000 · 14 December 2026

The conjectured conclusion holds for every integer $r \ge 20{,}000$. Two pivot rows must account for more than $4/25$ of a unit of normalized deficit, leaving less than $0.84$ for the remaining rows. This improves the 26,500 bound below.

[Argument](cutoff-20000/Argument.md) · [Lean statements](cutoff-20000/Challenge.lean) · [Replay instructions](cutoff-20000/README.md)

## A cutoff of 26,500 · 14 December 2026

For every integer $r \ge 26{,}500$, every coloring of the edges of the complete graph on $r^2+1$ vertices with $r$ available colors has $r+1$ vertices that miss a color. This improves the 139,900 bound by sharpening the estimate for missing pairs inside the parts of a partition and making the sparse-set allowance depend on the prefix length.

[Argument](cutoff-26500/Argument.md) · [Lean statements](cutoff-26500/Challenge.lean) · [Replay instructions](cutoff-26500/README.md)

## A cutoff of 139,900 · 13 December 2026

For every $r \ge 139{,}900$, every coloring of the edges of the complete graph on $r^2+1$ vertices with $r$ available colors has $r+1$ vertices that miss a color. This extends [André Röhrig’s proof for 200,000](https://github.com/AndreRoehrig/optimization-constants-certificates/tree/08f9d3795bdcbfa2bdba6e7b618c4f0b4083fdf8/balanced-coloring-200000). A failed test now lets us try the same number of pivots again with a smaller bound on the remaining deficit.

[Argument and replay instructions](cutoff-139900/README.md) · [Lean statements](cutoff-139900/Challenge.lean) · [Rank lemmas](cutoff-139900/RankRestart.lean)

## A cutoff of 2,980,000 · 13 December 2026

For every integer $r \ge 2{,}980{,}000$, every coloring of the edges of $`K_{r^2+1}`$ from a palette of $r$ colors has $r+1$ vertices whose edges use at most $r-1$ colors. This lowers the [previous upper bound](cutoff25/PROOF.md) from 25,000,000. The conjecture asks whether the same holds for every $r \ge 3$.

The earlier proof used a single threshold for the pivot rows. The new proof uses twelve tests at nine thresholds. Each failed test limits how much deficit can remain in the light rows.

[Written proof](cutoff-2980000/PROOF.md) · [Lean statements](cutoff-2980000/Solution.lean) · [Replay instructions](cutoff-2980000/README.md)

## November manuscript

**Robert Sneiderman and OpenAI GPT-6.2 Astra** · 27 November 2026

Erdős and Gyárfás asked whether every edge coloring of $K_{r^2+1}$ with $r$ colors contains $r+1$ vertices missing a color. The manuscript proves this for every $r\ge 2^{143}$ and separately at twelve colors. Appendix J derives the cutoff by counting the edges at the vertices removed in a third pruning pass. [Cutoff argument](cutoff/proof/third-pruning.md) · [Original conjecture](https://www.renyi.hu/~gyarfas/Cikkek/92_splitandbalanced.pdf)

**[Research site](https://erdos617.com)** · **[Versioned release](https://github.com/Robby955/erdos-617-fixed-cases/releases/tag/cutoff-2026-11-27)** · **[Two-page overview](cutoff/overview.pdf)** · **[Full paper](cutoff/paper.pdf)** · **[Proof sources and verification guide](cutoff/README.md)**

The Lean proof starts with an arbitrary coloring at the improved cutoff and produces the missing-color witness. It also proves that only finitely many orders can be counterexamples. [Theorem in Lean](cutoff/proof/ThirdPruningCutoff.lean) · [Proof and independent-kernel replay instructions](cutoff/proof/third-pruning.md)

## Research update · 28 November 2026

An internal audit found no gap in the working proof for eighteen colors. It starts from an arbitrary coloring of the complete graph on 325 vertices and rules out the last three configurations by one edge each. All 24,282 integer certificates replayed, and a separately written enumeration accounted for every case they cover. Independent mathematical review and end-to-end Lean formalization are pending.

At twenty colors, deleting a vertex of degree 21 in the selected color and its neighbors from a particular 121-vertex configuration leaves 99 vertices with at most 1,065 edges of that color. The new lower bound on those same vertices is 1,066. This excludes the configuration and leaves the full twenty-color case open. The finite exclusions have exact integer certificates. The lemma bounding how many edges can enter one row was also checked by Lean, Lean4Lean and Nanoda.

## July fixed-case releases

Robert Sneiderman’s July papers cover $r=5,6,7,8,9$. [Release for five through eight](https://github.com/Robby955/erdos-617-fixed-cases/releases/tag/fixed-r5-r8-2026-07-20) · [Release for nine](https://github.com/Robby955/erdos-617-fixed-cases/releases/tag/fixed-r9-2026-07-21)

- **r = 5:** Every five-coloring of the edges of K₂₆ has six vertices
  whose induced K₆ omits at least one color. Equivalently,
  R(6; 5, 4) = 26.
  [PDF](r5/erdos-617-r5.pdf) | [TeX source](r5/main.tex)

- **r = 6:** Every six-coloring of the edges of K₃₇ has seven vertices
  whose induced K₇ omits at least one color.
  [PDF](r6/erdos-617-r6.pdf) | [TeX source](r6/main.tex)

- **r = 7:** Every seven-coloring of the edges of K₅₀ has eight vertices
  whose induced K₈ omits at least one color.

- **r = 8:** Every eight-coloring of the edges of K₆₅ has nine vertices
  whose induced K₉ omits at least one color.

[Combined r = 7, 8 PDF](r7-r8/erdos-617-r7-r8.pdf) |
[TeX source](r7-r8/main.tex) |
[Replay instructions](r7-r8/README.md)

- **r = 9:** Every nine-coloring of the edges of K₈₂ has ten vertices
  whose induced K₁₀ omits at least one color.

[r = 9 PDF](r9/erdos-617-r9.pdf) |
[TeX source](r9/main.tex) |
[Replay instructions](r9/README.md)

## Review of the July manuscripts

The manuscripts are preprints posted for independent checking. None has
completed external mathematical review. Submission to the proof-claim forum
on Erdős Problems does not certify correctness.

The r = 5, 6 arguments are non-computational. Small programs were used during
development, but their output is not a premise in either proof. The r = 7, 8,
9 arguments are computer-assisted. Their finite premises, semantic checkers,
manifests, replay commands, and proof artifacts are included under
[`r7-r8/`](r7-r8/) and [`r9/`](r9/).

## AI disclosure

Robert Sneiderman used OpenAI Codex for the December cutoff arguments, Lean formalization, checks and writing.

Robert Sneiderman directed the research. OpenAI GPT-6.2 Astra, an AI model used in Codex, contributed to the November proof search, drafting, exact checks and Lean proofs. Fable contributed fixed-row arguments and internal reviews. The July papers document their earlier model assistance separately. [Contribution statement](AI_DISCLOSURE.md)

## Corrections

Please open a GitHub issue identifying the exact page, lemma, and claimed gap.
Corrections and revised versions will be recorded in this repository.

## Consolidated draft, r = 5 to 9

`erdos-617-r5-r9-consolidated-DRAFT.pdf` combines the five fixed cases into
one manuscript. It is a DRAFT, not a submission and not a published paper.
It states no result that the four case papers in this repository do not
already state, and it has not been externally reviewed. The per-case papers
and their replay packages remain the authoritative artifacts.
