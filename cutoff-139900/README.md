# A cutoff of 139,900 for Erdős 617

Rob Sneiderman · 13 December 2026

For every integer $r \ge 139{,}900$, every coloring of the edges of the complete graph on $r^2+1$ vertices with $r$ available colors has a set of $r+1$ vertices that misses a color. Thus the least uniform cutoff in [101a](https://teorth.github.io/optimizationproblems/constants/101a.html) satisfies $R \le 139{,}900$. Whether $R=3$ remains open.

This extends [André Röhrig’s proof for 200,000](https://github.com/AndreRoehrig/optimization-constants-certificates/tree/08f9d3795bdcbfa2bdba6e7b618c4f0b4083fdf8/balanced-coloring-200000) from [PR #796](https://github.com/teorth/optimizationproblems/pull/796). I use his fractional matching, random selection of whole rows, joint Turán estimate and averaging of endpoint costs. His formalization in turn uses parts of my [2,980,000 proof](https://github.com/Robby955/erdos-617-fixed-cases/tree/e597e6c2629bf802cb0a46c18a84e8be3eb8ad7d/cutoff-2980000).

## Retesting a rank

The change is in [Section 3 of Röhrig’s argument](https://github.com/AndreRoehrig/optimization-constants-certificates/blob/08f9d3795bdcbfa2bdba6e7b618c4f0b4083fdf8/balanced-coloring-200000/README.md#3-choosing-rows-and-assigning-doubles). The pivot deficits are nonnegative and sum to less than one. A test asks for a set of $N$ pivots such that each outside deficit is at most $a$ and the outside sum is at most $A$.

Suppose some $n$ pivots leave an outside sum below $b$, with $n \le N$ and $b \le A$. Extend that set to size $N$. The $N$ largest deficits leave at most as much outside as this extension, so they meet the sum constraint. If the test fails, an outside deficit exceeds $a$. Every one of the $N$ largest deficits must then exceed $a$ as well.

We can keep those $N$ pivots and try again with an outside sum below $1-Na$, or take the extra pivot too and continue with $N+1$ pivots and an outside sum below $1-(N+1)a$. These are the two [exchange lemmas](RankRestart.lean). We also retain Röhrig’s update $b-(N+1-n)a$ when it gives a better bound.

For example, [tests 7 and 8](Selector.lean#L124-L133) both use $N=46$. Failure at $a=0.01046941$ lowers the outside bound from 0.53498665 to 0.51840714. Failure at $a=0.0107484$ lowers it again to 0.5055736. The same 46 deficits justify both bounds. We replace the old bound each time.

The [79 tests](cases.txt) use 27 distinct ranks. The [schedule](steps.txt) has 17 ordinary steps, 10 restarts and 52 retries. If all tests failed, [the last step](Selector.lean#L484-L492) would leave 75 selected pivots and an outside sum strictly below $0.01219999-2\cdot 0.00862786=-0.00505573$. This contradicts nonnegativity.

## Numerical choices

In the sparse-set estimate I choose the two allowances separately. For each of $Z=w$ and $Z=V$, with $e=1/139900$, I use bisection on a grid of spacing $10^{-12}$ near the smaller root of $2(p-e)(1-Z-p)=1.000024a$. The proof needs only $2(p-e)(1-Z-p)>a$. The [witnesses](witnesses.tsv) give the exact decimals, including all three load profiles for each test. The parameter search plays no role in the Lean proof.

## What Lean checks

[Challenge.lean](Challenge.lean) states the three targets in the namespace `Balanced139900`. Comparator checks the proofs in the reconstructed `Bound.lean` against those statements.

- `missing` gives a set of $r+1$ vertices and a missing color for any finite vertex type of cardinality $r^2+1$. Edges are unordered pairs of distinct vertices. A coloring need not be surjective.
- `colors` numbers the vertices, represents edges by increasing pairs and bounds the number of distinct colors on the selected edges by $r-1$.
- `cutoff` proves that the least integer $R \ge 3$ for which this holds for every $r \ge R$ exists and satisfies $R \le 139{,}900$.

My [local Linux replay](replay.txt) used Lean 4.36.0 and a pinned mathlib cache. All project modules were built from source. Lean paranoid, Lean4Lean, Nanoda, con-leche, con-ron and the default Lean kernel accepted the solution. Each theorem reported only `propext`, `Classical.choice` and `Quot.sound`. The three `sorry` warnings come from the target statements in Challenge.lean. The solution never imports that file.

## Replay

From this directory in the repository or the release archive, use Python 3.11 or newer and a Linux installation of Lean 4.36.0 with bubblewrap and unprivileged user namespaces enabled.

```sh
python3 -IBS prepare.py
python3 -IBS check.py
cd lean
sha256sum -c ../sources.sha256
lake exe cache get Mathlib.Tactic Mathlib.Analysis.Complex.ExponentialBounds Mathlib.Analysis.SpecialFunctions.Log.Deriv Mathlib.Combinatorics.SimpleGraph.Clique Mathlib.Combinatorics.SimpleGraph.DegreeSum Mathlib.Data.Sym.Sym2
lake comparator --paranoid
```

[prepare.py](prepare.py) downloads Röhrig’s commit `08f9d3795bdcbfa2bdba6e7b618c4f0b4083fdf8`, checks the [31 input hashes](dependency.sha256) and runs his preparation script on 26 hash-checked files from the earlier proof. For offline preparation, pass `--roe` followed by the path to a local copy of his `balanced-coloring-200000` directory. The repository supplies the 26 files under `cutoff-2980000/Cutoff298`. The archive includes them under `inputs`.

The script specializes the cutoff and namespace, uses Röhrig’s first table as a template for the 79 sets of witnesses, and installs the new selector and rank lemmas. It checks all 137 project files against [the manifest from the replay](sources.sha256). The output directory `lean` must be absent when preparation starts.

[check.py](check.py) gives a separate rational check of the rank updates, profiles and endpoint inequalities. Lean checks the obligations in the tables themselves and uses no Python result as a premise.

I used OpenAI Codex for the argument, Lean formalization, checks and writing.
