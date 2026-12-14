# A cutoff of 26,500 for Erdős 617

Rob Sneiderman · 14 December 2026

For every integer $r \ge 26{,}500$, every coloring of the edges of the complete graph on $r^2+1$ vertices with $r$ available colors has a set of $r+1$ vertices whose edges use at most $r-1$ colors. This gives $R \le 26{,}500$ for [101a](https://github.com/teorth/optimizationproblems/blob/13dfdb3d5e41a6bed93a5b9e4d79acd103a08c03/constants/101a.md). The conjecture asks for $R=3$.

## Argument

This extends [André Röhrig’s proof for 200,000](https://github.com/AndreRoehrig/optimization-constants-certificates/tree/08f9d3795bdcbfa2bdba6e7b618c4f0b4083fdf8/balanced-coloring-200000) and [my 139,900 bound](https://github.com/Robby955/erdos-617-fixed-cases/releases/tag/cutoff-139900). I use Röhrig’s fractional matching, joint Turán estimate and averaging over endpoints. His proof builds on the earlier [2,980,000 argument](https://github.com/Robby955/erdos-617-fixed-cases/tree/e597e6c2629bf802cb0a46c18a84e8be3eb8ad7d/cutoff-2980000).

The [argument](Argument.md) explains how to reduce the bound on missing pairs in a partition in two steps, first to 58% and then to 55% of the starting estimate. The sparse-set estimate also pays less for short prefixes. The [34 rank tests](cases.txt) use [427 intervals](profiles.txt). If all tests failed, 26 pivot deficits would each exceed $0.0384707692$. Their sum would exceed $1.0002399992$, contradicting the total deficit bound of one.

## Scope of the Lean check

The three [comparison statements](Challenge.lean) use the namespace `Balanced26500`. Comparator checks the solutions in `lean/Bound.lean`.

- `missing` gives a missing color for an arbitrary finite vertex type of the required cardinality. Edges are unordered pairs of distinct vertices.
- `colors` uses increasing pairs on numbered vertices and bounds the number of colors on the chosen set. The coloring need not be surjective.
- `cutoff` proves the existence of a least integer $m \ge 3$ for which the property holds for every $r \ge m$, and bounds that integer by 26,500.

I ran [Comparator on Linux](replay.txt) with Lean 4.36.0 and a pinned mathlib cache. The project was built from source. Lean paranoid, Lean4Lean, Nanoda, con-leche, con-ron and Lean default accepted the solution. Each theorem reported only `propext`, `Classical.choice` and `Quot.sound`. The three `sorry` warnings come from the statements in Challenge.lean, which the solution does not import. [Match.lean](Match.lean) separately checks the result against a restatement of 101a.

## Reproduction

Use a fresh copy of this directory in the repository or the extracted release. The preparation and arithmetic checks need Python 3.11 or newer and Git. Run the kernel checks on Linux with Lean 4.36.0, Comparator, bubblewrap and unprivileged user namespaces.

```sh
python3 -IBS prepare.py
python3 -IBS check_tables.py 26500
python3 -IBS check_scalar.py lean/New617/Shrink.lean
python3 -IBS audit.py 26500
cd lean
sha256sum -c ../sources.sha256
lake exe cache get Mathlib.Tactic Mathlib.Analysis.Complex.ExponentialBounds Mathlib.Analysis.SpecialFunctions.Log.Deriv Mathlib.Combinatorics.SimpleGraph.Clique Mathlib.Combinatorics.SimpleGraph.DegreeSum Mathlib.Data.Sym.Sym2
lake comparator --paranoid
lake build +Bound
lake env lean ../Match.lean
```

[prepare.py](prepare.py) downloads Röhrig’s pinned commit and verifies [30 hashes](dependency.sha256) before running his preparation script with 26 checked inputs from the earlier proof. The release includes those inputs. For offline preparation use `--roe` followed by the path to his `balanced-coloring-200000` directory.

The script applies [the changes to the existing files](extension.patch), adds [the new lemmas](New617), and [generates the tables and selector](generate.py). It compares all 100 project files with the [Linux source hashes](sources.sha256). The arithmetic scripts use rational numbers to check the parameters. Lean proves the numerical inequalities used in the theorem without assuming the scripts are correct.

I used OpenAI Codex for the argument, parameter search, Lean formalization, checks and writing.
