# A uniform cutoff of 13,500

Rob Sneiderman · 15 December 2026

The [argument](Argument.md) proves the Erdős–Gyárfás balanced colouring conjecture for every integer $r\ge13{,}500$. This gives an upper bound on the least uniform threshold. It leaves the value of that threshold open.

I started with [wanli1145’s proof for 17,000](https://github.com/wanli1145/erdos-617-cutoff-17000/tree/a25bdef7621d8f5017abedc499c74dc741a4c023). Two changes that matter here are the [estimate for previously assigned vertices](lemmas/Arrivals.lean.inc) and the [simultaneous bound on the two loads](lemmas/Simultaneous.lean.inc). The argument also changes the partition and overlap estimates. The new certificates use 60 intervals for the two-row estimate, then 70 tests at ranks 20 and 21 covering 820 growth intervals.

## Reconstruct the sources

Use Python 3.11 or later and Git. Start in a fresh copy of this directory.

```sh
python3 -IBS prepare.py
cd project/lean
sha256sum -c ../../sources.sha256
```

The script downloads pinned source archives from GitHub. For an offline reconstruction pass `--archives DIR` to `prepare.py` with the three archives named as follows.

| File | Repository | Commit |
| --- | --- | --- |
| `wanli.tar.gz` | wanli1145/erdos-617-cutoff-17000 | `a25bdef7621d8f5017abedc499c74dc741a4c023` |
| `sne.tar.gz` | Robby955/erdos-617-fixed-cases | `8936756814f61542811d4b2652d630baee9da950` |
| `roe.tar.gz` | AndreRoehrig/optimization-constants-certificates | `08f9d3795bdcbfa2bdba6e7b618c4f0b4083fdf8` |

`prepare.py` checks the files in `upstream.json` and runs the pinned 17,000 reconstruction. In `edits.json` an entry `[i, j, t]` replaces the half-open interval of Unicode characters from `i` to `j` in the original file. A pair in place of `t` copies a range of the same original file. The script inserts the two lemmas, checks `inputs.json`, generates the tables and matches all 144 input files against [the manifest](sources.sha256). It runs exact arithmetic checks and 16 negative controls. These steps do not run Lean.

## Check the theorems

Run the following in `project/lean` with Lean 4.36.0. The manifest pins Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. Comparator uses Linux, bubblewrap and user namespaces. A first build needs the pinned dependencies.

```sh
lake comparator --paranoid
```

For a local Lean build and two additional checks of the statements, run

```sh
lake build +Result
lake env lean ../Match.lean
lake env lean -DwarningAsError=true ../CheckFinal.lean
```

[Challenge.lean](Challenge.lean) contains four specification stubs. Their `sorry` warnings are expected. The solution imports none of them. [Bound.lean](Bound.lean) and the reconstructed `Result.lean` prove the four statements selected by [comparator.json](comparator.json).

- `missing` gives a set of size $r+1$ missing a colour on unordered non-diagonal edges.
- `colors` bounds the number of colours on increasing pairs in that set by $r-1$.
- `cutoff` gives a least threshold among integers at least three and proves it is at most 13,500.
- `erdos_617_ge_13500` allows the colouring to assign arbitrary values to loops and tests only distinct vertices.

In the [13,500 Linux replay](evidence/cutoff-13500-replay.txt), Lean paranoid, Lean4Lean, Nanoda, con-leche, con-ron and Lean default all accepted the solution. The [receipt](evidence/cutoff-13500-receipt.json) records the four names, the source manifest digest and the three permitted axioms (`propext`, `Classical.choice` and `Quot.sound`). The source archive and raw log hashes refer to the Linux run. The downloadable reconstruction package has its own checksum.

I also ran a [separate Linux replay at 17,000](evidence/wanli-17000-replay.txt) using wanli1145’s 99 reconstructed solution modules and a separate specification. Both runs started with cached dependencies and no compiled project modules or proof exports. These are automated replays.

I used OpenAI Codex for the argument, parameter search, Lean formalization, checks and writing.
