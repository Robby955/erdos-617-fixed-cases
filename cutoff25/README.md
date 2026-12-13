# A cutoff of 25 million for Erdős 617

Robert Sneiderman · 13 December 2026

For every integer $`r\ge 25{,}000{,}000`$, every coloring of the edges of $`K_{r^2+1}`$ with $r$ colors has a set of $r+1$ vertices spanning at most $r-1$ colors. This gives an upper bound for [constant 101a](https://github.com/teorth/optimizationproblems/blob/d3dec88ee9c606d24c81f9606d35f0fca9157839/constants/101a.md). It does not determine the least cutoff.

[Written proof](PROOF.md) · [Partition lemma](PARTITION.md) · [Lean theorem](src/Cutoff25.lean) · [Definition check](src/Tao101a.lean) · [Local replay log](replay.txt)

The argument builds on [jacklarmer’s pivot construction](https://github.com/jacklarmer/erdos-617/blob/7e4ea144cb951fffea8f8f923d44999d8ae58ebc/cutoff8.md) and [Cinna Davis and OpenAI GPT-6.3 Astra’s 40-million bound](https://github.com/1337isnot1337/solved-conjectures/blob/600008a40f9d618cc0627f9271f0be5ce72ed2e6/research/bounty-continuation-2026-11-21/erdos617/cutoff.md). Section 3 retains the upper endpoint in the estimate for the sum of reciprocals. The new parameters give at most 623 heavy rows. A deterministic partition argument replaces the random priorities. I used OpenAI Codex for the argument, formalization, checks and writing.

## What Lean checks

* [Davis617.colors](src/Cutoff25.lean) starts with an arbitrary coloring of unordered pairs of distinct vertices and counts the colors on the induced edges. The only numerical hypothesis is the inclusive lower bound on $r$. The same file proves the missing-color form and bounds the least admissible threshold.
* [Tao101a](src/Tao101a.lean) uses a separate description of the edges as pairs with $`x<y`$. For a set of vertices it counts the color labels occurring on such pairs. The edge map is a bijection. The two definitions give identical color sets for every subset and identical sets of admissible thresholds. The theorem `Tao101a.bound` applies the proof to this specification.
* [Independent617.missing](src/Matrix25.lean) states the conclusion for symmetric color matrices with arbitrary diagonal entries. All formulations use the same graph proof.

## Replay

For the source build, use [Lean 4.34.0-rc2](lean-toolchain) and the dependencies pinned in [lake-manifest.json](lake-manifest.json). The recorded build used a fresh project build directory with the pinned dependencies already compiled. Run these commands in this directory.

```sh
shasum -a 256 -c sources.sha256
lake build
```

For kernel replay put the executables on PATH or set these variables to their absolute paths.

| Variable | Executable |
|---|---|
| `LEAN_EXPORTER` | [lean4export](https://github.com/leanprover/lean4export/tree/cacf989bd75f608700820f6afc595f32e7a99a4d) built with the project toolchain |
| `LEAN4LEAN` | [lean4lean](https://github.com/digama0/lean4lean/tree/d51e8adaabaaed19d838adbece49757d2a770b3c) built with Lean 4.34.0 |
| `EXPORT_CHECKER` | `leanchecker` from Lean 4.35.0 with export support |
| `NANODA` | `nanoda_bin` from Lean 4.35.0 |

```sh
bash replay.sh --build
```

The script uses Bash, Git, Python 3 and shasum. It checks the dependencies, exports [nine theorems](roots.txt) and their dependencies, verifies the [export digest](export.sha256) and inspects the proof dependencies. It prints the temporary directory containing the export. If a copy of that export is provided as `proof.ndjson.gz`, `bash replay.sh --stored` checks it directly.

Lean, Lean4Lean and Nanoda accepted the same export locally. Lean4Lean checked 18,188 declarations. The only axioms are `propext`, `Classical.choice` and `Quot.sound`. The script also replaces the proof of `Davis617.missing` with its type in a separate copy. All three checkers rejected the copy. The errors at the end of [replay.txt](replay.txt) are from that test. Local paths have been omitted from the log.

The following optional checks use exact rational arithmetic for the 40-million and 25-million parameter choices. The Lean proof has no dependency on these calculations.

```sh
python3 -IBS verify25.py
python3 -BS test_verify25.py -v
```
