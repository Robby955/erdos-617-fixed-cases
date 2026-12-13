# Erdős 617 · A uniform cutoff of 2,980,000

For **every** integer $r \ge 2{,}980{,}000$, every coloring of the edges of $`K_{r^2+1}`$ with a palette of $r$ colors has $r+1$ vertices spanning at most $r-1$ colors. Thus the least admissible threshold $R$ in [problem 101a](https://github.com/teorth/optimizationproblems/blob/ffb10d1bce1e4fbd9f668d5c27e833c2a4cb042e/constants/101a.md) satisfies $R\le 2{,}980{,}000$. The [residual contact bound](Cutoff298/Residual.lean) deducts the blocked contacts once per prescribed vertex, even when several light rows are used. The [reciprocal estimate](Cutoff298/Sharp.lean) keeps the full denominator at each step. The [partition lemma](PARTITION.md) uses separate bounds on the excess mass and the allowable error. The conjecture asks for $R=3$.

[Written proof](PROOF.md) · [Partition lemma](PARTITION.md) · [Lean statements](Solution.lean)

For typeset equations, open [proof.html](proof.html) locally after extracting the source archive.

## What to review

- [Proof](PROOF.md) and [partition lemma](PARTITION.md). The [selector](Cutoff298/Selector.lean) uses twelve tests at nine distinct thresholds. A failed test limits the sum of the deficits still available on light rows. Failure of all twelve would require at least $200057/200000>1$.
- [Challenge](Challenge.lean) states both targets using only mathlib imports. Its two `by sorry` bodies are intentional statement placeholders for Comparator. [Solution](Solution.lean) imports the proof without importing the challenge. The solution and its local dependencies contain no placeholders.
- `Check617.uniform` uses unordered pairs of distinct vertices. `Check617.cutoff` represents edges by increasing pairs and spells out the least threshold $m\ge 3$ for which the assertion holds for all $r\ge m$. Neither requires a surjective coloring. [Tao101a](Cutoff298/Tao101a.lean) proves the edge bijection, equality of the palettes on every subset, and equality of the sets of admissible thresholds.
- [Comparator configuration](comparator.json) permits only `propext`, `Classical.choice` and `Quot.sound`. Check the statements and this list before running the comparison.

## Rebuild from source

Use a fresh extraction with Git and the toolchain in [lean-toolchain](lean-toolchain). The [manifest](lake-manifest.json) pins mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. Dependencies need to be available locally or fetched on first build. The optional arithmetic checks require Python 3.10 or later.

```sh
shasum -a 256 -c SHA256SUMS
python3 -IBS verify.py
python3 -BS test_verify.py -v
lake build Challenge Solution
```

For a source comparison, use Linux with bubblewrap and working user namespaces. Run the following from the source root with the pinned dependencies available. Leave the sandbox enabled.

```sh
lake comparator --paranoid
```

For a separate replay of the built proof using the bundled checkers, run the following with Bash, Python and `shasum` installed. This writes fresh exports to `pair/`.

```sh
bash export.sh
bash check-kernels.sh
```

## Recorded runs

Two local macOS builds of the project with Lean 4.35.0 used prebuilt pinned dependencies. The [clean project rebuild](receipts/rebuilt.txt) produced [byte-identical exports](receipts/exports.sha256) to the first build. [Lean, Lean4Lean and Nanoda](receipts/kernels.txt) accepted the solution export, including both targets. Lean4Lean checked 23,915 declarations. The [rational calculations](receipts/exact.txt) and [ten tests](receipts/tests.txt) are supplementary. Lean uses its own estimates.

The [Linux comparison of the two exports](receipts/comparator.txt) ran in a local virtual machine with bubblewrap. It ran Lean in default and paranoid modes, Lean4Lean, Nanoda, con-leche and con-ron. Three expected failures precede the successful comparison. They test an unproved solution, a change to 2,979,999 in the uniform hypothesis alone and the same change in the upper bound on the least threshold alone. Mismatch errors establish sensitivity to the statements. They say nothing about the truth of any smaller cutoff.

To repeat the recorded comparison, extract the optional exports archive at the source root when `pair/` does not yet exist. It creates `pair/` with the two recorded files. Alternatively, use the output of `bash export.sh`. The recorded hashes identify the original exports.

```sh
(cd pair && shasum -a 256 -c ../receipts/exports.sha256)
lake comparator --paranoid --challenge-from-export pair/Challenge.ndjson \
  --solution-from-export pair/Solution.ndjson
```

Export mode checks the supplied declarations. Source provenance requires a separate rebuild. These receipts document local checks only.

## Additional checks

[TwoSets](audit/TwoSets.lean) uses two-element vertex sets as edges. It proves equality of the sets of admissible thresholds using an absent color as the witness. [Normalization](audit/Normalization.lean) checks the ordered and unordered pair conventions. [Endpoints](audit/Endpoints.lean) checks all 48 one-point endpoints below 0.996 and all twelve two-point values below 0.997. It also checks that omitting the deduction makes all twelve two-point values exceed one at these parameters. [Bridge](audit/Bridge.lean) proves the same bound for arbitrary finite vertex types in the formulation used by [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/617.lean). It proves equivalence of the two coloring predicates for positive $r$ and uses the result only in the indicated range. The same file proves that the full conjecture is equivalent to checking the finite interval $3 \le r < 2{,}980{,}000$ in the fixed vertex representation. This equivalence does not settle those cases. The [supplementary replay](receipts/supplements.txt) is separate from the main proof.

The [independent calculation](receipts/arithmetic.txt) checks positivity on 60 intervals. After clearing the positive denominators, the margin on each interval is a polynomial of degree at most three. Positivity of its Bernstein coefficients proves positivity throughout the interval. For comparison, replacing the variable denominator by its minimum over each interval would make the resulting estimates exceed all 36 total-weight allowances and all 36 individual allowances in these particular tables. This comparison holds the parameters fixed. The [table audit](receipts/tables.txt) parses the five written tables and matches them to the Lean sources independently of `verify.py`. The [mutation test](receipts/controls.txt) changes each of the 588 numeric cells individually. The [export trace](receipts/trace.txt) follows references from both proof terms to all twelve branches and lists the axiom declarations.

Run from the source root after building. The trace command expects the recorded export. The optional rendering test uses Pandoc with MathML and checks table dimensions, expression counts and local links.

```sh
python3 -IBS audit/tables.py .
python3 -IBS audit/adversarial.py . 2980000
python3 -IBS audit/controls.py .
python3 -IBS audit/margins.py . | cmp audit/Endpoints.lean -
bash audit/replay.sh
python3 -IBS audit/trace.py pair/Solution.ndjson "$(awk '/Solution.ndjson/{print $1}' receipts/exports.sha256)"
python3 -IBS audit/render.py
```
