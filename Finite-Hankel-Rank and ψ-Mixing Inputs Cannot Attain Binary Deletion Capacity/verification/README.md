# Manuscript index and verification

The tables cover 20 numbered items in [tit.pdf](../pdf/tit.pdf) and 7 in [isit-en.pdf](../pdf/isit-en.pdf). Each row links to one starting point in the namespace `BDC`. Some equations introduce definitions or combine several lemmas. The [full cross-reference](manuscript.tsv) lists all 112 item-to-declaration links, including supporting results and definitions. The same declaration can appear in both papers.

For the operational meaning of capacity, see [Paper](../BDC/Paper.lean) and the [explicit specifications](Manuscript.lean). For the periodic reference law and the signed example with arbitrary nonnegative terminal columns, see [RevisionGate](RevisionGate.lean).

## TIT manuscript

| Item | PDF page | Subject | Lean entry point |
| --- | ---: | --- | --- |
| Theorem 1 | 4 | Uniform product comparison | [`ManuscriptPaths.tit_one`](../BDC/ManuscriptPaths.lean#L26) |
| Theorem 2 | 5 | Finite rank, fixed-rank gap and maximizing laws | [`PathResults.finite_rank_gap`](../BDC/PathResults.lean#L50) |
| Theorem 3 | 23 | Nonstationary inputs with a common rank bound | [`MeasureAverage.nonstationary`](../BDC/MeasureAverage.lean#L115) |
| Corollary 1 | 5 | ψ-mixing | [`PathResults.psi_gap`](../BDC/PathResults.lean#L65) |
| Corollary 2 | 24 | Uniform gap under common relative bounds | [`ManuscriptPaths.tit_corollary_two`](../BDC/ManuscriptPaths.lean#L59) |
| Lemma 1 | 6 | Buffer and exterior conditional probabilities | [`CyclicExterior.full_conditional`](../BDC/CyclicExterior.lean#L53) |
| Lemma 2 | 7 | Retained product bounds and outward tests | [`RetainedComplete.lemma_two`](../BDC/RetainedComplete.lean#L109) |
| Lemma 3 | 8 | Total ergodicity on the phase grid | [`TwoSidedPowers.phase`](../BDC/TwoSidedPowers.lean#L51) |
| Lemma 4 | 9 | One-sided localization | [`LemmaFour.localization`](../BDC/LemmaFour.lean#L79) |
| Equation 1 | 4 | Length-normalized reference law | [`Channel.reference_normalized`](../BDC/Channel.lean#L254) |
| Equation 2 | 4 | Relative product bounds | [`Exterior.EventBounds`](../BDC/Exterior.lean#L21) |
| Equation 3 | 7 | Trace probability domination | [`CyclicGeometry.System.output_le`](../BDC/CyclicTrace.lean#L216) |
| Equation 4 | 9 | Tail bound for the cut estimate | [`Bidirectional.Tail`](../BDC/Bidirectional.lean#L100) |
| Equation 5 | 10 | Likelihood test | [`Probe.Passes`](../BDC/Probe.lean#L20) |
| Equation 6 | 12 | Conditional entropy of an old cut | [`SignedCutEntropy.signedEntropy`](../BDC/SignedCutEntropy.lean#L14) |
| Equation 7 | 12 | Information-radius identity | [`Information.information_radius`](../BDC/Edits.lean#L267) |
| Equation 8 | 13 | Mean row score | [`ManuscriptScores.all_lengths`](../BDC/ManuscriptScores.lean#L15) |
| Equation 9 | 14 | Periodic trace atom bound | [`PeriodicRow.periodic_row_bound`](../BDC/PeriodicRow.lean#L272) |
| Equation 10 | 14 | Periodic row entropy | [`PeriodicScore.periodic_score_asymptotic`](../BDC/PeriodicScore.lean#L307) |
| Equation 11 | 18 | Finite-rank product upper bound | [`Cylinders.finite_rank_product_upper`](../BDC/RankProduct.lean#L69) |

## ISIT manuscript

| Item | PDF page | Subject | Lean entry point |
| --- | ---: | --- | --- |
| Theorem 1 | 1 | Nonattainment and uniform rank gap | [`ManuscriptPaths.isit_one`](../BDC/ManuscriptPaths.lean#L38) |
| Lemma 1 | 2 | Entropy cost of a cut | [`LemmaFour.localization`](../BDC/LemmaFour.lean#L79) |
| Equation 1 | 1 | Relative product bounds | [`Exterior.EventBounds`](../BDC/Exterior.lean#L21) |
| Equation 2 | 1 | Buffer comparison | [`CyclicExterior.full_conditional`](../BDC/CyclicExterior.lean#L53) |
| Equation 3 | 1 | Retained product bounds | [`RetainedComplete.lemma_two`](../BDC/RetainedComplete.lean#L109) |
| Equation 4 | 3 | Information-radius identity | [`Information.information_radius`](../BDC/Edits.lean#L267) |
| Equation 5 | 3 | Periodic trace atom bound | [`PeriodicRow.periodic_row_bound`](../BDC/PeriodicRow.lean#L272) |

## Check a checkout

Run these commands in the [project directory](../README.md) containing `lakefile.toml`. They require elan, Bash, Python 3 and `shasum`.

```sh
shasum -a 256 -c verification/library.sha256
shasum -a 256 -c verification/papers.sha256
lake exe cache get
bash verification/check.sh
lake env leanchecker -v BDC
```

The first two commands check the 234 library source files, three build inputs and two PDFs against their respective manifests. The last command requests a separate Lean module replay.

[check.sh](check.sh) builds the library and checks 40 statements in [PaperGate](PaperGate.lean), [Manuscript](Manuscript.lean) and [RevisionGate](RevisionGate.lean). [Index](Index.lean) checks the inventory of 2,276 public definitions and theorems, including 294 required entries. It rejects project axioms and limits the trusted axioms to `propext`, `Classical.choice` and `Quot.sound`. A source scan and [proof dependency checks](proof_paths.py) supplement these tests. A dependency path shows syntactic use of a declaration. Deciding whether a formal statement captures its mathematical intent still requires reading it.

## Recorded Colab CPU run

[results.json](results.json) records the checker revisions, proof export digests, exit codes and UTC timestamps. The export contains 59,207 named constants including dependencies. Each checker ran on the same valid export and on a negative control that replaced the proof value of `BDC.Paper.cyclic_nonattainment` while retaining its statement.

| Checker | Original export | Altered proof |
| --- | --- | --- |
| Lean kernel | Accepted | Rejected |
| Nanoda | Accepted | Rejected |
| Lean4Lean | Accepted | Rejected |
| con-leche | Accepted | Rejected |

The local commands above check the source tree and Lean modules. The historical four-checker run used separate export tools. This repository includes the summary and hashes. The raw proof export, tool binaries, build caches and runtime logs are omitted.
