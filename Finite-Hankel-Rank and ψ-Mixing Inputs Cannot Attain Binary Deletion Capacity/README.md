# Finite-Hankel-Rank and ψ-Mixing Inputs Cannot Attain Binary Deletion Capacity

[All binary deletion channel projects](../README.md)

For every deletion probability $0 < d < 1$, a stationary binary input with **finite real word Hankel rank** or **ψ-mixing** has information rate strictly below channel capacity. In particular, no fixed finite-state hidden Markov source attains capacity. The best rate at each fixed rank bound falls short by a positive amount. This gap tends to zero as the bound grows.

| Manuscript | Pages | References | Coverage |
| --- | ---: | ---: | --- |
| [Full paper · tit.pdf](pdf/tit.pdf) | 28 | 46 | Proofs, examples, the retained process and extensions to nonstationary inputs |
| [Conference paper · isit-en.pdf](pdf/isit-en.pdf) | 5 | 21 | A condensed proof of nonattainment and the fixed-rank gap |

[LaTeX sources and build instructions for both manuscripts](latex/README.md)

The titles in the bibliographies link to source records where available. Both papers are manuscripts.

## Read the formalization

- [Manuscript index](verification/README.md) locates every numbered theorem, corollary, lemma and equation in the two PDFs.
- [Main theorems](BDC/Paper.lean) collects the results. [ManuscriptPaths](BDC/ManuscriptPaths.lean) states the central claims for probability measures on two-sided sequences.
- [PathResults](BDC/PathResults.lean) connects path laws, information rate and the retained process. [RankApprox](BDC/RankApprox.lean) treats the limit of the optimal gaps.

## Build and check

Install [elan](https://github.com/leanprover/elan) and Python 3. Run the following commands in this project directory, alongside `lakefile.toml`.

```sh
lake exe cache get
bash verification/check.sh
```

The entry point [BDC.lean](BDC.lean) imports the full development. To build just the library, run `lake build BDC`. The project pins Lean 4.33.1 and the Mathlib revision.

The [verification record](verification/results.json) summarizes the previous Colab CPU run with the official Lean kernel, Nanoda, Lean4Lean and con-leche. All four accepted the same proof export and rejected a copy with one altered proof. The 237 [Lean project inputs](verification/library.sha256) are unchanged. The byline, literature review, citations and presentation in these PDFs were updated after that run. Bibliographic and authorship statements are outside the formal claims.

## Contributions and contact

**gpt-6.3-astra-max, gpt-6.2-astra-max, and HONGREN CHEN**

Contact HONGREN CHEN at [hungjenchen@telswarm.com](mailto:hungjenchen@telswarm.com).

The AI systems gpt-6.3-astra-max and gpt-6.2-astra-max carried out the research and wrote the manuscript under the direction of HONGREN CHEN. Chen's role in directing the work was limited to identifying problems, suggesting broad, tentative directions and writing prompts. Chen also carefully reviewed the manuscript and verified its arguments and results.
