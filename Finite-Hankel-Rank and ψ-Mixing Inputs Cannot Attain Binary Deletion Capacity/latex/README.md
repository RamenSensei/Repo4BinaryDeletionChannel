# LaTeX sources

[Finite-Hankel-Rank and ψ-Mixing Inputs Cannot Attain Binary Deletion Capacity](../README.md)

This directory contains the English LaTeX sources for both manuscripts.

| Manuscript | Main file | PDF |
| --- | --- | --- |
| Conference paper | [isit-en.tex](isit-en.tex) | [isit-en.pdf](../pdf/isit-en.pdf) |
| Full paper | [tit.tex](tit.tex) | [tit.pdf](../pdf/tit.pdf) |

The conference paper is self-contained. The full paper loads its sections and bibliography from the other TeX files in this directory.

## Build both papers

From this directory, run the following commands with [Tectonic](https://tectonic-typesetting.github.io/) installed. The release used version 0.17.0.

```sh
mkdir -p build
tectonic --outdir build isit-en.tex
tectonic --outdir build tit.tex
```

The generated PDFs are in `build/`. The [Lean index](../verification/README.md) maps the numbered results in the [published PDFs](../pdf/) to the formalization.
