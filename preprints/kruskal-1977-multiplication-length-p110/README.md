# [A Vandermonde counterexample to Kruskal’s multiplication-length bound](paper.pdf)

Najam Tariq · December 4, 2026

**015 · Algebraic complexity · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/multiplication-length.pdf) · [Summary TeX](../../reasoning_traces/multiplication-length.tex) · [Formal scope](../../lean/docs/015.md)

## Abstract

We construct positive bilinear arrays of multiplication length r for which Kruskal’s proposed lower bound is twice that value. Every first-mode slice is invertible and the other two flattenings have full rank. The missing information is the number of independent first-input directions. A Vandermonde factor exposes a large common kernel and gives an exact reduction to the effective input space.

## Source question

Can the loss of ambient input coordinates alone lower-bound the number of multiplications saved by a compression?

## Formal statement

Refutation of the printed 1977 multiplication-length bound by the fixed archived array and the full positive Vandermonde family. At every r ≥ 2 the family has length r, minimum compressed length 0, and proposed bound 2r, with invertible slices and full second and output flattenings. The exact effective-input reduction preserves length, identifies the restriction minimum in dimension max(0,M−s), and gives the corrected offset I−max(M,s).

## References and verification

[Joseph Kruskal (1977), p. 110](https://core.ac.uk/download/pdf/82529515.pdf#page=16) · p. 110, unnumbered prediction immediately before Corollary 3; T from Corollary 2 on p. 109

[Research note](evidence/20261204-new-1001-kruskal-length-counterexample.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/AlgebraicComplexity/MultiplicationLength/Fixed.lean#L178) · [Reference statement](../../lean/ComparatorChallenges/MultiplicationLength.lean)

## Build

The [LaTeX source](build/source/main.tex) and [paper PDF](paper.pdf) use the standard article class. From this folder, run:

~~~sh
mkdir -p build/output
tectonic --outdir build/output build/source/main.tex
~~~

The fresh PDF is `build/output/main.pdf`. The [record](build/manifest.json) gives the date, its supporting source and the file digests.

## Citation

[Download BibTeX](citation.bib) · [Download RIS](citation.ris)

~~~bibtex
@misc{NTMath:kruskal-1977-multiplication-length-p110,
  author = {Tariq, Najam},
  title = {{A Vandermonde counterexample to Kruskal’s multiplication-length bound}},
  year = {2026},
  month = dec,
  date = {2026-12-04},
  howpublished = {Mathematics, manuscript 015},
  note = {najam-tariq/math, preprints/kruskal-1977-multiplication-length-p110/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-015) · [All papers](../)
