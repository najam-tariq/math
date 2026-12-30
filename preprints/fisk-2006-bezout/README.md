# [A Bézout matrix entry that fails Hurwitz stability](paper.pdf)

Najam Tariq · December 4, 2026

**010 · Polynomial theory · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/bezout-entry.pdf) · [Summary TeX](../../reasoning_traces/bezout-entry.tex) · [Formal scope](../../lean/docs/010.md)

## Abstract

We give two positive-coefficient bivariate quadratics satisfying the required real-slice and upper-half-plane conditions. The constant entry of their Bézout matrix has two zeros with real part 1/15. The construction separates stability of the input polynomials from Hurwitz stability of individual matrix entries and answers Fisk’s question in the negative.

## Source question

Is every entry of the Bézout matrix of two admissible positive bivariate polynomials Hurwitz stable?

## Formal statement

Negative answer to Fisk v1 Question 210 / v2 Question 190. The formal bivariate inputs satisfy the real-slice and positivity conditions. Their unique Bézoutian has a constant entry with a strict right-half-plane zero, even though the joint upper-half-plane condition holds.

## References and verification

[Original PDF, page 737](https://arxiv.org/pdf/math/0612833v1#page=737) · [Edition record](evidence/source-edition.json)

[Steve Fisk, Question 210 (2006) and Question 190 (2008)](https://arxiv.org/abs/math/0612833) · arXiv v1, Question 210; v2, Question 190, printed p. 742

[Research note](evidence/counterexample.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/PolynomialTheory/Bezout.lean#L29) · [Reference statement](../../lean/ComparatorChallenges/Bezout.lean)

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
@misc{NTMath:fisk-2006-bezout,
  author = {Tariq, Najam},
  title = {{A Bézout matrix entry that fails Hurwitz stability}},
  year = {2026},
  month = dec,
  date = {2026-12-04},
  howpublished = {Mathematics, manuscript 010},
  note = {najam-tariq/math, preprints/fisk-2006-bezout/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-010) · [All papers](../)
