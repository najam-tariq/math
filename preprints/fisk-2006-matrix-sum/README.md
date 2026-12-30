# [Positive definite matrix coefficients and a Hurwitz-unstable determinant](paper.pdf)

Najam Tariq · December 4, 2026

**012 · Polynomial theory · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/matrix-polynomial.pdf) · [Summary TeX](../../reasoning_traces/matrix-polynomial.tex) · [Formal scope](../../lean/docs/012.md)

## Abstract

We form a matrix polynomial from two noncommuting positive definite matrices and two real-rooted cubics with positive coefficients. Its determinant factors into two explicit scalar cubics. One factor contains a quadratic with both roots of real part one. Thus the input hypotheses in Fisk’s matrix-polynomial question do not prevent a zero in the open right half-plane.

## Source question

Is the determinant of a sum of positive definite matrices weighted by real-rooted polynomials with positive coefficients Hurwitz stable?

## Formal statement

Negative answer to Fisk v1 Question 213 / v2 Question 193. The standard polynomial determinant of two positive-definite, noncommuting matrices weighted by positive-coefficient real-rooted cubics has a zero of real part 1.

## References and verification

[Original PDF, page 738](https://arxiv.org/pdf/math/0612833v1#page=738) · [Edition record](evidence/source-edition.json)

[Steve Fisk, Question 213 (2006) and Question 193 (2008)](https://arxiv.org/abs/math/0612833) · arXiv v1, Question 213; v2, Question 193, printed p. 742

[Research note](evidence/counterexample.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/PolynomialTheory/MatrixSum.lean#L92) · [Reference statement](../../lean/ComparatorChallenges/MatrixSum.lean)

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
@misc{NTMath:fisk-2006-matrix-sum,
  author = {Tariq, Najam},
  title = {{Positive definite matrix coefficients and a Hurwitz-unstable determinant}},
  year = {2026},
  month = dec,
  date = {2026-12-04},
  howpublished = {Mathematics, manuscript 012},
  note = {najam-tariq/math, preprints/fisk-2006-matrix-sum/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-012) · [All papers](../)
