# [An exterior zero in Fisk’s unit-disk nonvanishing conjecture](paper.pdf)

Najam Tariq · December 4, 2026

**009 · Polynomial theory · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/exterior-zero.pdf) · [Summary TeX](../../reasoning_traces/exterior-zero.tex) · [Formal scope](../../lean/docs/009.md)

## Abstract

A strictly increasing list of positive coefficients need not give the asserted nonvanishing outside two unit disks. The list 18, 36, 145 produces an exact zero at reciprocal conjugate arguments whose squared moduli are both 18/17. Reversing the two univariate factors reduces the cancellation to a single real identity and shows that neither coordinate lies on the boundary.

## Source question

Can a strictly increasing positive coefficient sequence yield a zero with both coordinates outside the closed unit disk?

## Formal statement

Complete nonvanishing disproof with a strictly increasing positive coefficient sequence, the original polynomial, and a zero strictly outside the closed disk in both coordinates.

## References and verification

[Steve Fisk (2008), Conjecture 19.75](https://arxiv.org/pdf/math/0612833v2#page=599) · arXiv v2, Conjecture 19.75, printed p. 586

[Research note](evidence/counterexample.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/PolynomialTheory/ExteriorDisks.lean#L70) · [Reference statement](../../lean/ComparatorChallenges/ExteriorDisks.lean)

## Additional evidence

- [Original exterior-zero check](evidence/FiskExteriorDisk.lean)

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
@misc{NTMath:fisk-2008-exterior-disk-19-75,
  author = {Tariq, Najam},
  title = {{An exterior zero in Fisk’s unit-disk nonvanishing conjecture}},
  year = {2026},
  month = dec,
  date = {2026-12-04},
  howpublished = {Mathematics, manuscript 009},
  note = {najam-tariq/math, preprints/fisk-2008-exterior-disk-19-75/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-009) · [All papers](../)
