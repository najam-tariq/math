# [Determinantal order does not imply Loewner order](paper.pdf)

Najam Tariq · December 4, 2026

**011 · Polynomial theory · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/determinantal-order.pdf) · [Summary TeX](../../reasoning_traces/determinantal-order.tex) · [Formal scope](../../lean/docs/011.md)

## Abstract

Two positive definite matrices of order two give distinct strongly Rayleigh measures in the required determinantal order, although their difference is indefinite. Conjugating one matrix by a diagonal sign change leaves its generating polynomial fixed and turns the comparison into a positive rank-one update. The ordering follows in a single proper-position step. This disproves the converse in Question 4.1 of Borcea, Brändén and Liggett.

## Source question

If the determinantal laws are ordered in the sense of Borcea, Brändén and Liggett, must the generating matrices be in Loewner order?

## Formal statement

Negative answer to Borcea–Brändén–Liggett Question 4.1. The two archived positive-definite matrices give distinct strongly Rayleigh determinant laws in the required order by one proper-position step, while the specified matrices fail the Loewner comparison.

## References and verification

[Original PDF, page 26](https://arxiv.org/pdf/0707.2340v1#page=26) · [Edition record](evidence/source-edition.json)

[Borcea, Brändén and Liggett, Question 4.1](https://arxiv.org/abs/0707.2340) · Original preprint v1, Question 4.1, p. 26

[Research note](evidence/counterexample.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/PolynomialTheory/Loewner.lean#L122) · [Reference statement](../../lean/ComparatorChallenges/Loewner.lean)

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
@misc{NTMath:bbl-2009-loewner,
  author = {Tariq, Najam},
  title = {{Determinantal order does not imply Loewner order}},
  year = {2026},
  month = dec,
  date = {2026-12-04},
  howpublished = {Mathematics, manuscript 011},
  note = {najam-tariq/math, preprints/bbl-2009-loewner/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-011) · [All papers](../)
