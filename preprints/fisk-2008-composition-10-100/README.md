# [Nonreal roots after composition in Fisk’s Conjecture 10.100](paper.pdf)

Najam Tariq · December 4, 2026

**008 · Polynomial theory · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/polynomial-composition.pdf) · [Summary TeX](../../reasoning_traces/polynomial-composition.tex) · [Formal scope](../../lean/docs/008.md)

## Abstract

We test real-rootedness after substituting three positive polynomials into a product of affine forms. Each real coordinate slice of the input has only real roots. Yet the quadratic coefficient in the substitution variable has negative discriminant as a polynomial of the remaining variable. This gives a one-variable counterexample to the first part of Fisk’s composition conjecture.

## Source question

Does each coefficient after the specified positive substitutions remain in the closure of the real-rooted polynomial class?

## Formal statement

Complete disproof of Fisk 10.100 part (1) by its d=1 instance, including input-class membership, the analytic composition expansion, and exclusion of the coefficient from the polynomial closure.

## References and verification

[Original PDF, page 365](https://arxiv.org/pdf/math/0612833v2#page=365) · [Edition record](evidence/source-edition.json)

[Steve Fisk (2008), Conjecture 10.100(1)](https://arxiv.org/pdf/math/0612833v2#page=365) · arXiv v2, Conjecture 10.100(1), printed p. 352

[Research note](evidence/counterexample.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/PolynomialTheory/PolynomialComposition.lean#L198) · [Reference statement](../../lean/ComparatorChallenges/PolynomialComposition.lean)

## Additional evidence

- [Original coefficient check](evidence/FiskComposition.lean)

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
@misc{NTMath:fisk-2008-composition-10-100,
  author = {Tariq, Najam},
  title = {{Nonreal roots after composition in Fisk’s Conjecture 10.100}},
  year = {2026},
  month = dec,
  date = {2026-12-04},
  howpublished = {Mathematics, manuscript 008},
  note = {najam-tariq/math, preprints/fisk-2008-composition-10-100/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-008) · [All papers](../)
