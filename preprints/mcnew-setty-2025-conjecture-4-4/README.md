# [An additive bound for covering numbers of coprime products](paper.pdf)

Najam Tariq · December 3, 2026

**064 · Number theory · Theorem**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/coprime-coverings.pdf) · [Summary TeX](../../reasoning_traces/coprime-coverings.tex) · [Formal scope](../../lean/docs/064.md)

## Abstract

We prove an additive inequality for the normalized covering function of McNew and Setty. For coprime factors the value at the product is at most the sum of the two values minus one. After normalizing the prime-power classes, the Chinese remainder theorem turns the remaining mixed moduli into rectangles in the uncovered set. Bounding their total contribution proves the conjectured multiplicative inequality and improves it for nontrivial factors.

## Source question

Is the normalized covering function submultiplicative on coprime integers?

## Formal statement

Complete affirmative proof of McNew–Setty Conjecture 4.4 for all positive coprime factors, including units. Lean checks the original maximum over optional residue classes, the prime-power normalization, the exact CRT decomposition, and the stronger bound c(mn) ≤ c(m)+c(n)−1, which is strictly stronger than c(m)c(n) when both factors exceed one.

## References and verification

[McNew and Setty (2025), Conjecture 4.4](https://arxiv.org/html/2507.23041v2)

[Research note](evidence/REVIEW.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/NumberTheory/CoprimeProducts/Statement.lean#L70) · [Reference statement](../../lean/ComparatorChallenges/CoprimeProducts.lean)

## Additional evidence

- [Residue relocation and rectangle count](evidence/record-f091.json)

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
@misc{NTMath:mcnew-setty-2025-conjecture-4-4,
  author = {Tariq, Najam},
  title = {{An additive bound for covering numbers of coprime products}},
  year = {2026},
  month = dec,
  date = {2026-12-03},
  howpublished = {Mathematics, manuscript 064},
  note = {najam-tariq/math, preprints/mcnew-setty-2025-conjecture-4-4/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-064) · [All papers](../)
