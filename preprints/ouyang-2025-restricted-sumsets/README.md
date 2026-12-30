# [A restricted sumset of size 23 contradicting Ouyang’s Conjecture 1.10](paper.pdf)

Najam Tariq · December 3, 2026

**058 · Additive combinatorics · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/restricted-sumset.pdf) · [Summary TeX](../../reasoning_traces/restricted-sumset.tex) · [Formal scope](../../lean/docs/058.md)

## Abstract

We give two sets of sixteen integers and a forbidden relation with at most three excluded inputs in every column. The allowed sums form an explicit set of size 23, one below the proposed minimum. The example removes two consecutive elements of an interval and replaces them with two outliers. A residue-class count verifies the one-sided degree constraint, including the boundary columns.

## Source question

How small can a restricted integer sumset be if at most three pairs are forbidden at any fixed second summand?

## Formal statement

Complete refutation of the integer restricted-sumset conjecture, including the forbidden relation, nonempty finite inputs, the one-sided degree cap, and the floor-adjusted bound.

## References and verification

[Ouyang (2025), Conjecture 1.10](https://arxiv.org/html/2503.09121v3) · Conjecture 1.10 (2025)

[Research note](evidence/REVIEW.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/AdditiveCombinatorics/RestrictedSumsets.lean#L25) · [Reference statement](../../lean/ComparatorChallenges/RestrictedSumsets.lean)

## Additional evidence

- [Restricted-sumset witness](evidence/record-f042.json)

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
@misc{NTMath:ouyang-2025-restricted-sumsets,
  author = {Tariq, Najam},
  title = {{A restricted sumset of size 23 contradicting Ouyang’s Conjecture 1.10}},
  year = {2026},
  month = dec,
  date = {2026-12-03},
  howpublished = {Mathematics, manuscript 058},
  note = {najam-tariq/math, preprints/ouyang-2025-restricted-sumsets/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-058) · [All papers](../)
