# [The Herzog–Schönheim conjecture for finite almost simple groups](paper.pdf)

Najam Tariq · December 2, 2026

**061 · Group theory · Restricted theorem**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/coset-partitions.pdf) · [Summary TeX](../../reasoning_traces/coset-partitions.tex) · [Formal scope](../../lean/docs/061.md)

## Abstract

We prove that in every nontrivial partition of a finite almost simple group into cosets of subgroups, two of the subgroups have the same index. The argument separates the parts containing whole fibres of the socle quotient from the parts that cut those fibres. It gives a sufficient condition involving the distinct subgroup indices in the socle and a truncated sum of subgroup orders in the quotient. We verify that condition using the simple-group estimates of Garonzi and Margolis, the solvable-group theorem of Menon, and finite computations with integer and rational arithmetic.

## Source question

Must a nontrivial partition of a finite almost simple group into cosets repeat a subgroup index?

## Formal statement

Theorem 1 is proved for every finite nonabelian simple group S and every group between Inn(S) and Aut(S). Every nontrivial left or right coset partition repeats a subgroup index. Lean checks classification, the family cases, and both the interval and socle formulations. The general conjecture remains outside this result.

Related: [062 · Why quotient counts alone are insufficient](../herzog-schonheim-full/README.md).

## References and verification

[Herzog and Schönheim (1974), Erdős problem 274](https://www.erdosproblems.com/274) · Erdős Problem 274, finite almost simple case

[Draft history](evidence/draft-history.json) · [Historical review](evidence/review-and-priority.txt) · [Evidence](evidence/) · [Lean declaration](../../lean/Classified/Bridge/Interval.lean#L13) · [Reference statement](../../lean/ComparatorChallenges/AlmostSimple.lean)

## Residual tables

Run the [table checks](../../lean/Classified/README.md#reproducing-the-residual-tables) in the classification project. The [unitary](../../lean/Classified/generate_unitary_residual.py) and [orthogonal](../../lean/Classified/generate_quadratic_residual.py) generators use the [projective generator](../../lean/Classified/generate_projective_residual.py) for shared routines.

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
@misc{NTMath:herzog-schonheim-almost-simple,
  author = {Tariq, Najam},
  title = {{The Herzog–Schönheim conjecture for finite almost simple groups}},
  year = {2026},
  month = dec,
  date = {2026-12-02},
  howpublished = {Mathematics, manuscript 061},
  note = {najam-tariq/math, preprints/herzog-schonheim-almost-simple/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-061) · [All papers](../)
