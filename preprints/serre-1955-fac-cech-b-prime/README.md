# [Local vanishing without global Čech comparison in Serre’s FAC](paper.pdf)

Najam Tariq · December 5, 2026

**029 · Algebraic geometry · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/cech-cover.pdf) · [Summary TeX](../../reasoning_traces/cech-cover.tex) · [Formal scope](../../lean/docs/029.md)

## Abstract

We construct a Hausdorff space with the constant integer sheaf and an open cover satisfying the proposed weakening of the Čech comparison criterion. On each fixed original intersection, the positive-degree classes vanish under refinement. Nevertheless the third cohomology of the original cover is zero while a global degree-three class survives. An uncountable family of pair blocks prevents simultaneous elimination.

## Source question

Can the cover hypothesis in Serre’s comparison theorem be replaced by elementwise vanishing on every fixed intersection?

## Formal statement

**Conditional Lean result.** The following inputs are assumed: the sheaf and annulus comparison data, the change-of-order comparison and the direct-limit description of Čech cohomology.

The replacement of (b) by (b′) in Serre FAC §29 is false for the constant integer sheaf on the Hausdorff pair-block space. Lean checks local vanishing on cofinal global covers, zero degree-three cohomology on the original cover, and a nonzero global degree-three class from the actual refinement maps and the stated standard Čech comparison facts.

## References and verification

[Jean-Pierre Serre (1955), Section 29](https://www.college-de-france.fr/media/jean-pierre-serre/UPL5435398796951750634_Serre_FAC.pdf#page=27) · §29, p. 222, Theorem 1, Remark (1); simplices as in §19, p. 212

[Research note](evidence/20261205-ten-distinct-papers-serre-pair-block-disproof.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/AlgebraicGeometry/CechCohomology/SerreGlobal.lean#L170) · [Reference statement](../../lean/ComparatorChallenges/CechCohomology.lean)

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
@misc{NTMath:serre-1955-fac-cech-b-prime,
  author = {Tariq, Najam},
  title = {{Local vanishing without global Čech comparison in Serre’s FAC}},
  year = {2026},
  month = dec,
  date = {2026-12-05},
  howpublished = {Mathematics, manuscript 029},
  note = {najam-tariq/math, preprints/serre-1955-fac-cech-b-prime/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-029) · [All papers](../)
