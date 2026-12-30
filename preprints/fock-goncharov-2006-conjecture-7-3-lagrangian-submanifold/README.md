# [A quadratic obstruction to smoothness of the end-restriction image](paper.pdf)

Najam Tariq · December 5, 2026

**024 · Geometry and topology · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/singular-image.pdf) · [Summary TeX](../../reasoning_traces/singular-image.tex) · [Formal scope](../../lean/docs/024.md)

## Abstract

A four-page book gives two curves in the end-restriction image. At their common base point the two squared traces both equal 4. Their difference vanishes throughout the image and has zero differential at that point. Its quadratic term on the sum of the two velocities is nonzero, ruling out a smooth embedded Lagrangian submanifold.

## Source question

Must the image of the end-restriction map be a smooth Lagrangian submanifold?

## Formal statement

**Conditional Lean result.** The following inputs are assumed: the geometric book, local path connectedness of the page representation space and the smooth chart on the ambient end character space.

In the four-page book model for PGL₂ × PGL₂, both squared traces equal 4 at the base point. Their difference vanishes on the restriction image. Lean checks two image curves, the sum of their velocities and the nonzero quadratic coefficient of the difference on that sum. Under the stated geometric and ambient chart hypotheses this rules out a smooth embedded image, as proposed in Fock–Goncharov Conjecture 7.3.

Related: [023 · The separate failure of injectivity](../fock-goncharov-2006-conjecture-7-3-end-restriction-injectivity/README.md).

## References and verification

[Fock and Goncharov (2006), Conjecture 7.3](https://www.numdam.org/article/PMIHES_2006__103__1_0.pdf#page=108) · p. 108, Conjecture 7.3, the separate Lagrangian-submanifold sentence immediately after (7.17)

[Research note](evidence/20261205-new-1001-fock-goncharov-end-image-proof.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/GeometryAndTopology/LagrangianEnds/Singular.lean#L100) · [Reference statement](../../lean/ComparatorChallenges/LagrangianEnds.lean)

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
@misc{NTMath:fock-goncharov-2006-conjecture-7-3-lagrangian-submanifold,
  author = {Tariq, Najam},
  title = {{A quadratic obstruction to smoothness of the end-restriction image}},
  year = {2026},
  month = dec,
  date = {2026-12-05},
  howpublished = {Mathematics, manuscript 024},
  note = {najam-tariq/math, preprints/fock-goncharov-2006-conjecture-7-3-lagrangian-submanifold/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-024) · [All papers](../)
