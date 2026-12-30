# [Four equal end restrictions from distinct Kleinian local systems](paper.pdf)

Najam Tariq · December 5, 2026

**023 · Geometry and topology · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/end-restriction.pdf) · [Summary TeX](../../reasoning_traces/end-restriction.tex) · [Formal scope](../../lean/docs/023.md)

## Abstract

Two distinct product-group representations of a marked four-page book can have the same restriction on every end. We fix a convex-cocompact first projection and vary the relative conjugation of nonadjacent pages in the second projection. No single end sees both changes. The resulting classes remain in the principal deformation interior and disprove the proposed injectivity.

## Source question

Do the marked restrictions to all the ends determine a Kleinian local system in the principal deformation interior?

## Formal statement

**Conditional Lean result.** The following inputs are assumed: the convex-cocompact four-page book, the rank-one end paths and local path connectedness of the two representation spaces.

The injectivity assertion of Fock–Goncharov Conjecture 7.3 fails for PGL₂ × PGL₂ on the marked four-page book. Lean checks both distinct product-group classes in the principal deformation interior and their matching restrictions in all four target interiors. The classical convex-cocompact book geometry, rank-one end paths, and local path connectedness of the finite representation varieties are explicit inputs.

Related: [024 · The separate smoothness obstruction](../fock-goncharov-2006-conjecture-7-3-lagrangian-submanifold/README.md).

## References and verification

[Fock and Goncharov (2006), Conjecture 7.3](https://www.numdam.org/article/PMIHES_2006__103__1_0.pdf#page=108) · p. 108, Conjecture 7.3, equation (7.17), using definitions on pp. 106–107

[Research note](evidence/20261205-new-1001-fock-goncharov-end-restriction-proof.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/Shared/EndRepresentations/Geometry.lean#L159) · [Reference statement](../../lean/ComparatorChallenges/EndRestriction.lean)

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
@misc{NTMath:fock-goncharov-2006-conjecture-7-3-end-restriction-injectivity,
  author = {Tariq, Najam},
  title = {{Four equal end restrictions from distinct Kleinian local systems}},
  year = {2026},
  month = dec,
  date = {2026-12-05},
  howpublished = {Mathematics, manuscript 023},
  note = {najam-tariq/math, preprints/fock-goncharov-2006-conjecture-7-3-end-restriction-injectivity/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-023) · [All papers](../)
