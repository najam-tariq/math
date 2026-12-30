# [Conditional nonuniqueness of a closed-surface basis from pinching data](paper.pdf)

Najam Tariq · December 5, 2026

**021 · Geometry and topology · Conditional nonuniqueness**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/pinching-restrictions.pdf) · [Summary TeX](../../reasoning_traces/pinching-restrictions.tex) · [Formal scope](../../lean/docs/021.md)

## Abstract

Suppose that a closed genus-two surface admits a basis satisfying the prescribed labeled pinching restrictions. We construct a distinct equivariant basis with the same restrictions. A square-zero operator built from cuff traces preserves the finite-limit subspaces and vanishes after restriction to each cut. The construction rules out uniqueness but does not prove existence of a compatible basis.

## Source question

Given one compatible closed-surface basis, do its labeled pinching restrictions determine it uniquely?

## Formal statement

**Conditional Lean result.** The following inputs are assumed: the surface and character-ring model and its boundary data. Producing a second basis requires a first compatible basis.

For the closed genus-two surface and PGL₂, the stated geometric and character-ring hypotheses imply that every compatible basis has a distinct equivariant partner with the same labeled cut data. Lean proves that there is not exactly one such basis. It does not establish the existence of a first compatible basis.

## References and verification

[Fock and Goncharov (2006), boundary uniqueness after diagram 13.6](https://www.numdam.org/article/PMIHES_2006__103__1_0.pdf#page=192) · p. 192 following diagram (13.6); explicit uniqueness endorsement also on p. 191 and p. 31, §1.18

[Research note](evidence/20261205-new-1001-fock-goncharov-boundary-uniqueness-proof.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/GeometryAndTopology/ClosedBasis/Uniqueness.lean#L110) · [Reference statement](../../lean/ComparatorChallenges/ClosedBasis.lean)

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
@misc{NTMath:fock-goncharov-2006-closed-basis-boundary-uniqueness,
  author = {Tariq, Najam},
  title = {{Conditional nonuniqueness of a closed-surface basis from pinching data}},
  year = {2026},
  month = dec,
  date = {2026-12-05},
  howpublished = {Mathematics, manuscript 021},
  note = {najam-tariq/math, preprints/fock-goncharov-2006-closed-basis-boundary-uniqueness/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-021) · [All papers](../)
