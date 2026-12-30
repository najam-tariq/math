# [Saturation, number variance and periodic rigidity in a four-dimensional packing](paper.pdf)

Najam Tariq · December 5, 2026

**042 · Discrete geometry · Restricted theorem**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/random-stack.pdf) · [Summary TeX](../../reasoning_traces/random-stack.tex) · [Formal scope](../../lean/docs/042.md)

## Abstract

Two interlocking rules give a saturated four-dimensional ball packing with random layer spacing. Under a stationary ergodic law the number variance in balls of radius R is bounded below by a positive constant times the seventh power of R. Every periodic supercell satisfies a local strict-jamming test. This does not establish global strict jamming of the infinite aperiodic packing and therefore does not settle the full hyperuniformity postulate.

## Source question

How much of the strict-jamming hypothesis can be verified for a saturated random stack with large number variance?

## Formal statement

Lean verifies strict saturation, a variance lower bound of order R⁷ under a stationary ergodic law, and local strict jamming of every periodic supercell. The result does not assume or conclude global strict jamming of the infinite aperiodic stack.

## References and verification

[Torquato and Stillinger (2003), Section V.A](https://doi.org/10.1103/PhysRevE.68.041113) · Printed p. 041113-17, section V.A before V.B, strict-jamming and saturation hyperuniformity postulate

[Research note](evidence/20261205-phase-c-harder-ten-torquato-stillinger-four-dimensional-stack.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/DiscreteGeometry/MixedPackings/SupportedResult.lean#L109) · [Reference statement](../../lean/ComparatorChallenges/MixedPackings.lean)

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
@misc{NTMath:torquato-stillinger-2003-mixed-four-dimensional-stack,
  author = {Tariq, Najam},
  title = {{Saturation, number variance and periodic rigidity in a four-dimensional packing}},
  year = {2026},
  month = dec,
  date = {2026-12-05},
  howpublished = {Mathematics, manuscript 042},
  note = {najam-tariq/math, preprints/torquato-stillinger-2003-mixed-four-dimensional-stack/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-042) · [All papers](../)
