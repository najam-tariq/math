# [Local density can exceed visual length in hyperbolic three-space](paper.pdf)

Najam Tariq · December 4, 2026

**004 · Geometry · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/visual-density.pdf) · [Summary TeX](../../reasoning_traces/visual-density.tex) · [Formal scope](../../lean/docs/004.md)

## Abstract

We construct a stationary minimal surface with three disjoint circles at infinity and a point of local density two. Two reflected catenoids meet transversely, while one ideal circle is shared. Computing the visual lengths from the crossing gives a normalized total strictly below two. This contradicts the proposed local density bound under Gromov’s homological definition of spanning.

## Source question

Does the visual length of the ideal boundary bound the local density at every point of a spanning minimal variety?

## Formal statement

**Conditional Lean result.** The following inputs are assumed: the surface and area properties of the hyperbolic model and a homotopy-invariant homology functor vanishing on a point.

Gromov's §8.3 expectation that (8.1) holds for every spanning minimal variety fails in H³. At a transverse crossing of an explicit spherical catenoid and its reflection, the closed union with a plane has local density two and normalized visual length below two. Lean checks the cutoff point, density addition, visual projection and the homological spanning argument from stated classical surface and measure facts.

## References and verification

[Mikhail Gromov (1983), Section 8.3](https://doi.org/10.4310/jdg/1214509283) · §8.3, printed p. 109, referring to Eq. (8.1) on p. 107

[Research note](evidence/20261204-gromov-visual-density-counterexample.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/Geometry/VisualDensity/Result.lean#L105) · [Reference statement](../../lean/ComparatorChallenges/VisualDensity.lean)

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
@misc{NTMath:gromov-1983-visual-density,
  author = {Tariq, Najam},
  title = {{Local density can exceed visual length in hyperbolic three-space}},
  year = {2026},
  month = dec,
  date = {2026-12-04},
  howpublished = {Mathematics, manuscript 004},
  note = {najam-tariq/math, preprints/gromov-1983-visual-density/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-004) · [All papers](../)
