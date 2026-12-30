# [Failure of asymptotic area minimization in hyperbolic three-space](paper.pdf)

Najam Tariq · December 4, 2026

**006 · Geometry · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/asymptotic-area.pdf) · [Summary TeX](../../reasoning_traces/asymptotic-area.tex) · [Formal scope](../../lean/docs/006.md)

## Abstract

We exhibit a smooth embedded minimal surface whose area in large balls is asymptotically three times that of a competitor with exactly the same truncated boundary. Two catenoids with different waists share the same ideal circles. Pairing their nearby boundary curves by thin annuli preserves all six finite boundary circles while removing most of the area. The surface satisfies the stipulated growth condition.

## Source question

Does the stated growth condition force a spanning minimal surface to minimize area asymptotically among competitors with the same truncated boundary?

## Formal statement

**Conditional Lean result.** The following inputs are assumed: the classical geometric input for the hyperbolic catenoids, including minimality, boundary behavior and area formulas.

Gromov’s §8.3 expectation on p. 110 fails: a closed smooth spanning minimal two-variety in H³ satisfies the growth condition (1), but the area ratio to an exact-boundary competitor tends to three, refuting (2). Lean checks the equal openings, disjointness, cutoff uniqueness, exact six circles, annulus containment and area limits from stated classical geometric inputs.

## References and verification

[Mikhail Gromov (1983), Section 8.3](https://doi.org/10.4310/jdg/1214509283) · §8.3, explicit parenthetical expectation immediately following conditions (1) and (2)

[Research note](evidence/20261204-gromov-asymptotic-minimization-counterexample.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/Geometry/AsymptoticArea/Result.lean#L141) · [Reference statement](../../lean/ComparatorChallenges/AsymptoticArea.lean)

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
@misc{NTMath:gromov-1983-asymptotic-area,
  author = {Tariq, Najam},
  title = {{Failure of asymptotic area minimization in hyperbolic three-space}},
  year = {2026},
  month = dec,
  date = {2026-12-04},
  howpublished = {Mathematics, manuscript 006},
  note = {najam-tariq/math, preprints/gromov-1983-asymptotic-area/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-006) · [All papers](../)
