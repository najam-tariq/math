# [A stationary preimage obstructs a proposed Feigenbaum scaling example](paper.pdf)

Najam Tariq · December 6, 2026

**052 · Dynamical systems · Obstruction**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/stationary-preimage.pdf) · [Summary TeX](../../reasoning_traces/stationary-preimage.tex) · [Formal scope](../../lean/docs/052.md)

## Abstract

A self-similar return construction gives different spatial scales for maps with exactly quadratic maxima. We show that every map in the specified parameter interval also has a stationary preimage of its critical point. The resulting flatness survives at the scaled first hits and defeats two proposed coordinate repairs. These maps therefore do not establish a counterexample to the original spatial universality claim.

## Source question

Do the two return scales refute spatial universality when the forward derivative must be nonzero at the right preimage?

## Formal statement

For every parameter from 0.249 to 0.25 inclusive, the forward map has zero derivative at the right preimage of its critical point. The quadratic drop quotient of the second iterate there is zero. Flatness persists at scaled first hits and defeats both specified coordinate repairs. No vanishing derivative of the inverse is asserted.

Related: [047 · Parameter scaling at quadratic tangency](../feigenbaum-1978-multiplicative-parameter-quadratic-tangency/README.md).

## References and verification

[Mitchell Feigenbaum (1978), spatial scaling](https://sites.math.rutgers.edu/~zeilberg/Bio21/MF78.pdf#page=12) · Printed pp. 35, 46–47, spatial universality at fixed critical order; p. 31, inverse-image slopes; p. 49, parameter selection.

[Scope correction](evidence/20261206-phase-d-frontier-ten-feigenbaum-first-zero-and-scope.md) · [Earlier draft](evidence/20261206-phase-d-frontier-ten-feigenbaum-exact-quadratic-tip.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/DynamicalSystems/SpatialUniversality/SpatialObstruction.lean#L73) · [Reference statement](../../lean/ComparatorChallenges/SpatialUniversality.lean)

## Additional evidence

- [Return pairing](evidence/20261206-phase-d-frontier-ten-feigenbaum-return-pairing.md)
- [Rational pieces](evidence/20261206-phase-d-frontier-ten-feigenbaum-rational-piece-obstruction.md)
- [Coordinate change](evidence/20261206-phase-d-frontier-ten-feigenbaum-gap-power-coordinate.md)
- [Coding obstruction](evidence/20261206-phase-d-frontier-ten-feigenbaum-mobius-coding-branch.md)
- [Height estimate](evidence/20261206-phase-d-frontier-ten-feigenbaum-height-protection-limit.md)
- [Coordinate obstruction](evidence/20261206-phase-d-frontier-ten-feigenbaum-conjugacy-obstruction.md)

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
@misc{NTMath:feigenbaum-1978-spatial-universality,
  author = {Tariq, Najam},
  title = {{A stationary preimage obstructs a proposed Feigenbaum scaling example}},
  year = {2026},
  month = dec,
  date = {2026-12-06},
  howpublished = {Mathematics, manuscript 052},
  note = {najam-tariq/math, preprints/feigenbaum-1978-spatial-universality/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-052) · [All papers](../)
