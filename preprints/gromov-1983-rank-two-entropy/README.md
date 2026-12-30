# [Vanishing rank-two entropy at fixed volume in Gromov’s conjecture](paper.pdf)

Najam Tariq · December 4, 2026

**003 · Geometry · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/rank-two-entropy.pdf) · [Summary TeX](../../reasoning_traces/rank-two-entropy.tex) · [Formal scope](../../lean/docs/003.md)

## Abstract

Gromov proposed a positive lower bound for volume-normalized higher-rank entropy. We rescale the two factors of a fixed product of a hyperbolic surface and a closed hyperbolic three-manifold in opposite directions. The volume stays constant, but the cost of each product of closed geodesics increases. Counting their geometric images gives rank-two entropy tending to zero along degree-one maps to a fixed target.

## Source question

Does fixed ambient volume force a positive lower bound on rank-two entropy for degree-one maps to a fixed target?

## Formal statement

**Conditional Lean result.** The following inputs are assumed: the hyperbolic factor data and product model, including the covering, first-variation, volume and geodesic-count identifications.

Gromov's positive volume-normalized rank-two entropy lower bound fails for the degree-one identity maps from rescaled metrics on a fixed product of closed hyperbolic manifolds of dimensions two and three. Lean checks all rank-two subgroups, stationarity concentration, orbit packing, the geometric-image count and the entropy upper bound C/j at constant ambient volume. The classical hyperbolic and covering-space identifications are the explicit geometric inputs.

## References and verification

[Mikhail Gromov (1983), Section 7.4](https://doi.org/10.4310/jdg/1214509283) · §7.4, Conjecture

[Research note](evidence/20261204-gromov-flat-entropy-counterexample.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/Geometry/RankTwoEntropy/Entropy.lean#L257) · [Reference statement](../../lean/ComparatorChallenges/RankTwoEntropy.lean)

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
@misc{NTMath:gromov-1983-rank-two-entropy,
  author = {Tariq, Najam},
  title = {{Vanishing rank-two entropy at fixed volume in Gromov’s conjecture}},
  year = {2026},
  month = dec,
  date = {2026-12-04},
  howpublished = {Mathematics, manuscript 003},
  note = {najam-tariq/math, preprints/gromov-1983-rank-two-entropy/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-003) · [All papers](../)
