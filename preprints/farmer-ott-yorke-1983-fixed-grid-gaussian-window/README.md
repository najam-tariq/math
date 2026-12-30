# [Failure of a Gaussian information window for generalized baker maps](paper.pdf)

Najam Tariq · December 5, 2026

**045 · Dynamical systems · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/gaussian-window.pdf) · [Summary TeX](../../reasoning_traces/gaussian-window.tex) · [Formal scope](../../lean/docs/045.md)

## Abstract

We compare information in actual square-grid cells with the Gaussian approximation proposed by Farmer, Ott and Yorke. Stopping cylinders control the discretization error for generalized baker maps. A cubic discrepancy in the rate function produces a bin inside the stipulated window whose probability is much larger than the prediction, even using the grid’s actual mean and variance. The result concerns relative error, rather than weak convergence.

## Source question

Does a Gaussian with the grid’s measured mean and variance give the predicted relative probabilities throughout the proposed window?

## Formal statement

Farmer–Ott–Yorke Conjecture 4 fails inside Eq. (28) on an open, dense, full-measure set of separated generalized-baker parameters. Lean constructs the globally invertible planar baker, proves attraction to the compact invariant set and proves that its ergodic law is obtained from time averages on a positive-area open annulus. For the same law, the actual square-grid information bins beat the Gaussian with their actual mean and variance at all sufficiently small meshes.

## References and verification

[Farmer, Ott and Yorke (1983), Conjecture 4](https://doi.org/10.1016/0167-2789(83)90125-2) · Printed p. 170, Conjecture 4; relative Gaussian approximation of Eqs. (26)–(28), printed p. 169

[Research note](evidence/20261205-phase-c-harder-ten-foy-gaussian-window-disproof.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/DynamicalSystems/InformationDimension/Conjecture4.lean#L21) · [Reference statement](../../lean/ComparatorChallenges/InformationDimension.lean)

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
@misc{NTMath:farmer-ott-yorke-1983-fixed-grid-gaussian-window,
  author = {Tariq, Najam},
  title = {{Failure of a Gaussian information window for generalized baker maps}},
  year = {2026},
  month = dec,
  date = {2026-12-05},
  howpublished = {Mathematics, manuscript 045},
  note = {najam-tariq/math, preprints/farmer-ott-yorke-1983-fixed-grid-gaussian-window/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-045) · [All papers](../)
