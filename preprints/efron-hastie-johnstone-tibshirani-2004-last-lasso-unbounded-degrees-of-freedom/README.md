# [Unbounded degrees of freedom at the last two-variable Lasso fit](paper.pdf)

Najam Tariq · December 5, 2026

**046 · Statistics and learning · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/last-lasso-knot.pdf) · [Summary TeX](../../reasoning_traces/last-lasso-knot.tex) · [Formal scope](../../lean/docs/046.md)

## Abstract

The last Lasso knot with two nonzero coefficients can have arbitrarily large covariance degrees of freedom. For a full-rank design with four centered predictors, two neighboring response regions select different affine fits. Their jump has a nonzero normal component. Gaussian means approaching the switching plane give an unbounded covariance ratio although ties have probability zero. A finite example exceeds 25,000 degrees of freedom.

## Source question

Can the covariance degrees of freedom at the last Lasso knot of a given model size be estimated by the number of nonzero predictors?

## Formal statement

The exact globally measurable last Lasso knot with two nonzero coefficients gives covariance degrees of freedom above 25,000 and unbounded divergence in the archived Gaussian family. Lean checks generic distinctness of the archived knot events, the open neighborhood of full-rank designs and means, exact selection for every experiment in that neighborhood, and invariance under rescaling the noise to unit standard deviation.

## References and verification

[Efron, Hastie, Johnstone and Tibshirani (2004), Section 4](https://doi.org/10.1214/009053604000000067) · Printed p. 426, §4, immediately before §4.1; the displayed approximation at the last Lasso model of size k; Gaussian model and covariance Eq. (4.4) on pp. 423–424

[Research note](evidence/20261205-phase-c-harder-ten-efron-lars-unbounded-df.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/StatisticsAndLearning/LeastAngleRegression/RobustWitness.lean#L24) · [Reference statement](../../lean/ComparatorChallenges/LeastAngleRegression.lean)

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
@misc{NTMath:efron-hastie-johnstone-tibshirani-2004-last-lasso-unbounded-degrees-of-freedom,
  author = {Tariq, Najam},
  title = {{Unbounded degrees of freedom at the last two-variable Lasso fit}},
  year = {2026},
  month = dec,
  date = {2026-12-05},
  howpublished = {Mathematics, manuscript 046},
  note = {najam-tariq/math, preprints/efron-hastie-johnstone-tibshirani-2004-last-lasso-unbounded-degrees-of-freedom/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-046) · [All papers](../)
