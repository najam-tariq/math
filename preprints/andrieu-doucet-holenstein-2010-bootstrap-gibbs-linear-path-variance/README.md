# [Linear growth of normalized asymptotic variance in a bootstrap particle filter](paper.pdf)

Najam Tariq · December 5, 2026

**036 · Statistics and learning · Restricted theorem**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/path-variance.pdf) · [Summary TeX](../../reasoning_traces/path-variance.tex) · [Formal scope](../../lean/docs/036.md)

## Abstract

For a finite-state bootstrap filter with conditional Gibbs updates, we study the limit of the particle count times the conditional variance, first fixing the observation horizon. The worst such normalized asymptotic variance over joint tests bounded by one grows linearly in the horizon almost surely. An indicator of the first hidden bit attains this order. The raw variance of each bounded empirical estimate is at most one.

## Source question

Must the normalized asymptotic variance of a joint parameter and path estimate grow faster than linearly in the observation horizon?

## Formal statement

For the specified bootstrap filter with conditional Gibbs updates, first fix the horizon and take the limit of the particle count times the conditional variance. The worst normalized asymptotic variance over joint tests bounded in absolute value by one grows linearly in the horizon almost surely. The raw variance is at most 1. The lower bound uses the first hidden bit.

## References and verification

[Andrieu, Doucet and Holenstein (2010), authors’ reply](https://www.stats.ox.ac.uk/~doucet/andrieu_doucet_holenstein_PMCMC.pdf#page=70) · Authors’ reply, printed p. 338 (PDF p. 70), near Figure 23

[Research note](evidence/20261205-ten-distinct-papers-pmcmc-variance-linear-proof.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/StatisticsAndLearning/GibbsFilter/Main.lean#L45) · [Reference statement](../../lean/ComparatorChallenges/GibbsFilter.lean)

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
@misc{NTMath:andrieu-doucet-holenstein-2010-bootstrap-gibbs-linear-path-variance,
  author = {Tariq, Najam},
  title = {{Linear growth of normalized asymptotic variance in a bootstrap particle filter}},
  year = {2026},
  month = dec,
  date = {2026-12-05},
  howpublished = {Mathematics, manuscript 036},
  note = {najam-tariq/math, preprints/andrieu-doucet-holenstein-2010-bootstrap-gibbs-linear-path-variance/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-036) · [All papers](../)
