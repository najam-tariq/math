# [Wider ReLU networks can increase both effective model complexity and test error](paper.pdf)

Najam Tariq · December 5, 2026

**033 · Statistics and learning · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/effective-complexity.pdf) · [Summary TeX](../../reasoning_traces/effective-complexity.tex) · [Formal scope](../../lean/docs/033.md)

## Abstract

On a fixed continuous distribution with symmetric label noise, making a ridge-trained ReLU network wider increases its effective model complexity and worsens its independent test error. A cell occupancy calculation distinguishes the cells seen by training observations from those encountered by new data. The reversal persists far beyond interpolation and for any fixed positive fractional increase in width.

## Source question

Far beyond interpolation, must a perturbation that raises effective model complexity improve independent test performance?

## Formal statement

On one fixed continuous two-interval distribution with symmetric label noise, the ridge-trained ReLU classifiers have strictly higher actual EMC and strictly worse independent test error after a width increase. Both EMC-to-sample-size ratios can diverge. The same reversal holds for any fixed positive fractional increase in width.

## References and verification

[Nakkiran and collaborators (2020), Hypothesis 1](https://openreview.net/pdf?id=B1g5sA4twr#page=3) · Original printed p. 3, §2, Definition 1 and Hypothesis 1, over-parameterized clause; authors call it a conjecture on p. 1

[Research note](evidence/20261205-ten-distinct-papers-nakkiran-emc-disproof.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/StatisticsAndLearning/Interpolation/MainReversal.lean#L110) · [Reference statement](../../lean/ComparatorChallenges/Interpolation.lean)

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
@misc{NTMath:nakkiran-et-al-2020-overparameterized-emc-reversal,
  author = {Tariq, Najam},
  title = {{Wider ReLU networks can increase both effective model complexity and test error}},
  year = {2026},
  month = dec,
  date = {2026-12-05},
  howpublished = {Mathematics, manuscript 033},
  note = {najam-tariq/math, preprints/nakkiran-et-al-2020-overparameterized-emc-reversal/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-033) · [All papers](../)
