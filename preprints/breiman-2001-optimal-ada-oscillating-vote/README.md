# [A nonconvergent AdaBoost vote with weight-dependent tie breaking](paper.pdf)

Najam Tariq · December 5, 2026

**030 · Statistics and learning · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/oscillating-vote.pdf) · [Summary TeX](../../reasoning_traces/oscillating-vote.tex) · [Formal scope](../../lean/docs/030.md)

## Abstract

We construct a deterministic, weight-dependent rule for breaking ties among exact minimizers of the weighted training error in AdaBoost. With a uniform start on 64 points and twelve fixed stumps, the normalized vote has subsequential limits of one third and two thirds. A polynomial statistic of the empirical weight distribution also fails to converge. The construction does not address fixed tie orders or unique minimizers.

## Source question

Does exact minimization of weighted training error force the normalized AdaBoost vote to converge?

## Formal statement

The example uses a specially constructed deterministic tie-breaking rule that depends on the current weights. Starting uniformly on 64 points, it chooses an exact minimizer among twelve fixed stumps at every round. The vote has subsequential limits 1/3 and 2/3; the polynomial weight averages have limits −1/6 and +1/6 along subsequences. There is no invariant subsequential empirical probability. Neither a fixed tie order nor unique minimizers are covered.

## References and verification

[Leo Breiman (2001), Section 7](https://www.eecis.udel.edu/~shatkay/Course/papers/BreimanRandomForests2001.pdf#page=16) · §7, printed p. 20, operator conjecture and vote-limit paragraph following Eq. (10)

[Research note](evidence/20261205-ten-distinct-papers-breiman-optimal-ada-disproof.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/StatisticsAndLearning/AdaBoost.lean#L10) · [Reference statement](../../lean/ComparatorChallenges/AdaBoost.lean)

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
@misc{NTMath:breiman-2001-optimal-ada-oscillating-vote,
  author = {Tariq, Najam},
  title = {{A nonconvergent AdaBoost vote with weight-dependent tie breaking}},
  year = {2026},
  month = dec,
  date = {2026-12-05},
  howpublished = {Mathematics, manuscript 030},
  note = {najam-tariq/math, preprints/breiman-2001-optimal-ada-oscillating-vote/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-030) · [All papers](../)
