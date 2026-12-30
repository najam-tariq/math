# [Arbitrarily many cascade windows in Watts’s threshold model](paper.pdf)

Najam Tariq · December 5, 2026

**028 · Network science · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/cascade-windows.pdf) · [Summary TeX](../../reasoning_traces/cascade-windows.tex) · [Formal scope](../../lean/docs/028.md)

## Abstract

The transition equation for a Poisson random graph need not have only two positive roots or none. A smooth threshold law can produce exactly two cascade windows, and a family of laws gives any prescribed positive number. A Poisson tail representation controls the crossings. We also distinguish the probabilities of a large cascade from a uniform seed on the two sides of each transition.

## Source question

As mean degree varies, must the cascade equation have either two positive transition points or none?

## Formal statement

Lean refutes Watts’s two-or-none prediction for Eq. (5), proves exactly two windows for the explicit witness, and constructs exactly r windows and 2r simple roots for every r ≥ 1. The strict regimes are proved for the actual finite marked binomial graph: below R_f(z)=1 the probability of a linear-sized cascade from one uniform seed tends to zero; above it the probability is bounded away from zero for some positive fraction.

## References and verification

[Duncan Watts (2002), equation 5](https://snap.stanford.edu/class/cs224w-readings/watts02randomnetworks.pdf#page=3) · p. 5768, author expectation immediately after Eq. (5)

[Research note](evidence/20261205-ten-distinct-papers-watts-many-cascade-windows.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/NetworkScience/CascadeWindows.lean#L56) · [Reference statement](../../lean/ComparatorChallenges/CascadeWindows.lean)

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
@misc{NTMath:watts-2002-disconnected-cascade-windows,
  author = {Tariq, Najam},
  title = {{Arbitrarily many cascade windows in Watts’s threshold model}},
  year = {2026},
  month = dec,
  date = {2026-12-05},
  howpublished = {Mathematics, manuscript 028},
  note = {najam-tariq/math, preprints/watts-2002-disconnected-cascade-windows/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-028) · [All papers](../)
