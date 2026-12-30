# [Superexponential decay of separable-state volume in balanced dimensions](paper.pdf)

Najam Tariq · December 5, 2026

**022 · Quantum information · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/separable-states.pdf) · [Summary TeX](../../reasoning_traces/separable-states.tex) · [Formal scope](../../lean/docs/022.md)

## Abstract

For a uniform simplex spectrum and an independent Haar eigenbasis, we bound the probability that a bipartite quantum state is separable. In balanced dimensions its negative logarithm grows at least on the order of the total dimension times its logarithm. We split the spectrum according to the flatness of its tail and use a separating observable in the nonflat case. This rules out a finite exponential rate under the specified sampling law.

## Source question

Does the separable-state probability have a finite exponential decay rate in the total dimension under uniform simplex and Haar sampling?

## Formal statement

Complete refutation of a finite exponential law for separable-state volume under the original independent uniform simplex and full Haar sampling. Lean proves that the balanced negative log rate tends to infinity, the explicit upper bound and power-of-two lower bound, both same-dimension comparisons, and the separate exponential PPT lower bound and gap. The concentration estimate for the actual probes is proved internally by positive polynomial convolution on special-unitary Haar and the scalar-phase transfer.

## References and verification

[Życzkowski and collaborators (1998), separable-state volume](https://chaos.if.uj.edu.pl/~karol/pdf/ZHSL98.pdf#page=2) · p. 884 explicit conjecture and §II measure; p. 889 §VI exponential-law context

[Research note](evidence/20261205-new-1001-zyczkowski-separable-rate-proof.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/QuantumInformation/LocalRanks/Statement.lean#L78) · [Reference statement](../../lean/ComparatorChallenges/LocalRanks.lean)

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
@misc{NTMath:zyczkowski-horodecki-sanpera-lewenstein-1998-separable-volume-rate,
  author = {Tariq, Najam},
  title = {{Superexponential decay of separable-state volume in balanced dimensions}},
  year = {2026},
  month = dec,
  date = {2026-12-05},
  howpublished = {Mathematics, manuscript 022},
  note = {najam-tariq/math, preprints/zyczkowski-horodecki-sanpera-lewenstein-1998-separable-volume-rate/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-022) · [All papers](../)
