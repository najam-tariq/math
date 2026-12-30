# [Two cliques and a hub prevent almost-sure pulse synchronization](paper.pdf)

Najam Tariq · December 5, 2026

**037 · Dynamical systems · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/pulse-synchronization.pdf) · [Summary TeX](../../reasoning_traces/pulse-synchronization.tex) · [Formal scope](../../lean/docs/037.md)

## Abstract

A connected graph of fourteen identical pulse-coupled oscillators need not synchronize for almost every choice of initial phases. Under the instantaneous cascade rule with complete reset, the event dynamics admit a contracting three-event return map. Strict recruitment inequalities put an open set of initial states into its basin. The two cliques continue to fire separately at arbitrarily late physical times.

## Source question

Do identical pulse-coupled oscillators on every connected graph eventually fire in unison from almost every initial phase?

## Formal statement

The exact connected clique-and-hub system defeats the source’s almost-all initial-phase prediction under its immediate cascade with complete reset. Lean checks the actual leaky flow, saturated positive pulses, the three-event return map, a positive-measure open basin of 14-dimensional phase data, and proper histories at arbitrarily late physical times.

## References and verification

[Mirollo and Strogatz (1990), Section 4.2.1](https://doi.org/10.1137/0150098) · §4.2.1, printed p. 1660; permitted immediate induced-firing convention, p. 1654

[Research note](evidence/20261205-phase-c-harder-ten-mirollo-strogatz-clique-hub-disproof.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/DynamicalSystems/Synchronization/Statement.lean#L16) · [Reference statement](../../lean/ComparatorChallenges/Synchronization.lean)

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
@misc{NTMath:mirollo-strogatz-1990-clique-hub,
  author = {Tariq, Najam},
  title = {{Two cliques and a hub prevent almost-sure pulse synchronization}},
  year = {2026},
  month = dec,
  date = {2026-12-05},
  howpublished = {Mathematics, manuscript 037},
  note = {najam-tariq/math, preprints/mirollo-strogatz-1990-clique-hub/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-037) · [All papers](../)
