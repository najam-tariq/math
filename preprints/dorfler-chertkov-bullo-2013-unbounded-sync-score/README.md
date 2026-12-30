# [Stable synchronization with unbounded linear stress on degree-three graphs](paper.pdf)

Najam Tariq · December 5, 2026

**032 · Network science · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/synchronization-score.pdf) · [Summary TeX](../../reasoning_traces/synchronization-score.tex) · [Formal scope](../../lean/docs/032.md)

## Abstract

We construct unweighted networks of maximum degree three with bounded frequencies and stable cohesive synchronized states whose linear stress grows as the square root of the network size. Repeated phase drops cancel while their sine flows accumulate. On the same graph another frequency vector has exactly the same linear score but no synchronized state. The score alone cannot supply an exact threshold.

## Source question

Can a bounded scalar threshold on the linear stress characterize synchronization for arbitrary networks?

## Formal statement

The literal simple unweighted degree-three family gives bounded frequencies, stable cohesive states with scores of order √n, and an exactly equal-score frequency vector with no synchronized state. Lean checks the source threshold negation, the universal order bound, and persistence of stable equilibria and high scores under the stated local perturbations.

## References and verification

[Dörfler, Chertkov and Bullo (2013), synchronization threshold](https://cdanfort.w3.uvm.edu/csc-reading-group/dorfler-pnas-2013.pdf#page=6) · Discussion and Conclusions, printed p. 2010, second explicit conjecture

[Research note](evidence/20261205-ten-distinct-papers-dcb-sync-disproof.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/NetworkScience/SynchronizationScore/Statement.lean#L50) · [Reference statement](../../lean/ComparatorChallenges/SynchronizationScore.lean)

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
@misc{NTMath:dorfler-chertkov-bullo-2013-unbounded-sync-score,
  author = {Tariq, Najam},
  title = {{Stable synchronization with unbounded linear stress on degree-three graphs}},
  year = {2026},
  month = dec,
  date = {2026-12-05},
  howpublished = {Mathematics, manuscript 032},
  note = {najam-tariq/math, preprints/dorfler-chertkov-bullo-2013-unbounded-sync-score/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-032) · [All papers](../)
