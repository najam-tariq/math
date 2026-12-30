# [A counterexample to the Mumford–Shah gradient threshold for cracks](paper.pdf)

Najam Tariq · December 5, 2026

**025 · Analysis · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/crack-support.pdf) · [Summary TeX](../../reasoning_traces/crack-support.tex) · [Formal scope](../../lean/docs/025.md)

## Abstract

One fixed smooth datum on the unit square contradicts the proposed location rule for optimal cracks at large finite fidelity. On a sequence of dyadic scales, constraining cracks to the predicted region raises the energy infimum strictly. Slice estimates detect the cost of avoiding a narrow notch, and a planar replacement realizes the improvement. The comparison does not assume the existence of a minimizing pair.

## Source question

Can an optimal crack be confined to the region where the squared gradient of the given datum is above the proposed threshold?

## Formal statement

Complete kernel-checked counterexample to the finite-parameter crack-support clause of Mumford–Shah §7, p. 641, in the archived finite-arc class. One fixed smooth datum on the unit square gives a strict gap between the unrestricted global energy infimum and the infimum restricted to cracks with squared gradient at least one, at all sufficiently late dyadic fidelity scales with μν/2=1. Lean verifies the ordinary planar splice and a uniform energy improvement of at least η/(200μ), without assuming that either infimum is attained.

## References and verification

[Mumford and Shah (1989), Section 7](https://www.dam.brown.edu/people/mumford/vision/papers/1989c--Mumford-Shah-Wiley.pdf#page=65) · §7, p. 641, predictive support clause in the paragraph after Figure 23; ν∞=μν/2 from §6

[Research note](evidence/20261205-ten-distinct-papers-mumford-shah-support-disproof.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/Analysis/CrackSupport/SpliceConstruction.lean#L185) · [Reference statement](../../lean/ComparatorChallenges/CrackSupport.lean)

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
@misc{NTMath:mumford-shah-1989-crack-support-p641,
  author = {Tariq, Najam},
  title = {{A counterexample to the Mumford–Shah gradient threshold for cracks}},
  year = {2026},
  month = dec,
  date = {2026-12-05},
  howpublished = {Mathematics, manuscript 025},
  note = {najam-tariq/math, preprints/mumford-shah-1989-crack-support-p641/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-025) · [All papers](../)
