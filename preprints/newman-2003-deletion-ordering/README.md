# [Targeted and random deletion reverse network robustness rankings](paper.pdf)

Najam Tariq · December 5, 2026

**026 · Network science · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/deletion-order.pdf) · [Summary TeX](../../reasoning_traces/deletion-order.tex) · [Formal scope](../../lean/docs/026.md)

## Abstract

Two networks with the same degree distribution can have opposite robustness rankings under targeted and uniform deletion. In an explicit assortativity family, the assortative ensemble withstands more removal by initial degree but less uniform removal. Exact branching comparisons give strict survival and extinction regimes. The finite graph analysis transfers them to the specified matching and simple-graph laws.

## Source question

If an assortative network is more robust under targeted deletion, must it also be more robust to uniform deletion?

## Formal statement

Lean proves the opposite threshold orders in the source equations and all four finite phase comparisons at exact deletion counts in the Eq. (29) matching and direct simple-graph laws, for both the compatible fixed degree populations and independently sampled initial degrees on even populations. It also checks the four exact-count comparisons in the prescribed incidence-table matching law.

## References and verification

[Mark Newman (2003), Sections III C and IV](https://pdodds.w3.uvm.edu/research/papers/others/2003/newman2003e.pdf#page=11) · §III C, 026126-10, and §IV, 026126-11; comparison based on degree before removal as in reference note 68; general family from eqs. (35)–(36)

[Research note](evidence/20261205-ten-distinct-papers-newman-mixing-disproof.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/NetworkScience/DeletionOrdering/SampledExactReversal.lean#L135) · [Reference statement](../../lean/ComparatorChallenges/DeletionOrdering.lean)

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
@misc{NTMath:newman-2003-deletion-ordering,
  author = {Tariq, Najam},
  title = {{Targeted and random deletion reverse network robustness rankings}},
  year = {2026},
  month = dec,
  date = {2026-12-05},
  howpublished = {Mathematics, manuscript 026},
  note = {najam-tariq/math, preprints/newman-2003-deletion-ordering/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-026) · [All papers](../)
