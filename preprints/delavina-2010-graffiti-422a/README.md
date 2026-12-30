# [Independent domination and maximum degree: Graffiti.pc 422a](paper.pdf)

Najam Tariq · December 3, 2026

**055 · Graph theory · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/maximum-degree-cliques.pdf) · [Summary TeX](../../reasoning_traces/maximum-degree-cliques.tex) · [Formal scope](../../lean/docs/055.md)

## Abstract

We give a connected 32-vertex graph whose maximum-degree vertices form an independent set. Deleting them leaves three cliques, yet the original graph needs four vertices in every independent dominating set. The added vertices encode binary triples. Each choice of one vertex per clique leaves a matching triple undominated, which accounts for the gap in the proposed bound.

## Source question

Does the proposed bound on independent domination hold when the maximum-degree vertices form an independent set?

## Formal statement

Refutation of the exact Graffiti.pc 422a maximum-degree bound, on the recorded connected 32-vertex graph. Its independent domination number is 4 while the right-hand side is 3.

Related: [056 · The high-degree version](../delavina-2010-graffiti-422c/README.md).

## References and verification

[DeLaViña (2010), Graffiti.pc 422a](https://www.uhd.edu/documents/academics/sciences/dpw-cn2011.pdf) · Graffiti.pc 422a; paper Conjecture 2.3

[Research note](evidence/PROOF.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/GraphTheory/Graffiti422A.lean#L50) · [Reference statement](../../lean/ComparatorChallenges/Graffiti422A.lean)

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
@misc{NTMath:delavina-2010-graffiti-422a,
  author = {Tariq, Najam},
  title = {{Independent domination and maximum degree: Graffiti.pc 422a}},
  year = {2026},
  month = dec,
  date = {2026-12-03},
  howpublished = {Mathematics, manuscript 055},
  note = {najam-tariq/math, preprints/delavina-2010-graffiti-422a/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-055) · [All papers](../)
