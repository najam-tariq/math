# [Independent domination above half degree: Graffiti.pc 422c](paper.pdf)

Najam Tariq · December 3, 2026

**056 · Graph theory · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/high-degree-cliques.pdf) · [Summary TeX](../../reasoning_traces/high-degree-cliques.tex) · [Formal scope](../../lean/docs/056.md)

## Abstract

We construct a connected graph on 49 vertices in which the six vertices of degree greater than half the order form an independent set. Removing them leaves two disjoint cliques. The vertices of the two cliques have degree 24, just below the threshold. A count of compatible class labels gives independent domination number three rather than the predicted upper bound two.

## Source question

Does the proposed independent domination bound hold when the vertices of degree greater than half the order span no edges?

## Formal statement

Refutation of the exact Graffiti.pc 422c high-degree induced maximum-degree bound, on the recorded connected 49-vertex graph. Its independent domination number is 3 while the right-hand side is 2.

Related: [055 · The maximum-degree version](../delavina-2010-graffiti-422a/README.md).

## References and verification

[DeLaViña (2010), Graffiti.pc 422c](https://www.uhd.edu/documents/academics/sciences/dpw-cn2011.pdf) · Graffiti.pc 422c; paper Conjecture 2.7

[Research note](evidence/PROOF.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/GraphTheory/Graffiti422C.lean#L52) · [Reference statement](../../lean/ComparatorChallenges/Graffiti422C.lean)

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
@misc{NTMath:delavina-2010-graffiti-422c,
  author = {Tariq, Najam},
  title = {{Independent domination above half degree: Graffiti.pc 422c}},
  year = {2026},
  month = dec,
  date = {2026-12-03},
  howpublished = {Mathematics, manuscript 056},
  note = {najam-tariq/math, preprints/delavina-2010-graffiti-422c/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-056) · [All papers](../)
