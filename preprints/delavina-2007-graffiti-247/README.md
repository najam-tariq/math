# [Total domination and path covers: a counterexample to Graffiti.pc 247](paper.pdf)

Najam Tariq · December 3, 2026

**054 · Graph theory · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/total-domination.pdf) · [Summary TeX](../../reasoning_traces/total-domination.tex) · [Formal scope](../../lean/docs/054.md)

## Abstract

A connected regular graph can have total domination number less than twice its path-cover number. We join four almost complete graphs to a common hub, obtaining an eight-regular graph on 37 vertices. Direct domination estimates give total domination number five, while removing the hub and joining Hamiltonian paths gives path-cover number three. The argument extends to a family with a variable number of blocks.

## Source question

Is the total domination number of every connected regular graph at least twice its path-cover number?

## Formal statement

Refutation of the exact Graffiti.pc 247 inequality on a connected 8-regular 37-vertex graph. The formalization proves exact total domination number 5 and exact ordinary path-cover number 3, using a reusable hub-cut lemma.

## References and verification

[DeLaViña (2007), Graffiti.pc 247](https://www.uhd.edu/documents/academics/sciences/total-dom-2007.pdf) · Conjecture 247 (2007)

[Research note](evidence/PROOF.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/GraphTheory/Graffiti247.lean#L86) · [Reference statement](../../lean/ComparatorChallenges/Graffiti247.lean)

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
@misc{NTMath:delavina-2007-graffiti-247,
  author = {Tariq, Najam},
  title = {{Total domination and path covers: a counterexample to Graffiti.pc 247}},
  year = {2026},
  month = dec,
  date = {2026-12-03},
  howpublished = {Mathematics, manuscript 054},
  note = {najam-tariq/math, preprints/delavina-2007-graffiti-247/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-054) · [All papers](../)
