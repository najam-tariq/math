# [Weighted clique sparsifiers below the fixed-degree Ramanujan ratio](paper.pdf)

Najam Tariq · December 4, 2026

**005 · Graph algorithms · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/weighted-subdivisions.pdf) · [Summary TeX](../../reasoning_traces/weighted-subdivisions.tex) · [Formal scope](../../lean/docs/005.md)

## Abstract

The proposed fixed-degree lower bound for weighted sparsification fails at average degree 6000/2999. We subdivide every edge of a cubic expander and reduce the weights at the two ends of each path. A comparison of the path energy with the spectral gap of the base graph gives a uniform approximation factor below the predicted ratio, for connected simple graphs of arbitrarily large order.

## Source question

Must every weighted clique sparsifier of a fixed average degree obey the proposed Ramanujan lower bound?

## Formal statement

**Conditional Lean result.** The following inputs are assumed: the Marcus–Spielman–Srivastava good-signing theorem for finite connected cubic graphs.

The exact fixed-degree hypothesis fails at ordinary average degree 6000/2999. Lean proves the unbounded cubic tower by two-sheet lifts from the published degree-three good-signing theorem of Marcus–Spielman–Srivastava, then checks the connected positive-weight subdivisions and a uniform clique approximation factor 35,792,000 below the conjectured ratio. No unbounded graph family is assumed as input.

## References and verification

[Batson, Spielman and Srivastava (2009)](https://doi.org/10.1145/1536414.1536451) · Explicit conjecture referring to Eq. (2), immediately before Proposition 4.2

[Research note](evidence/20261204-batson-spielman-srivastava-subdivision-counterexample.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/GraphAlgorithms/FixedDegree/Tower.lean#L169) · [Reference statement](../../lean/ComparatorChallenges/FixedDegree.lean)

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
@misc{NTMath:batson-spielman-srivastava-2009-fixed-degree,
  author = {Tariq, Najam},
  title = {{Weighted clique sparsifiers below the fixed-degree Ramanujan ratio}},
  year = {2026},
  month = dec,
  date = {2026-12-04},
  howpublished = {Mathematics, manuscript 005},
  note = {najam-tariq/math, preprints/batson-spielman-srivastava-2009-fixed-degree/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-005) · [All papers](../)
