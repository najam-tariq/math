# [A degree-four counterexample to equality for minimum maximal matchings](paper.pdf)

Najam Tariq · December 3, 2026

**067 · Graph theory · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/matching-equality.pdf) · [Summary TeX](../../reasoning_traces/matching-equality.tex) · [Formal scope](../../lean/docs/067.md)

## Abstract

We give a connected four-regular graph on 24 vertices that contains the proposed spanning pattern for equality but admits a maximal matching of size ten instead of eleven. Three modified complete bipartite blocks provide the graph. The four vertices left unmatched are independent, which certifies maximality. This example concerns the equality clause, for which an earlier cubic counterexample is also known.

## Source question

Does the proposed spanning pattern force equality in the bound for the smallest maximal matching?

## Formal statement

Refutation of the equality characterization in Baste–Fürst–Henning–Mohr–Rautenbach Conjecture 1 (2019), using the recorded 24-vertex, 4-regular witness. A maximal matching of size 10 exists, below the claimed equality value 11. The equality characterization was already refuted for cubic graphs by Cames van Batenburg.

Related: [057 · The numerical bound, with a different graph](../baste-et-al-2019-minimum-maximal-matching/README.md).

## References and verification

[Baste, Fürst, Henning, Mohr and Rautenbach (2019), Conjecture 1](https://arxiv.org/pdf/1905.12241v1#page=2) · Conjecture 1 (2019), equality clause

[Research note](evidence/baste-equality.tex) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/GraphTheory/EqualityExamples.lean#L127) · [Reference statement](../../lean/ComparatorChallenges/EqualityExamples.lean)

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
@misc{NTMath:baste-et-al-2019-equality-rediscovery,
  author = {Tariq, Najam},
  title = {{A degree-four counterexample to equality for minimum maximal matchings}},
  year = {2026},
  month = dec,
  date = {2026-12-03},
  howpublished = {Mathematics, manuscript 067},
  note = {najam-tariq/math, preprints/baste-et-al-2019-equality-rediscovery/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-067) · [All papers](../)
