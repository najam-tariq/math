# [A 24-regular counterexample to the minimum maximal matching bound](paper.pdf)

Najam Tariq · December 3, 2026

**057 · Graph theory · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/matching-bound.pdf) · [Summary TeX](../../reasoning_traces/matching-bound.tex) · [Formal scope](../../lean/docs/057.md)

## Abstract

In a connected 24-regular graph on 7,105 vertices, every maximal matching has at least 3,479 edges. This exceeds the proposed numerical bound by at least 1/96. We bound the number of unmatched vertices by counting the matched edges at the ports of each block. A weighted sum cancels the internal contributions and leaves only the terms incident with the hub.

## Source question

Does every connected regular graph of degree at least three admit a maximal matching within the proposed numerical bound?

## Formal statement

Refutation of the numerical upper bound in Baste–Fürst–Henning–Mohr–Rautenbach Conjecture 1 (2019). On the recorded connected 24-regular graph with 7,105 vertices, every maximal matching has at least 3,479 edges, whereas the bound is 3,479 − 1/96.

Related: [067 · The equality clause, with a different graph](../baste-et-al-2019-equality-rediscovery/README.md).

## References and verification

[Baste, Fürst, Henning, Mohr and Rautenbach (2019), Conjecture 1](https://arxiv.org/pdf/1905.12241v1#page=2) · Conjecture 1 (2019), numerical clause

[Research note](evidence/baste-numerical.tex) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/GraphTheory/MaximalMatching.lean#L186) · [Reference statement](../../lean/ComparatorChallenges/MaximalMatching.lean)

## Additional evidence

- [Matching witness and port count](evidence/record-f056.json)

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
@misc{NTMath:baste-et-al-2019-minimum-maximal-matching,
  author = {Tariq, Najam},
  title = {{A 24-regular counterexample to the minimum maximal matching bound}},
  year = {2026},
  month = dec,
  date = {2026-12-03},
  howpublished = {Mathematics, manuscript 057},
  note = {najam-tariq/math, preprints/baste-et-al-2019-minimum-maximal-matching/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-057) · [All papers](../)
