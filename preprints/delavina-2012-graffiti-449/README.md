# [Two-independence and cuts in the high-degree core: Graffiti.pc 449](paper.pdf)

Najam Tariq · December 3, 2026

**068 · Graph theory · Known result**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/high-degree-cut.pdf) · [Summary TeX](../../reasoning_traces/high-degree-cut.tex) · [Formal scope](../../lean/docs/068.md)

## Abstract

For a vertex set inducing maximum degree at most one, we bound its size by counting edges from selected high-degree vertices to the rest of the graph. The resulting inequality uses the maximum cut of the high-degree core and implies the stated bound in terms of the number of induced edges. We give a formalization of the previously published counting argument and record its attribution.

## Source question

How does the cut structure on vertices of degree at least three constrain the size of a set inducing maximum degree one or less?

## Formal statement

Formal proof of the exact Graffiti.pc 449 catalogue bound, with the induced-edge count and ceiling, plus the stronger max-cut version. This is a known affirmative result, not a new disproof.

## References and verification

[DeLaViña (2012), Graffiti.pc 449](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/files/conjectures.json)

[Research note](evidence/PROOF.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/GraphTheory/Graffiti449.lean#L201) · [Maximum-cut theorem](../../lean/NT/GraphTheory/Graffiti449.lean#L215) · [Reference statement](../../lean/ComparatorChallenges/Graffiti449.lean)

## Additional evidence

- [Archived statement of entry 449](evidence/source.json)
- [Earlier proof and revision](evidence/prior-public-proof.json)
- [Previously published proof](https://gist.github.com/siddhantdubey/22f22a7a23db5174ee59e32eaa8724aa)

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
@misc{NTMath:delavina-2012-graffiti-449,
  author = {Tariq, Najam},
  title = {{Two-independence and cuts in the high-degree core: Graffiti.pc 449}},
  year = {2026},
  month = dec,
  date = {2026-12-03},
  howpublished = {Mathematics, manuscript 068},
  note = {najam-tariq/math, preprints/delavina-2012-graffiti-449/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-068) · [All papers](../)
