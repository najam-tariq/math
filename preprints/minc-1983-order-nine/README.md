# [The minimum permanent of nonnegative integer matrices of order nine with line sum three](paper.pdf)

Najam Tariq · December 3, 2026

**066 · Combinatorics · Restricted theorem**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/permanent-nine.pdf) · [Summary TeX](../../reasoning_traces/permanent-nine.tex) · [Formal scope](../../lean/docs/066.md)

## Abstract

The minimum permanent of a nonnegative integer matrix of order nine with every row and column sum three is 42. A binary matrix attains this value. We reduce the nonbinary case to a capacity estimate and two smaller orders. An independent Lean proof treats the same nonnegative integer class by a complete finite enumeration. The result concerns this order and line sum only.

## Source question

At order nine and line sum three, is the minimum permanent over nonnegative integer matrices attained by a binary matrix?

## Formal statement

The order-nine line-sum-three permanent minimum is 42 over all nonnegative integer matrices, and a binary matrix attains it. Lean verifies the exact permanent counter and all branches needed for the universal lower bound. This completes the order-nine dossier, a restricted case of Minc Conjecture 24.

The paper gives a capacity argument by cases. The one-page summary follows the Lean proof, which verifies the remaining finite cases directly. Both give the same minimum.

## References and verification

[Henryk Minc (1983), Conjecture 24](https://doi.org/10.1080/03081088308817488) · Conjecture 24; Cheon–Wanless restatement Eq. (22) and binary comparison in Table 1

[Research note](evidence/REVIEW.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/Combinatorics/MincNine/Replay/Complete.lean#L424) · [Reference statement](../../lean/ComparatorChallenges/MincNine.lean)

## Additional evidence

- [Independent review of the order-nine reduction](evidence/record-f135.json)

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
@misc{NTMath:minc-1983-order-nine,
  author = {Tariq, Najam},
  title = {{The minimum permanent of nonnegative integer matrices of order nine with line sum three}},
  year = {2026},
  month = dec,
  date = {2026-12-03},
  howpublished = {Mathematics, manuscript 066},
  note = {najam-tariq/math, preprints/minc-1983-order-nine/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-066) · [All papers](../)
