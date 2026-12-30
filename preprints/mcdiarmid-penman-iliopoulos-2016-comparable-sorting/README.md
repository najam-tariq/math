# [Linear extensions and comparable pairs: a sorting proof for balanced chains](paper.pdf)

Najam Tariq · December 3, 2026

**065 · Combinatorics · Theorem**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/sorting-posets.pdf) · [Summary TeX](../../reasoning_traces/sorting-posets.tex) · [Formal scope](../../lean/docs/065.md)

## Abstract

We determine the minimum number of linear extensions at the comparable-pair cap of a balanced union of chains. Equality characterizes that union up to isomorphism. The proof sorts a ranking by swapping a largest inversion and records the path of each rank through comparable positions. An injection into extensions and supported permutations gives a permanent bound and the corresponding limit for each fixed reciprocal density.

## Source question

Which posets minimize the number of linear extensions subject to an upper bound on the number of comparable pairs?

## Formal statement

Lean proves both published clauses of McDiarmid–Penman–Iliopoulos Conjecture 13 and the manuscript’s stronger finite uniqueness result. At the balanced-chain cap the minimum is attained exactly by posets isomorphic to the balanced union. At density 1/k the nth roots of the exact minima tend to k. The sorting injection, strict permanent bound, and both equality classifications are checked.

## References and verification

[McDiarmid, Penman and Iliopoulos (2016), Conjecture 13](https://arxiv.org/pdf/1603.02901v2#page=21) · Conjecture 13(a),(b), §7 (arXiv v2)

[Research note](evidence/PROOF.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/Combinatorics/ComparableSorting/Statement.lean#L152) · [Uniqueness theorem](../../lean/NT/Combinatorics/ComparableSorting/Uniqueness.lean#L108) · [Reference statement](../../lean/ComparatorChallenges/ComparableSorting.lean)

## Additional evidence

- [Earlier sorting bound for the chain construction](evidence/record-f159.json)
- [Sorting and interpolation check](evidence/record-f162.json)
- [Separate check of the permanent bound](evidence/record-f166.json)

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
@misc{NTMath:mcdiarmid-penman-iliopoulos-2016-comparable-sorting,
  author = {Tariq, Najam},
  title = {{Linear extensions and comparable pairs: a sorting proof for balanced chains}},
  year = {2026},
  month = dec,
  date = {2026-12-03},
  howpublished = {Mathematics, manuscript 065},
  note = {najam-tariq/math, preprints/mcdiarmid-penman-iliopoulos-2016-comparable-sorting/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-065) · [All papers](../)
