# [Equal U-polynomials and different loopy polynomials on thirteen vertices](paper.pdf)

Najam Tariq · November 25, 2026

**060 · Graph theory · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/loopy-polynomial.pdf) · [Summary TeX](../../reasoning_traces/loopy-polynomial.tex) · [Formal scope](../../lean/docs/060.md)

## Abstract

We exhibit two connected simple graphs on thirteen vertices with the same U-polynomial but different loopy polynomials. All 584 entries of the first coefficient table agree. One coefficient of the second polynomial is 6,471 for one graph and 6,472 for the other. An independent count over vertex partitions reproduces the difference. This separates the two graph invariants without making a minimality claim.

## Source question

For simple graphs, does equality of the U-polynomial imply equality of the loopy polynomial?

## Formal statement

A kernel-checked counterexample to Conjecture 8.1: the exact two simple connected 13-vertex graphs have identical U-polynomials, and the loopy coefficient of t^16 x0^4 x3 x5 is 6471 versus 6472. The full weighted forest replays, table comparison, and graph6 decoding are checked.

## References and verification

[KNSV (2026), Conjecture 8.1](https://arxiv.org/html/2609.07728v2) · Conjecture 8.1 (2026)

[Research note](evidence/knsv-conjecture-8-1.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/GraphTheory/LoopyGames/FullReplay.lean#L17) · [Reference statement](../../lean/ComparatorChallenges/LoopyGames.lean)

## Additional evidence

- [Edge enumeration](evidence/check.cpp)
- [Edge count tables and differences](evidence/result.txt)
- [Independent vertex-partition check](evidence/crosscheck.cpp)
- [Partition totals and coefficients](evidence/crosscheck.txt)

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
@misc{NTMath:knsv-2026-loopy-vs-u,
  author = {Tariq, Najam},
  title = {{Equal U-polynomials and different loopy polynomials on thirteen vertices}},
  year = {2026},
  month = nov,
  date = {2026-11-25},
  howpublished = {Mathematics, manuscript 060},
  note = {najam-tariq/math, preprints/knsv-2026-loopy-vs-u/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-060) · [All papers](../)
