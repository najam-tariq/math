# [Endless Nelder–Mead reflections on a smooth strongly convex function](paper.pdf)

Najam Tariq · December 6, 2026

**048 · Optimization · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/endless-reflections.pdf) · [Summary TeX](../../reasoning_traces/endless-reflections.tex) · [Formal scope](../../lean/docs/048.md)

## Abstract

A regular tetrahedron in three dimensions can follow the direct reflection branch of the ordinary Nelder–Mead method forever. We choose a sequence of face reflections whose visited vertices are isolated in the visited set. Disjoint smooth perturbations realize the strict comparisons without destroying strong convexity. The simplex retains diameter one, its best vertex stays fixed, and the objective has nonzero gradient at that vertex.

## Source question

Can ordinary Nelder–Mead iterations reflect forever on a smooth strongly convex objective with bounded sublevel sets?

## Formal statement

A smooth strongly convex objective on real three-space with bounded sublevel sets makes the ordinary Nelder–Mead method take its direct reflection branch forever. The initial tetrahedron is affinely independent, the diameter stays one, and the fixed best vertex has nonzero derivative. This refutes the unnumbered convex finiteness conjecture after Example 2.3, rather than the repeated-pattern Claim 2.4.

## References and verification

[Gao and Han (2012), conjecture following Example 2.3](https://doi.org/10.1007/s10589-010-9329-3) · §2, unnumbered paragraph after Example 2.3 and before Claim 2.4 (PDF p. 8); §1, step 2

[Research note](evidence/20261207-phase-d-frontier-ten-gao-han-disproof.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/Optimization/InfiniteReflections/SourceClaim.lean#L135) · [Reference statement](../../lean/ComparatorChallenges/InfiniteReflections.lean)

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
@misc{NTMath:gao-han-2012-infinite-strict-nelder-mead-reflections,
  author = {Tariq, Najam},
  title = {{Endless Nelder–Mead reflections on a smooth strongly convex function}},
  year = {2026},
  month = dec,
  date = {2026-12-06},
  howpublished = {Mathematics, manuscript 048},
  note = {najam-tariq/math, preprints/gao-han-2012-infinite-strict-nelder-mead-reflections/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-048) · [All papers](../)
