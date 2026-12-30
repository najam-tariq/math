# [Sparse branching and the failure of Cheeger’s Conjecture 4.65](paper.pdf)

Najam Tariq · December 5, 2026

**027 · Metric geometry · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/sparse-branching.pdf) · [Summary TeX](../../reasoning_traces/sparse-branching.tex) · [Formal scope](../../lean/docs/027.md)

## Abstract

We construct a geodesic doubling space of Hausdorff dimension one with a weak Poincaré inequality and a one-dimensional differentiability chart. Doubling sheets only at square subdivision levels preserves dimension but leaves visible branches in selected blow-ups at every point. The space has non-normed measured tangents, and every countable union of Lipschitz curves has reference measure zero.

## Source question

Does agreement of analytic and Hausdorff dimensions force normed tangents and rectifiability under doubling and a weak Poincaré inequality?

## Formal statement

Complete counterexample to both conclusions of Cheeger Conjecture 4.65 for the recorded square-branching construction. Lean verifies the geodesic doubling space, the weak Poincaré inequality in the source's Lipschitz-test formulation, a global one-dimensional differentiability chart of Hausdorff dimension one, non-normed measured tangents at every basepoint, and zero reference mass on countably many Lipschitz curves.

## References and verification

[Jeff Cheeger (1999), Conjecture 4.65](https://www.math.stonybrook.edu/~schul/past_teaching/mat678-fall11/Cheeger_DiffLipFuncs-1999-GAFA.pdf#page=36) · p. 463, Conjecture 4.65; the definition of dim is on the same page

[Research note](evidence/20261205-ten-distinct-papers-cheeger-sparse-branching-disproof.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/MetricGeometry/SparseBranches/CheegerCounterexample.lean#L26) · [Reference statement](../../lean/ComparatorChallenges/SparseBranches.lean)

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
@misc{NTMath:cheeger-1999-conjecture-4-65-sparse-branching,
  author = {Tariq, Najam},
  title = {{Sparse branching and the failure of Cheeger’s Conjecture 4.65}},
  year = {2026},
  month = dec,
  date = {2026-12-05},
  howpublished = {Mathematics, manuscript 027},
  note = {najam-tariq/math, preprints/cheeger-1999-conjecture-4-65-sparse-branching/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-027) · [All papers](../)
