# [A counterexample to the stable degree bound for permutation polytopes](paper.pdf)

Najam Tariq · December 3, 2026

**053 · Representation theory · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/permutation-degree.pdf) · [Summary TeX](../../reasoning_traces/permutation-degree.tex) · [Formal scope](../../lean/docs/053.md)

## Abstract

We construct a permutation polytope of dimension 29 such that every stably equivalent action of the same group has degree at least 60. We determine its character support and count the transitive orbits that any competing action must contain. The construction violates the proposed bound of twice the dimension. A family indexed by products of primes excludes every universal constant multiple.

## Source question

Can an action with a representation polytope of dimension d always be replaced by a stably equivalent action of the same group on at most twice d points?

## Formal statement

Complete refutation of permutation-polytope Conjecture 5.2. Lean constructs the faithful 60-point and 73,920-point actions, computes affine dimensions 29 and 36,854, and proves that no stably equivalent action of the same group has smaller degree. For the prime-product family it proves the exact dimension and degree formulas, and that no universal multiple of dimension bounds the degree under stable equivalence.

## References and verification

[Baumeister, Haase, Nill and Paffenholz (2007), Conjecture 5.2](https://arxiv.org/html/0709.1615v1) · Conjecture 5.2 (2007)

[Research note](evidence/PROOF.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/RepresentationTheory/PermutationPolytopes/Statement.lean#L26) · [Reference statement](../../lean/ComparatorChallenges/PermutationPolytopes.lean)

## Additional evidence

- [Degree-60 witness and orbit count](evidence/record-f142.json)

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
@misc{NTMath:baumeister-haase-nill-paffenholz-2007-permutation-polytopes,
  author = {Tariq, Najam},
  title = {{A counterexample to the stable degree bound for permutation polytopes}},
  year = {2026},
  month = dec,
  date = {2026-12-03},
  howpublished = {Mathematics, manuscript 053},
  note = {najam-tariq/math, preprints/baumeister-haase-nill-paffenholz-2007-permutation-polytopes/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-053) · [All papers](../)
