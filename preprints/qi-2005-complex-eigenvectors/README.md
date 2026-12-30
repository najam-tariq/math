# [A real cubic with only two complex eigenlines: Qi’s Conjecture 4](paper.pdf)

Najam Tariq · December 4, 2026

**007 · Multilinear algebra · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/complex-eigenvectors.pdf) · [Summary TeX](../../reasoning_traces/complex-eigenvectors.tex) · [Formal scope](../../lean/docs/007.md)

## Abstract

A real symmetric cubic tensor in three variables need not have three linearly independent complex eigenvectors. We express the tensor eigenvalue equation as a singularity condition on a pencil of cubics. A change of coordinates makes every member except two equivalent up to scale to the Fermat cubic. The two exceptional parameters give precisely two projective eigenlines.

## Source question

Must a symmetric tensor in dimension n have n linearly independent complex eigenvectors under Qi’s tensor eigenvalue equation?

## Formal statement

Refutation of Qi Conjecture 4 under its printed unrestricted order assumption. The exact real symmetric cubic has exactly two projective complex eigenvector directions under Eq. (2), at eigenvalues i and −i; the two lines are independent and span the plane u=v.

## References and verification

[Liqun Qi (2005), Conjecture 4](https://doi.org/10.1016/j.jsc.2005.05.007) · Conjecture 4

[Research note](evidence/20261204-qi-complex-span-cubic-counterexample.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/MultilinearAlgebra/ComplexEigenvectors.lean#L170) · [Reference statement](../../lean/ComparatorChallenges/ComplexEigenvectors.lean)

## Additional evidence

- [Earlier test of a single coupling](evidence/20261204-qi-complex-one-coupling-test.md)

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
@misc{NTMath:qi-2005-complex-eigenvectors,
  author = {Tariq, Najam},
  title = {{A real cubic with only two complex eigenlines: Qi’s Conjecture 4}},
  year = {2026},
  month = dec,
  date = {2026-12-04},
  howpublished = {Mathematics, manuscript 007},
  note = {najam-tariq/math, preprints/qi-2005-complex-eigenvectors/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-007) · [All papers](../)
