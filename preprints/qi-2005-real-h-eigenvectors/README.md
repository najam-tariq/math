# [Coplanar real H-eigenvectors of symmetric tensors: Qi’s Conjecture 5](paper.pdf)

Najam Tariq · December 4, 2026

**001 · Multilinear algebra · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/real-eigenvectors.pdf) · [Summary TeX](../../reasoning_traces/real-eigenvectors.tex) · [Formal scope](../../lean/docs/001.md)

## Abstract

Does a real symmetric tensor of even order always have a basis of real H-eigenvectors? In dimension three we construct tensors whose entire set of real H-eigenvectors consists of three lines in one plane. The construction transports the critical directions of a quadratic function on the sphere, approximates the resulting function by homogeneous quotients, and corrects the derivatives at the prescribed points. It works for all sufficiently large even orders.

## Source question

Must the real H-eigenvectors of a real symmetric tensor of even order span its ambient space?

## Formal statement

Refutation of Qi’s printed real H-eigenvector span conjecture by the exact archived tensor family. For every sufficiently large even order its entries are algebraic over ℚ and its three punctured real H-eigenvector lines span the specified two-dimensional plane. The Fermat approximation, uniform compact C² convergence, exact correction, and global exclusion are kernel-checked.

## References and verification

[Liqun Qi (2005), Conjecture 5](https://doi.org/10.1016/j.jsc.2005.05.007) · Conjecture 5

[Research note](evidence/20261204-qi-tensor-eigenvectors-counterexample.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/MultilinearAlgebra/RealEigenvectors/Conclusion.lean#L215) · [Reference statement](../../lean/ComparatorChallenges/RealEigenvectors.lean)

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
@misc{NTMath:qi-2005-real-h-eigenvectors,
  author = {Tariq, Najam},
  title = {{Coplanar real H-eigenvectors of symmetric tensors: Qi’s Conjecture 5}},
  year = {2026},
  month = dec,
  date = {2026-12-04},
  howpublished = {Mathematics, manuscript 001},
  note = {najam-tariq/math, preprints/qi-2005-real-h-eigenvectors/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-001) · [All papers](../)
