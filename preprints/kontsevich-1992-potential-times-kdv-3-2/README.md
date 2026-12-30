# [A Gaussian obstruction to the KdV identity in Kontsevich’s potential times](paper.pdf)

Najam Tariq · December 5, 2026

**019 · Mathematical physics · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/potential-times.pdf) · [Summary TeX](../../reasoning_traces/potential-times.tex) · [Formal scope](../../lean/docs/019.md)

## Abstract

We test the first bilinear KdV equation for the matrix Airy series in the potential variables. The scalar Gaussian integral satisfies the constant term of the identity but fails at the next even coefficient. In arbitrary positive dimension the residual coefficient is six times the trace of the inverse cube of the precision matrix. It is nonzero for every positive diagonal precision.

## Source question

With external parameters fixed, does the matrix Airy series satisfy the KdV hierarchy in the potential variables?

## Formal statement

Refutation of Kontsevich’s potential-time KdV Conjecture 3.2. For every positive diagonal matrix parameter in every nonzero size, the checked Hermitian Gaussian series has normalized Hirota coefficient 6 times the trace of Λ⁻³. The scalar specialization and the nonzero polynomial 6Nq³ along the formal external-parameter ray are checked.

Related: [020 · The external-time calculation](../kontsevich-1992-external-times-kdv-3-1/README.md).

## References and verification

[Maxim Kontsevich (1992), Conjecture 3.2](https://www.ihes.fr/~maxim/TEXTS/Intersection%20theory%20and%20Airy%20function.pdf#page=12) · p. 12, §3.4, Conjecture 3.2; §3.3 specifies the Gaussian representation

[Research note](evidence/20261205-new-1001-kontsevich-potential-kdv-proof.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/MathematicalPhysics/DiagonalPotentials/Statement.lean#L16) · [Reference statement](../../lean/ComparatorChallenges/DiagonalPotentials.lean)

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
@misc{NTMath:kontsevich-1992-potential-times-kdv-3-2,
  author = {Tariq, Najam},
  title = {{A Gaussian obstruction to the KdV identity in Kontsevich’s potential times}},
  year = {2026},
  month = dec,
  date = {2026-12-05},
  howpublished = {Mathematics, manuscript 019},
  note = {najam-tariq/math, preprints/kontsevich-1992-potential-times-kdv-3-2/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-019) · [All papers](../)
