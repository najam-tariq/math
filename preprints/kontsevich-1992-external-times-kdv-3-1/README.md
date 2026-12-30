# [A quintic counterexample to Kontsevich’s external-time KdV conjecture](paper.pdf)

Najam Tariq · December 5, 2026

**020 · Mathematical physics · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/external-times.pdf) · [Summary TeX](../../reasoning_traces/external-times.tex) · [Formal scope](../../lean/docs/020.md)

## Abstract

We fix a purely quintic potential and regard the independent external times as the variables of the KdV hierarchy. Pairing entries of two fifth traces gives an exact Gaussian moment formula. The resulting expansion through weight five contributes a coefficient of nine to the first KdV residual. Terms of higher weight cannot cancel it. This calculation is independent of the potential-time test.

## Source question

With the potential fixed, does the matrix Airy series satisfy the KdV hierarchy in the independent external times?

## Formal statement

Complete refutation of Kontsevich’s external-time KdV Conjecture 3.1 at the fixed purely quintic potential s₂=1. For every positive diagonal precision, the checked Gaussian fifth-trace square is 180p₁⁵+600p₁²p₃+165p₅. The explicit independent-time jet matches the Gaussian integral through weight five, and the first bilinear and logarithmic residuals both have T₁ coefficient 9. The independent mixed-potential counterexample is also checked.

Related: [019 · The potential-time calculation](../kontsevich-1992-potential-times-kdv-3-2/README.md).

## References and verification

[Maxim Kontsevich (1992), Conjecture 3.1](https://www.ihes.fr/~maxim/TEXTS/Intersection%20theory%20and%20Airy%20function.pdf#page=12) · p. 12, §3.4, Conjecture 3.1; printed p. 3 gives the external-time normalization

[Research note](evidence/20261205-new-1001-kontsevich-external-kdv-proof.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/MathematicalPhysics/ExternalPotentials/PureWitness.lean#L112) · [Reference statement](../../lean/ComparatorChallenges/ExternalPotentials.lean)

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
@misc{NTMath:kontsevich-1992-external-times-kdv-3-1,
  author = {Tariq, Najam},
  title = {{A quintic counterexample to Kontsevich’s external-time KdV conjecture}},
  year = {2026},
  month = dec,
  date = {2026-12-05},
  howpublished = {Mathematics, manuscript 020},
  note = {najam-tariq/math, preprints/kontsevich-1992-external-times-kdv-3-1/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-020) · [All papers](../)
