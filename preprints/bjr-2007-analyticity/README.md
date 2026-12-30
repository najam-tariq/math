# [A nonanalytic giant-component fraction above the percolation threshold](paper.pdf)

Najam Tariq · December 4, 2026

**013 · Random graphs · Restricted theorem**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/survival-probability.pdf) · [Summary TeX](../../reasoning_traces/survival-probability.tex) · [Formal scope](../../lean/docs/013.md)

## Abstract

We construct an irreducible countable-type kernel with positive survival probability at parameter 3/4 but a divergent centered second difference quotient at one. A supercritical type connects infinitely many near-critical types through weak interactions. The contributions to curvature grow faster than the type weights decay. This violates the analyticity assertion in the authors’ version of Conjecture 15.6.

## Source question

Must the limiting giant-component fraction of an irreducible kernel be analytic everywhere above the survival threshold?

## Formal statement

In this countable kernel, survival has positive probability at 3/4. At 1 the centered second difference quotient, with denominator equal to the square of the step, tends to positive infinity. This refutes the analyticity assertion in the authors’ version of Conjecture 15.6.

## References and verification

[Bollobás, Janson and Riordan (2007), Conjecture 15.6](https://doi.org/10.1002/rsa.20168) · Conjecture 15.6

[Research note](evidence/20261204-bjr-analyticity-counterexample.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/RandomGraphs/Analyticity/Conclusion.lean#L46) · [Reference statement](../../lean/ComparatorChallenges/Analyticity.lean)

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
@misc{NTMath:bjr-2007-analyticity,
  author = {Tariq, Najam},
  title = {{A nonanalytic giant-component fraction above the percolation threshold}},
  year = {2026},
  month = dec,
  date = {2026-12-04},
  howpublished = {Mathematics, manuscript 013},
  note = {najam-tariq/math, preprints/bjr-2007-analyticity/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-013) · [All papers](../)
