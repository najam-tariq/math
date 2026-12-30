# [A symplectic counterexample to Knutson–Tao saturation](paper.pdf)

Najam Tariq · December 4, 2026

**002 · Representation theory · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/symplectic-saturation.pdf) · [Summary TeX](../../reasoning_traces/symplectic-saturation.tex) · [Formal scope](../../lean/docs/002.md)

## Abstract

We give three dominant weights for the complex symplectic group Sp(8) whose tensor product has no invariant vector before scaling and a one-dimensional invariant space after doubling. The sum of the weights meets the semisimple-centralizer condition in the conjecture of Knutson and Tao. We check this condition on the torus and evaluate the two multiplicities using signed character sums.

## Source question

Under the semisimple-centralizer condition, does an invariant at a positive integral scale force an invariant at scale one?

## Formal statement

**Conditional Lean result.** The following inputs are assumed: the semisimple centralizer criterion and the highest-weight multiplicity model, including the Weyl and Kostant formulas and complete reducibility.

The rank-four counterexample to Knutson–Tao §7 meets the semisimple-centralizer condition and has invariant dimensions zero and one at scales one and two. Lean verifies the complex matrix centralizer argument, the partition cardinality, both exact signed sums, and the negation of the printed implication from explicitly stated classical representation theory inputs. The Weyl and Kostant formulas, complete reducibility and the highest-weight identification with invariant dimensions are imported as mathematical results, not re-proved in Lean.

## References and verification

[Knutson and Tao (1999), Section 7](https://doi.org/10.1090/S0894-0347-99-00299-4) · §7, Conjecture

[Research note](evidence/20261204-knutson-tao-sp8-counterexample.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/RepresentationTheory/SymplecticSaturation/Main.lean#L64) · [Reference statement](../../lean/ComparatorChallenges/SymplecticSaturation.lean)

## Additional evidence

- [Why the smaller examples fail the hypothesis](evidence/20261204-knutson-tao-rank-two-and-symplectic.md)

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
@misc{NTMath:knutson-tao-1999-symplectic-saturation,
  author = {Tariq, Najam},
  title = {{A symplectic counterexample to Knutson–Tao saturation}},
  year = {2026},
  month = dec,
  date = {2026-12-04},
  howpublished = {Mathematics, manuscript 002},
  note = {najam-tariq/math, preprints/knutson-tao-1999-symplectic-saturation/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-002) · [All papers](../)
