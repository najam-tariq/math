# [Lamination length beyond the quasifuchsian domain](paper.pdf)

Najam Tariq · December 5, 2026

**016 · Geometry and topology · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/lamination-length.pdf) · [Summary TeX](../../reasoning_traces/lamination-length.tex) · [Formal scope](../../lean/docs/016.md)

## Abstract

The length of a simple generator on a once-punctured torus admits a holomorphic continuation beyond the quasifuchsian domain. A squared trace gives a single-valued formula on an open set of framed representations. We vary the second generator while keeping the peripheral commutator fixed. The path ends at a nonfaithful representation where the formula is still holomorphic.

## Source question

Is the quasifuchsian domain the largest possible domain of analytic continuation for every real lamination length?

## Formal statement

**Conditional Lean result.** The following inputs are assumed: the marked Fricke criterion and the identification of geodesic length with minimum displacement in the source geometry.

Fock–Goncharov Conjecture 12.1 fails for the weight-one simple generator of a once-punctured torus. Lean verifies the actual framed projective quotient, the analytic continuation and its agreement with the real length pairing, and the continuous framed path to a nonfaithful point outside the quasifuchsian domain. The marked Fricke criterion and the identification of geodesic length with minimum displacement are the explicit geometric inputs.

## References and verification

[Fock and Goncharov (2006), Conjecture 12.1](https://www.numdam.org/article/PMIHES_2006__103__1_0.pdf#page=171) · p. 171, §12, Conjecture 12.1; pairing on p. 169, Definition 12.3(2)

[Research note](evidence/20261204-new-1001-fock-goncharov-length-counterexample.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/GeometryAndTopology/LengthContinuation/PublishedClaim.lean#L161) · [Reference statement](../../lean/ComparatorChallenges/LengthContinuation.lean)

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
@misc{NTMath:fock-goncharov-2006-length-continuation-12-1,
  author = {Tariq, Najam},
  title = {{Lamination length beyond the quasifuchsian domain}},
  year = {2026},
  month = dec,
  date = {2026-12-05},
  howpublished = {Mathematics, manuscript 016},
  note = {najam-tariq/math, preprints/fock-goncharov-2006-length-continuation-12-1/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-016) · [All papers](../)
