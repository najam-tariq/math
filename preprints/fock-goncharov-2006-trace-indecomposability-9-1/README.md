# [A decomposable monodromy trace in the Fock–Goncharov positive semiring](paper.pdf)

Najam Tariq · December 5, 2026

**017 · Geometry and topology · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/monodromy-trace.pdf) · [Summary TeX](../../reasoning_traces/monodromy-trace.tex) · [Formal scope](../../lean/docs/017.md)

## Abstract

We construct a nonsimple, nonperipheral loop on a once-punctured genus-two surface whose squared monodromy has decomposable trace. Trace identities on an interior pair of pants give two nonzero summands. Both have positive Laurent expressions with integral exponents in every shear chart under consideration. The example concerns the assertion for general loops, leaving a restriction to simple loops untouched.

## Source question

Is the trace of each positive power of loop monodromy indecomposable in the semiring of positive Laurent functions?

## Formal statement

**Conditional Lean result.** The following inputs are assumed: the marked shear atlas, the signs of the positive pants lifts and the function-field interpretation of the trace model.

The trace of the square of the nonperipheral loop a²b⁻¹ on the once-punctured genus-two surface splits into two nonzero positive Laurent rational functions. Lean checks the marked pants presentation, the determinant-one trace identity, the positivity and integral exponents in every modeled shear chart, and the descent to the rational function field. The published marked shear atlas and the signs of positive pants lifts supply the explicit geometric inputs.

## References and verification

[Fock and Goncharov (2006), Conjecture 9.1](https://www.numdam.org/article/PMIHES_2006__103__1_0.pdf#page=141) · p. 141, §9, Conjecture 9.1; loop and power in Corollary 9.2(a), p. 140; positive Laurent semiring on p. 51

[Research note](evidence/20261205-new-1001-fock-goncharov-trace-counterexample.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/GeometryAndTopology/TraceIndecomposability/FunctionField.lean#L52) · [Reference statement](../../lean/ComparatorChallenges/TraceIndecomposability.lean)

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
@misc{NTMath:fock-goncharov-2006-trace-indecomposability-9-1,
  author = {Tariq, Najam},
  title = {{A decomposable monodromy trace in the Fock–Goncharov positive semiring}},
  year = {2026},
  month = dec,
  date = {2026-12-05},
  howpublished = {Mathematics, manuscript 017},
  note = {najam-tariq/math, preprints/fock-goncharov-2006-trace-indecomposability-9-1/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-017) · [All papers](../)
