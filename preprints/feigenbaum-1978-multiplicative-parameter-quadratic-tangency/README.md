# [Quadratic tangency changes the Feigenbaum parameter-gap ratio](paper.pdf)

Najam Tariq · December 6, 2026

**047 · Dynamical systems · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/parameter-scaling.pdf) · [Summary TeX](../../reasoning_traces/parameter-scaling.tex) · [Formal scope](../../lean/docs/047.md)

## Abstract

We construct a smooth multiplicative family with a quadratic maximum and a stable seed whose successive period doublings have a limiting parameter-gap ratio below three. Quadratic contact with the renormalization leaf changes the transverse scaling rate to its square root. The proof checks the first new superstable returns and the intervening stability losses. It does not challenge scaling theorems that explicitly assume transversality.

## Source question

Does a quadratic maximum force a common asymptotic ratio of parameter gaps in every period-doubling cascade under multiplication of a fixed shape?

## Formal statement

Lean refutes the printed parameter-gap prediction for quadratic maxima for every proposed rate δ ≥ 3, including the rate beginning 4.669 on p. 30. A single smooth Appendix A shape under literal multiplication has a fixed stable seed and consecutive superstable descendants of least periods r·2ⁿ. Each is followed by the first new doubled return zero. In every intervening gap, the old cycle loses stability at its unique −1 contact, its multiplier derivative is strictly negative, and the attracting doubled cycle merges there. The gap ratio tends to √λ with 4.669201609101 ≤ λ ≤ 4.669201609105, hence below 3. This concerns the fixed-seed parameter law, not the spatial claim or universality under a transverse-accumulation hypothesis.

Related: [052 · The separate spatial-scaling obstruction](../feigenbaum-1978-spatial-universality/README.md).

## References and verification

[Mitchell Feigenbaum (1978), parameter scaling](https://doi.org/10.1007/BF01020332) · Printed p. 30, universal parameter-gap ratio from a stable r-point seed; p. 46, any m; p. 49, Appendix B, Eq. (B1).

[Research note](evidence/20261206-phase-d-frontier-ten-feigenbaum-parameter-quadratic-tangency.md) · [Evidence](evidence/) · [Lean declaration](../../lean/Certificates/ParameterUniversality/Witness/PrintedRatio.lean#L84) · [Reference statement](../../lean/ComparatorChallenges/ParameterUniversality.lean)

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
@misc{NTMath:feigenbaum-1978-multiplicative-parameter-quadratic-tangency,
  author = {Tariq, Najam},
  title = {{Quadratic tangency changes the Feigenbaum parameter-gap ratio}},
  year = {2026},
  month = dec,
  date = {2026-12-06},
  howpublished = {Mathematics, manuscript 047},
  note = {najam-tariq/math, preprints/feigenbaum-1978-multiplicative-parameter-quadratic-tangency/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-047) · [All papers](../)
