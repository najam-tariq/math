# [Strange nonchaotic attractors in weakly mixing autonomous flows](paper.pdf)

Najam Tariq · December 5, 2026

**044 · Dynamical systems · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/strange-nonchaos.pdf) · [Summary TeX](../../reasoning_traces/strange-nonchaos.tex) · [Formal scope](../../lean/docs/044.md)

## Abstract

We construct a smooth family of autonomous flows with strange nonchaotic attractors on a positive-measure set of parameters. A projective return map provides contraction while its topological support remains irregular. A variable return time makes the physical flow weakly mixing. The maximal Lyapunov exponent is zero for almost every initial point, yet the common compact limit admits no locally Lipschitz graph patch.

## Source question

Must parameters giving strange nonchaotic attractors in an autonomous flow form a set of measure zero?

## Formal statement

Lean proves the full stated construction without a twist-slice hypothesis. The concrete sine-forced projective return is minimal and has positive top matrix exponent on positive-measure twist slices. The fixed response and variable roof give one jointly smooth complete family on the four-torus times the real line, a positive four-dimensional Lebesgue parameter set, a compact invariant common forward limit with no locally Lipschitz graph patch or countable regular C¹ cover, and zero maximal Lyapunov exponent for ambient almost every initial point. A single physical probability on each selected attractor has full support, no nonconstant L² eigenfunctions of the flow, and no nontrivial finite-dimensional Haar torus translation factor. The measure statement concerns this specified family.

## References and verification

[Grebogi, Ott, Pelikan and Yorke (1984), parameter-measure conjecture](https://doi.org/10.1016/0167-2789(84)90282-3) · Printed p. 261, final abstract sentence; right column of p. 262 on parameter measure; definitions on pp. 262–263

[Research note](evidence/20261205-phase-c-harder-ten-gopy-autonomous-weak-mixing.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/DynamicalSystems/AutonomousAttractor/ConcreteCertifiedAutonomousFamily.lean#L19) · [Reference statement](../../lean/ComparatorChallenges/AutonomousAttractor.lean)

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
@misc{NTMath:grebogi-ott-pelikan-yorke-1984-autonomous-weakly-mixing-attractor,
  author = {Tariq, Najam},
  title = {{Strange nonchaotic attractors in weakly mixing autonomous flows}},
  year = {2026},
  month = dec,
  date = {2026-12-05},
  howpublished = {Mathematics, manuscript 044},
  note = {najam-tariq/math, preprints/grebogi-ott-pelikan-yorke-1984-autonomous-weakly-mixing-attractor/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-044) · [All papers](../)
