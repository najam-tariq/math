# [A disconnected local minimum of Olfati-Saber’s flocking potential](paper.pdf)

Najam Tariq · December 5, 2026

**041 · Network science · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/disconnected-flock.pdf) · [Summary TeX](../../reasoning_traces/disconnected-flock.tex) · [Formal scope](../../lean/docs/041.md)

## Abstract

We exhibit a planar configuration of thirty agents in a rigid ring and one isolated agent at the center. With strictly positive quadratic feedback, the ring moves inward without acquiring a central edge. Energy estimates show local minimality against general planar perturbations. They also give an open set of initial conditions for which trajectories remain disconnected throughout their forward intervals of existence.

## Source question

Must every local minimum of the stated aggregate flocking potential have a connected interaction graph?

## Formal statement

The published flocking potential has a centered planar local minimum with a connected ring of 30 agents and an isolated center at the explicit positive feedback. The proof also gives an open basin whose initial states admit local solutions and whose trajectories stay disconnected on every forward interval. This refutes the original connectivity conjecture for the specified permitted source parameters.

## References and verification

[Reza Olfati-Saber (2006), Conjecture 1](https://doi.org/10.1109/TAC.2005.864190) · Printed p. 408, §V, Conjecture 1; Eq. (35) and Eqs. (14)–(16)

[Research note](evidence/20261205-phase-c-harder-ten-olfati-saber-disconnected-minimum.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/NetworkScience/IsolatedCenter/Confinement.lean#L44) · [Reference statement](../../lean/ComparatorChallenges/IsolatedCenter.lean)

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
@misc{NTMath:olfati-saber-2006-ring-isolated-center,
  author = {Tariq, Najam},
  title = {{A disconnected local minimum of Olfati-Saber’s flocking potential}},
  year = {2026},
  month = dec,
  date = {2026-12-05},
  howpublished = {Mathematics, manuscript 041},
  note = {najam-tariq/math, preprints/olfati-saber-2006-ring-isolated-center/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-041) · [All papers](../)
