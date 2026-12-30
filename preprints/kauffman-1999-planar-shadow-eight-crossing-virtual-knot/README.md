# [A virtual knot with planar shadow, cyclic group and Jones polynomial one](paper.pdf)

Najam Tariq · December 5, 2026

**040 · Knot theory · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/planar-shadow.pdf) · [Summary TeX](../../reasoning_traces/planar-shadow.tex) · [Formal scope](../../lean/docs/040.md)

## Abstract

We give an eight-crossing counterexample to Kauffman’s planar-shadow conjecture. A polygonal curve realizes the unsigned Gauss code, the Wirtinger group is infinite cyclic, and the normalized Jones polynomial is one. The flat arrow diagram nevertheless has a nonzero polynomial invariant. This establishes nontriviality even when orientation reversal is allowed.

## Source question

Does a planar unsigned shadow together with a cyclic knot group and unit Jones polynomial force a virtual knot to be trivial?

## Formal statement

Lean disproves Kauffman’s printed planar-shadow conjecture. The eight-crossing witness has a real planar polygonal shadow with exactly the recorded unsigned Gauss code, an infinite cyclic Wirtinger group, and normalized Jones polynomial 1. Its signed virtual diagram cannot be reduced to the unknot, even allowing orientation reversal.

## References and verification

[Louis Kauffman (1999), planar-shadow conjecture](https://doi.org/10.1006/eujc.1999.0314) · Printed p. 685, before §7; definition of planar unsigned shadow, p. 684

[Research note](evidence/20261205-phase-c-harder-ten-kauffman-planar-shadow-disproof.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/KnotTheory/PlanarShadow/OriginalConjecture.lean#L75) · [Reference statement](../../lean/ComparatorChallenges/PlanarShadow.lean)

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
@misc{NTMath:kauffman-1999-planar-shadow-eight-crossing-virtual-knot,
  author = {Tariq, Najam},
  title = {{A virtual knot with planar shadow, cyclic group and Jones polynomial one}},
  year = {2026},
  month = dec,
  date = {2026-12-05},
  howpublished = {Mathematics, manuscript 040},
  note = {najam-tariq/math, preprints/kauffman-1999-planar-shadow-eight-crossing-virtual-knot/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-040) · [All papers](../)
