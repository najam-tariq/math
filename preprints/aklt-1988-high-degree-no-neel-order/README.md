# [Absence of Néel order in AKLT lattices of high degree and dimension](paper.pdf)

Najam Tariq · December 5, 2026

**031 · Mathematical physics · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/decorated-lattice.pdf) · [Summary TeX](../../reasoning_traces/decorated-lattice.tex) · [Formal scope](../../lean/docs/031.md)

## Abstract

We construct connected periodic bipartite lattices with arbitrarily high dimension and coordination number on which the stated AKLT model lacks Néel order. Replacing each coarse bond by a chain of regular pieces weakens transmission between cells without lowering the common degree. A coherent-state calculation controls correlations for frustration-free states. A separate estimate excludes squared macroscopic order for general algebraic ground states.

## Source question

Does sufficiently large lattice dimension and coordination number force Néel order in the stated AKLT model?

## Formal statement

Complete counterexample to the high-dimension and high-coordination clause of the 1988 AKLT conjecture for arbitrary periodic lattices. The explicit connected bipartite decorated family exceeds both thresholds and has the same physical maximum-spin projector on every edge. Lean proves zero staggered spin means and exponential graph-distance correlations for every frustration-free state, including local limits of finite zero-energy VBS boundary states. For every algebraic ground state it proves that the squared staggered magnetization per squared physical volume tends to zero, without assuming translation invariance or frustration freeness.

## References and verification

[Affleck, Kennedy, Lieb and Tasaki (1988), Section 4.1](https://projecteuclid.org/journals/communications-in-mathematical-physics/volume-115/issue-3/Valence-bond-ground-states-in-isotropic-quantum-antiferromagnets/cmp/1104161001.pdf#page=29) · §4.1, printed p. 505, second sentence of the labelled Conjecture after Eq. (4.4)

[Research note](evidence/20261205-ten-distinct-papers-aklt-high-degree-disproof.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/MathematicalPhysics/Aklt/AKLTConjecture.lean#L113) · [Reference statement](../../lean/ComparatorChallenges/Aklt.lean)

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
@misc{NTMath:aklt-1988-high-degree-no-neel-order,
  author = {Tariq, Najam},
  title = {{Absence of Néel order in AKLT lattices of high degree and dimension}},
  year = {2026},
  month = dec,
  date = {2026-12-05},
  howpublished = {Mathematics, manuscript 031},
  note = {najam-tariq/math, preprints/aklt-1988-high-degree-no-neel-order/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-031) · [All papers](../)
