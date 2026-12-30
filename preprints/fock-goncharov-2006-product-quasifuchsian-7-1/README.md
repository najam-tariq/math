# [A noncontractible quasifuchsian domain for a product group](paper.pdf)

Najam Tariq · December 5, 2026

**018 · Geometry and topology · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/product-domain.pdf) · [Summary TeX](../../reasoning_traces/product-domain.tex) · [Formal scope](../../lean/docs/018.md)

## Abstract

For a closed genus-two surface and the product of two projective linear groups of rank one, the proposed product description of the quasifuchsian domain fails. One factor supplies a discrete faithful representation while the other varies over a full character component. A retraction onto that component preserves nonzero rational homology in positive degree and obstructs contractibility.

## Source question

Does the proposed product description make the quasifuchsian deformation domain contractible for every split semisimple centerless group?

## Formal statement

**Conditional Lean result.** The following inputs are assumed: the rank-one model, Kempf–Ness comparison, nonabelian Hodge identifications and positive-coordinate model, including nonzero core homology.

Fock–Goncharov Conjecture 7.1, Eq. (7.14), fails for the closed genus-two surface and PGL₂ × PGL₂. Lean checks the lifting sign and the retraction inside the specified discrete-faithful component interior, and shows positive-degree rational singular homology survives. Both the ordinary conjugacy orbit and categorical quotient versions are checked. The classical rank-one, Kempf–Ness and nonabelian Hodge identifications are explicit inputs.

## References and verification

[Fock and Goncharov (2006), Conjecture 7.1](https://www.numdam.org/article/PMIHES_2006__103__1_0.pdf#page=106) · p. 106, Definition 7.3 and Conjecture 7.1, closed-surface equation (7.14)

[Research note](evidence/20261205-new-1001-fock-goncharov-product-counterexample.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/GeometryAndTopology/Quasifuchsian/Homology.lean#L101) · [Reference statement](../../lean/ComparatorChallenges/Quasifuchsian.lean)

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
@misc{NTMath:fock-goncharov-2006-product-quasifuchsian-7-1,
  author = {Tariq, Najam},
  title = {{A noncontractible quasifuchsian domain for a product group}},
  year = {2026},
  month = dec,
  date = {2026-12-05},
  howpublished = {Mathematics, manuscript 018},
  note = {najam-tariq/math, preprints/fock-goncharov-2006-product-quasifuchsian-7-1/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-018) · [All papers](../)
