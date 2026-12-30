# [A gapped lattice Hamiltonian without an exact local sum of squares](paper.pdf)

Najam Tariq · December 5, 2026

**039 · Mathematical physics · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/local-squares.pdf) · [Summary TeX](../../reasoning_traces/local-squares.tex) · [Formal scope](../../lean/docs/039.md)

## Abstract

We construct a nearest-neighbor qubit Hamiltonian on the square lattice with an all-up product ground state and spectral gap one. A signed functional on frustrated perimeters is positive on short arcs but takes a negative value on the shifted energy. Rapidly decaying tails cannot account for this discrepancy. The obstruction rules out the proposed exact decomposition into local squares annihilating the ground state.

## Source question

Does every gapped Hamiltonian of the specified kind admit an exact sum of rapidly local positive squares that annihilate its ground state?

## Formal statement

One fixed nearest-neighbor square-lattice qubit Hamiltonian has the all-up product ground state and gap one. Rapidly local vacuum-annihilating squares cannot reproduce even its finite-spin-flip energies, nor its local generator up to constants. This refutes the exact representation clause of Kitaev's Appendix D.1.2.

## References and verification

[Alexei Kitaev (2006), Appendix D.1.2](https://doi.org/10.1016/j.aop.2005.10.005) · Appendix D.1.2, printed p. 60, stronger exact-representation conjecture; locality Eq. (151), printed p. 59

[Research note](evidence/20261205-phase-c-harder-ten-kitaev-exact-squares-disproof.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/MathematicalPhysics/KitaevSquares/Result.lean#L47) · [Reference statement](../../lean/ComparatorChallenges/KitaevSquares.lean)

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
@misc{NTMath:kitaev-2006-exact-local-squares-frustrated-perimeters,
  author = {Tariq, Najam},
  title = {{A gapped lattice Hamiltonian without an exact local sum of squares}},
  year = {2026},
  month = dec,
  date = {2026-12-05},
  howpublished = {Mathematics, manuscript 039},
  note = {najam-tariq/math, preprints/kitaev-2006-exact-local-squares-frustrated-perimeters/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-039) · [All papers](../)
