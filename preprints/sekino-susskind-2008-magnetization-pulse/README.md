# [Erasing two computational basis states does not certify quantum erasure](paper.pdf)

Najam Tariq · December 9, 2026

**050 · Quantum information · Obstruction**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/basis-labels.pdf) · [Summary TeX](../../reasoning_traces/basis-labels.tex) · [Formal scope](../../lean/docs/050.md)

## Abstract

Can a quantum channel erase a classical bit encoded in the computational basis while transmitting another bit perfectly? Averaging the identity and a bit flip sends both computational basis projections to the same state but fixes two orthogonal phase projections. This two-dimensional example isolates the limitation of a two-label erasure test in arguments about quantum scrambling.

## Source question

Can identical outputs on the computational basis certify erasure of every qubit state?

## Formal statement

An explicit qubit channel has identical outputs on the two computational basis states and preserves two distinct orthogonal phase states. Thus a two-label test does not certify erasure of arbitrary quantum input.

Related: [051 · The limitation of fixed-fraction tests](../sekino-susskind-2008-fixed-fraction-bell-injection/README.md).

## References and verification

[Sekino and Susskind (2008), local perturbations](https://doi.org/10.1088/1126-6708/2008/10/065)

[Scope record](evidence/scope-record.json) · [Lean declaration](../../lean/NT/QuantumInformation/Magnetization/TwoPulseScope.lean#L82) · [Reference statement](../../lean/ComparatorChallenges/Magnetization.lean)

## Additional evidence

- [Earlier scope audit](../sekino-susskind-2008-bell-injection-sustained-dephasing/evidence/20261208-phase-d-frontier-ten-sekino-susskind-bell-scope-audit.md)
- [Related result: manuscript 049](../sekino-susskind-2008-bell-injection-sustained-dephasing/README.md)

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
@misc{NTMath:sekino-susskind-2008-magnetization-pulse,
  author = {Tariq, Najam},
  title = {{Erasing two computational basis states does not certify quantum erasure}},
  year = {2026},
  month = dec,
  date = {2026-12-09},
  howpublished = {Mathematics, manuscript 050},
  note = {najam-tariq/math, preprints/sekino-susskind-2008-magnetization-pulse/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-050) · [All papers](../)
