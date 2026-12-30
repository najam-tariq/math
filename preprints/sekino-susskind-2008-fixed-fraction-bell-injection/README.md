# [Fixed-fraction cut estimates do not control the largest cut below half](paper.pdf)

Najam Tariq · December 9, 2026

**051 · Quantum information · Obstruction**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/sub-half-cuts.pdf) · [Summary TeX](../../reasoning_traces/sub-half-cuts.tex) · [Formal scope](../../lean/docs/051.md)

## Abstract

For every fixed fraction strictly below one half, a monotone error profile can eventually vanish on all smaller cuts and still equal one on the largest permitted cut at every size. A threshold at one site below half gives an explicit example. This separates two quantifier orders used in scrambling estimates. The construction concerns error profiles and does not by itself assert a physical scrambling law.

## Source question

Does control at every fixed fraction below half imply control on every strictly sub-half cut?

## Formal statement

A monotone family of error profiles vanishes eventually on all cuts below any fixed fraction less than one half. For every system size in the sequence, an allowed larger cut still has error one.

Related: [050 · The limitation of two basis labels](../sekino-susskind-2008-magnetization-pulse/README.md).

## References and verification

[Sekino and Susskind (2008), subsystem size in the scrambling criterion](https://doi.org/10.1088/1126-6708/2008/10/065)

[Scope record](evidence/scope-record.json) · [Lean declaration](../../lean/NT/QuantumInformation/BellFraction/CutScope.lean#L56) · [Reference statement](../../lean/ComparatorChallenges/BellFraction.lean)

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
@misc{NTMath:sekino-susskind-2008-fixed-fraction-bell-injection,
  author = {Tariq, Najam},
  title = {{Fixed-fraction cut estimates do not control the largest cut below half}},
  year = {2026},
  month = dec,
  date = {2026-12-09},
  howpublished = {Mathematics, manuscript 051},
  note = {najam-tariq/math, preprints/sekino-susskind-2008-fixed-fraction-bell-injection/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-051) · [All papers](../)
