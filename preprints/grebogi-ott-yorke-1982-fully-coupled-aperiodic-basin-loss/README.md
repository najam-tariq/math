# [An aperiodic basin crisis with no autonomous proper coordinate subsystem](paper.pdf)

Najam Tariq · December 5, 2026

**043 · Dynamical systems · Construction**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/aperiodic-crisis.pdf) · [Summary TeX](../../reasoning_traces/aperiodic-crisis.tex) · [Formal scope](../../lean/docs/043.md)

## Abstract

We construct smooth coupled maps in which a chaotic attractor meets its basin boundary along an aperiodic rotating circle. No nonempty proper subset of the coordinates evolves autonomously. An interior fixed point excludes an irrational rotation factor of the entire critical upper core. After contact, almost every point in the specified window eventually stays in a lower band. These exclusions do not rule out other symmetries.

## Source question

Can a basin crisis occur on an aperiodic circle without an autonomous coordinate subsystem or a global irrational rotation factor on the critical core?

## Formal statement

For the exhibited open family of smooth maps, the critical support meets the basin frontier along an aperiodic rotating circle. Every nonempty proper coordinate subset depends on an omitted input. A fixed point in the critical upper core excludes an irrational rotation factor of that entire core. Above contact, almost every point in the specified window eventually remains in the low band. This does not prove absence of symmetry in general or prevalence among arbitrary smooth systems.

## References and verification

[Grebogi, Ott and Yorke (1982), footnote 14](https://doi.org/10.1103/PhysRevLett.48.1507) · Printed p. 1510, footnote 14; symmetry-necessity assertion for alternatives to the periodic-orbit mechanism of p. 1507

[Research note](evidence/20261205-phase-c-harder-ten-goy-full-upper-basin.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/DynamicalSystems/BasinCrisis/FullyCoupledAperiodicBasinLoss.lean#L23) · [Reference statement](../../lean/ComparatorChallenges/BasinCrisis.lean)

## Additional evidence

- [Earlier contact model](evidence/20261205-phase-c-harder-ten-goy-aperiodic-contact.md)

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
@misc{NTMath:grebogi-ott-yorke-1982-fully-coupled-aperiodic-basin-loss,
  author = {Tariq, Najam},
  title = {{An aperiodic basin crisis with no autonomous proper coordinate subsystem}},
  year = {2026},
  month = dec,
  date = {2026-12-05},
  howpublished = {Mathematics, manuscript 043},
  note = {najam-tariq/math, preprints/grebogi-ott-yorke-1982-fully-coupled-aperiodic-basin-loss/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-043) · [All papers](../)
