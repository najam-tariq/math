# [Three-body Bell dephasing and the Sekino–Susskind scrambling-time bound](paper.pdf)

Najam Tariq · December 8, 2026

**049 · Quantum information · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/largest-cut.pdf) · [Summary TeX](../../reasoning_traces/largest-cut.tex) · [Formal scope](../../lean/docs/049.md)

## Abstract

We construct a three-body model that rescrambles an appended quantum input faster than the stated logarithmic time bound. A complementary-purity estimate controls every physical cut strictly below half, including the largest permitted cut, using one pure reservoir per size. A fixed local dimension suffices for any specified accuracy. For vanishing error the local dimension grows slowly with system size.

## Source question

Must rescrambling after an input is appended to a scrambled reservoir take at least logarithmic time under the stated few-body condition?

## Formal statement

Lean checks the counterexample to the literal three-body scrambling-time bound of Eq. (2.4): one pure reservoir per size, every strictly sub-half physical cut, every finite reference, both pure-input observables, and trace distance for all mixed inputs. It checks the fixed-dimension constant window and full Gibbs comparison, and the growing family's vanishing error before every positive logarithmic bound.

## References and verification

[Sekino and Susskind (2008), equation 2.4](https://doi.org/10.1088/1126-6708/2008/10/065) · Printed pp. 3–5, appended-qubit scrambling definition and Eq. (2.4), tau >= C(beta) log N under unrestricted fixed support size per term.

[Research note](evidence/20261208-phase-d-frontier-ten-sekino-susskind-largest-cut-qudits.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/QuantumInformation/BellInjection/AppendedInputScrambling.lean#L123) · [Reference statement](../../lean/ComparatorChallenges/BellInjection.lean)

## Additional evidence

- [Statement and hypotheses](evidence/20261208-phase-d-frontier-ten-sekino-susskind-admission.md)
- [Scope correction for the earlier qubit example](evidence/20261208-phase-d-frontier-ten-sekino-susskind-bell-scope-audit.md)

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
@misc{NTMath:sekino-susskind-2008-bell-injection-sustained-dephasing,
  author = {Tariq, Najam},
  title = {{Three-body Bell dephasing and the Sekino–Susskind scrambling-time bound}},
  year = {2026},
  month = dec,
  date = {2026-12-08},
  howpublished = {Mathematics, manuscript 049},
  note = {najam-tariq/math, preprints/sekino-susskind-2008-bell-injection-sustained-dephasing/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-049) · [All papers](../)
