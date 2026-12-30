# [A Fourier-tail correction in the Cohn–Elkies lifting problem](paper.pdf)

Najam Tariq · December 4, 2026

**014 · Discrete geometry · Obstruction**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/fourier-tail.pdf) · [Summary TeX](../../reasoning_traces/fourier-tail.tex) · [Formal scope](../../lean/docs/014.md)

## Abstract

The Fourier tail of a proposed spline contributes a linear term that removes an apparent contradiction in the lifting argument. We compute its coefficient, derive a necessary identity for the weighted slopes of a lift, and rule out a separate finite-difference construction. The slope identity does not exclude a lift of the spline itself. The general lifting problem remains undecided by these tests.

## Source question

What conditions must a Cohn–Elkies lift satisfy, and does the spline argument give a contradiction?

## Formal statement

The corrected Fourier slope is c + 5/12, which removes the apparent contradiction. The weighted-slope identity is necessary for a lift. A separate finite-difference construction fails; neither test rules out a lift of the spline itself.

The source record includes a superseded claim. Start with the Fourier correction below.

## References and verification

[Cohn and Elkies (2003), Conjecture 7.2](https://doi.org/10.4007/annals.2003.157.689) · Conjecture 7.2, second clause

[Fourier correction](evidence/20261204-cohn-elkies-lift-tail-correction.md) · [Earlier draft](evidence/20261204-cohn-elkies-no-lift-counterexample.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/DiscreteGeometry/LiftingGap/Main.lean#L45) · [Reference statement](../../lean/ComparatorChallenges/LiftingGap.lean)

## Additional evidence

- [Flatness and decay](evidence/20261204-cohn-elkies-flat-optimizer-decay-obstruction.md)
- [Rational sampling test](evidence/20261204-cohn-elkies-rational-fiber-lift-test.md)
- [Shifted second moment](evidence/20261204-cohn-elkies-shifted-second-moment-test.md)
- [Cardinal tent test](evidence/20261204-cohn-elkies-spline-lift-cardinal-tent-test.md)
- [Gaussian correction test](evidence/20261204-cohn-elkies-spline-lift-gaussian-test.md)
- [Earlier one-dimensional conditions](evidence/20261204-cohn-elkies-one-dimensional-lifts.md)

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
@misc{NTMath:cohn-elkies-2003-lifting,
  author = {Tariq, Najam},
  title = {{A Fourier-tail correction in the Cohn–Elkies lifting problem}},
  year = {2026},
  month = dec,
  date = {2026-12-04},
  howpublished = {Mathematics, manuscript 014},
  note = {najam-tariq/math, preprints/cohn-elkies-2003-lifting/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-014) · [All papers](../)
