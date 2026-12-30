# [Equal interaction blocks can reverse May’s stability prediction](paper.pdf)

Najam Tariq · December 5, 2026

**034 · Network science · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/interaction-blocks.pdf) · [Summary TeX](../../reasoning_traces/interaction-blocks.tex) · [Formal scope](../../lean/docs/034.md)

## Abstract

We compare centered Gaussian interaction matrices with the same population, connectance and damping. The probability of stability tends to one under three unstructured support laws but to zero for a suitable family of equal blocks. A determinant bound controls the unstructured case. In the block model a rare positive block becomes likely somewhere among many independent copies.

## Source question

At equal interaction strength and connectance, does organizing the support into equal blocks improve linear stability?

## Formal statement

At matched population, connectance, damping and centered independent Gaussian weights, stability tends to one under each of three unstructured support laws and to zero for equal blocks. The exact total and row counts, weakly connected block variant, and fixed fraction of the nominal stability threshold are verified.

## References and verification

[Robert May (1972), block organization](https://gwern.net/doc/sociology/1972-may.pdf#page=2) · p. 414, final substantive paragraph before funding; random ensemble and stability criterion on pp. 413–414

[Research note](evidence/20261205-ten-distinct-papers-may-block-stability-disproof.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/NetworkScience/NetworkStability/Comparison.lean#L198) · [Reference statement](../../lean/ComparatorChallenges/NetworkStability.lean)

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
@misc{NTMath:may-1972-centered-equal-block-stability-reversal,
  author = {Tariq, Najam},
  title = {{Equal interaction blocks can reverse May’s stability prediction}},
  year = {2026},
  month = dec,
  date = {2026-12-05},
  howpublished = {Mathematics, manuscript 034},
  note = {najam-tariq/math, preprints/may-1972-centered-equal-block-stability-reversal/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-034) · [All papers](../)
