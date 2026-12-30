# [Why quotient counts do not suffice in the Herzog–Schönheim problem](paper.pdf)

Najam Tariq · December 3, 2026

**062 · Group theory · Obstruction**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/quotient-counts.pdf) · [Summary TeX](../../reasoning_traces/quotient-counts.tex) · [Formal scope](../../lean/docs/062.md)

## Abstract

We construct subgroups of pairwise distinct indices whose cosets can satisfy exact fiber counts in every quotient under the specified valuation bounds. No choice of translates partitions the group. The example uses a product of alternating groups in which the quotients discard coordinates that force an overlap. It identifies a limitation of quotient tests, leaving the unrestricted Herzog–Schönheim conjecture open.

## Source question

Do exact counts in the specified quotients suffice for a genuine coset partition?

## Formal statement

The explicit alternating-product family admits one placement with exact counts in each specified quotient, yet no placement partitions the group. The proof establishes a nonconverse for quotient tests; the unrestricted partition conjecture is a different question.

The [definition of the proposition](../../lean/NT/GroupTheory/CosetPartitions/PacketLabels.lean#L62) spells out the quotient conditions and the failure of the converse.

Related: [061 · The almost simple case](../herzog-schonheim-almost-simple/README.md).

## References and verification

[Herzog and Schönheim (1974), Erdős problem 274](https://www.erdosproblems.com/274) · Erdős Problem 274, paragraph giving the arbitrary-group Herzog–Schönheim formulation

[Research note](evidence/valuation-and-displacement.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/GroupTheory/CosetPartitions/PrimeAggregateCertificate.lean#L661) · [Reference statement](../../lean/ComparatorChallenges/CosetPartitions.lean)

## Additional evidence

- [Original partition-sum and norm lemmas](evidence/PartitionSum.lean)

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
@misc{NTMath:herzog-schonheim-full,
  author = {Tariq, Najam},
  title = {{Why quotient counts do not suffice in the Herzog–Schönheim problem}},
  year = {2026},
  month = dec,
  date = {2026-12-03},
  howpublished = {Mathematics, manuscript 062},
  note = {najam-tariq/math, preprints/herzog-schonheim-full/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-062) · [All papers](../)
