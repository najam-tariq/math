# [Sixteen consecutive integers and the Erdős–Selfridge small-prime product problem](paper.pdf)

Najam Tariq · December 4, 2026

**059 · Number theory · Counterexample**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/small-prime-parts.pdf) · [Summary TeX](../../reasoning_traces/small-prime-parts.tex) · [Formal scope](../../lean/docs/059.md)

## Abstract

For sixteen consecutive integers, take the largest divisor of each supported on primes below sixteen. We use simultaneous congruences with exponent eight to make all 136 unordered products of two such divisors distinct, including squares. The Lean proof verifies the same conclusion with a different block, starting at 22126933374. Both disprove the proposed threshold of sixteen.

## Source question

Among sixteen consecutive integers, must two unordered products of their small-prime parts be equal?

## Formal statement

The manuscript constructs a block by congruences with exponent eight. Lean proves the same existential conclusion with a different witness: n = 22126933373, so the block is n + 1 through n + 16. For this block Lean checks that the listed factors are the largest admissible divisors and that all 136 products with nondecreasing indices are distinct.

## References and verification

[Original PDF, page 10](https://combinatorica.hu/~p_erdos/1975-46.pdf#page=10) · [Edition record](evidence/source-edition.json)

[Erdős and Selfridge (1975), Section 4](https://doi.org/10.1215/ijm/1256050816) · §4, p. 301 (1975)

[Research note](evidence/counterexample-k16.tex) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/NumberTheory/SmallPrimeParts.lean#L55) · [Reference statement](../../lean/ComparatorChallenges/SmallPrimeParts.lean)

## Additional evidence

- [Bibliographic record](evidence/openalex-original.json)
- [Check the manuscript’s congruences and 136 products](evidence/check-congruences.py)
- [Check a different block starting at 22,126,933,374](evidence/erdos-selfridge-16.py)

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
@misc{NTMath:erdos-selfridge-1975-small-prime-parts,
  author = {Tariq, Najam},
  title = {{Sixteen consecutive integers and the Erdős–Selfridge small-prime product problem}},
  year = {2026},
  month = dec,
  date = {2026-12-04},
  howpublished = {Mathematics, manuscript 059},
  note = {najam-tariq/math, preprints/erdos-selfridge-1975-small-prime-parts/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-059) · [All papers](../)
