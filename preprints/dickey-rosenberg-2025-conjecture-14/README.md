# [Binary trees maximizing histories with simultaneous branching](paper.pdf)

Najam Tariq · December 3, 2026

**063 · Combinatorics · Theorem**

[Paper PDF](paper.pdf) · [Paper TeX](build/source/main.tex) · [One-page summary](../../reasoning_traces/branching-histories.pdf) · [Summary TeX](../../reasoning_traces/branching-histories.tex) · [Formal scope](../../lean/docs/063.md)

## Abstract

We prove both parts of Dickey and Rosenberg’s conjecture on histories with simultaneous branching. For each number of occupied event slots, the specified binary tree shape maximizes the number of surjective histories. A comparison of two subtrees preserves the occupied slots as it moves internal vertices to their union and intersection. Strictness in the case without ties gives uniqueness for the total count over all slot numbers.

## Source question

Which rooted binary tree shapes maximize the number of histories when incomparable branching events may be simultaneous?

## Formal statement

Both clauses of Dickey–Rosenberg Conjecture 14 are proved. The specified binary shape maximizes the exact count of surjective histories at every event count, and its total is strictly greater for every different unordered shape. The proof of strictness is kernel checked independently of the published no-ties theorem.

## References and verification

[Dickey and Rosenberg (2025), Conjecture 14](https://arxiv.org/html/2511.16799v1) · §3.2.3, Conjecture 14(i)–(ii); §2 and Theorem 7

[Research note](evidence/REVIEW.md) · [Evidence](evidence/) · [Lean declaration](../../lean/NT/Combinatorics/DickeyRosenberg/Main.lean#L14) · [Reference statement](../../lean/ComparatorChallenges/DickeyRosenberg.lean)

## Additional evidence

- [Original subtree comparison](evidence/record-f048.json)
- [Separate review of the slot argument](evidence/record-f052.json)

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
@misc{NTMath:dickey-rosenberg-2025-conjecture-14,
  author = {Tariq, Najam},
  title = {{Binary trees maximizing histories with simultaneous branching}},
  year = {2026},
  month = dec,
  date = {2026-12-03},
  howpublished = {Mathematics, manuscript 063},
  note = {najam-tariq/math, preprints/dickey-rosenberg-2025-conjecture-14/paper.pdf}
}
~~~

[Manuscript map](../../CONTENTS.md#family-063) · [All papers](../)
