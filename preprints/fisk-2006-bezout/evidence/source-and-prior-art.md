# Source eligibility and prior-art screen

Checked 2026-12-04. Native thread [internal session].

## Original and measured citations

Steve Fisk, *Polynomials, roots, and interlacing*, original research preprint publicly posted at [arXiv:math/0612833v1](https://arxiv.org/abs/math/0612833v1) on 28 December 2006, DOI [10.48550/arXiv.math/0612833](https://doi.org/10.48550/arXiv.math/0612833). The [version 1 PDF](https://arxiv.org/pdf/math/0612833v1#page=737), printed p. 723 (PDF page 737), was visually checked: Question 210 asserts entrywise Hurwitz stability of the coefficient Bézout matrix in \(y\) under \(f,g\in\mathcal P_2^{\mathrm{pos}}\). The formula and quantifiers also appear in [v2, 11 March 2008, Question 190](https://arxiv.org/pdf/math/0612833v2#page=755); see v2 Definition 10.30 for strict positivity, Definition 21.1 for Hurwitz stability, and §9.11 for the coefficient interpretation of the Bézout matrix. The two versions are the same source work; their citations are not added.

- [OpenAlex W1554584783](https://openalex.org/W1554584783), **141** citations, same title, DOI, year, and preprint type. [Exact API response URL](https://api.openalex.org/works/https://doi.org/10.48550/arxiv.math/0612833?select=id,doi,display_name,cited_by_count,publication_year,type).
- [Semantic Scholar e5389d870b90004564eb9e1e163a64a8bff6a1f3](https://www.semanticscholar.org/paper/e5389d870b90004564eb9e1e163a64a8bff6a1f3), **106** citations, matching arXiv identifier, title, and 2006 year. [Exact API response URL](https://api.semanticscholar.org/graph/v1/paper/ARXIV:math/0612833?fields=paperId,title,year,citationCount,url).
- Counts were retrieved on 2026-12-04 from the indices via those identifier lookups. Both independently clear 101; neither is a survey proxy.

## Prior-art screen, independent of citation eligibility

On 2026-12-04, searched the exact numbering in both versions, original title and identifier, the phrase “stable polynomials in y” with author and Bézout/Bezout variants, and variants with Hurwitz, entrywise stability, upper half-plane, coefficient matrix, and counterexample. Searched arXiv and web-indexed literature, MathDB and public counterexample repositories. Inspected the same manuscript's Bézout discussion and the nearby claims that actually have counterexamples:

- [TrureTuring's Toeplitz counterexample and Principia receipt](https://www.trureturing.org/research/fisk10-toeplitz/) records prior counterexamples to Fisk's single-input coefficient-Toeplitz minor conjecture (v2 Conjecture 21.84 / Question 189, v1 Question 209). That matrix is not the two-input divided-difference coefficient matrix in Question 210.
- [Shivam Patel's counterexample](https://mathdb.com/p/380287/the-three-matrix-coefficient-minor-stability-conjecture) addresses the three-positive-matrix determinant's coefficient minors (v2 Conjecture 21.90). It is a different assertion from Question 210.
- Queried the [Principia public tree](https://api.github.com/repos/PrincipiaMathOrg/math-solutions/git/trees/main?recursive=1) (head a1b33719539381f690f2658716ce496d796bd7c9, 2095 paths, not truncated) and [Solved Conjectures public tree](https://api.github.com/repos/1337isnot1337/solved-conjectures/git/trees/main?recursive=1) (head f80374b50ee926c3324ab5b2e51ea6b87f142292, 22489 paths, not truncated) for the author, both accents of Bézout and the two indexed nearby problems. The matching Principia path is Problem380286, the different Toeplitz claim. No matching path in the latter tree. Path checks do not index all text and are only supplementary.
- References on positive definiteness of a Bézout matrix for each real argument, the Hurwitz matrix of one polynomial, or Hurwitz tests on principal minors do not by themselves give a prior example to the entrywise claim. In fact the joint-input condition in the proof can hold even though one entry has a root in the right half-plane.

No prior refutation of the exact two-input entrywise question was found in those sources. This is a bounded prior-art screen and does not establish world priority. The determinant pencils and right-half-plane witness were chosen by hand in the native chat. Nearby Toeplitz and three-matrix postings were used for scope/priority screening; no construction or matrix data were taken from them. No Cairn work is credited.

### Frozen bibliographic data

See [machine-readable source receipts](citation-receipt.json), separate from the mathematical proof.
