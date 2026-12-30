# Kontsevich's two KdV conjectures: original source and admission

December 5, 2026 (America/Los_Angeles). Maxim Kontsevich, *Intersection Theory on the Moduli Space of Curves and the Matrix Airy Function*, *Communications in Mathematical Physics* 147(1), 1–23 (1992), [DOI 10.1007/BF02099526](https://doi.org/10.1007/BF02099526). The [Springer publisher deposit](https://api.crossref.org/works/10.1007/BF02099526) identifies the exact original as a journal article, dated June 1992, with the same volume, issue, pages and links marked `vor`; see the [journal scope](https://link.springer.com/journal/220/aims-and-scope). The author-hosted journal scan carries the Springer heading, received and revised dates, and continuous printed pages. The [journal page, printed p. 12 / PDF page 12](https://www.ihes.fr/~maxim/TEXTS/Intersection%20theory%20and%20Airy%20function.pdf#page=12) states in §3.4 (visually checked; notation transcribed in LaTeX):

> Conjecture 3.1. \(Z(t_*,s_*)\) is a \(\tau\)-function for KdV-hierarchy in variables \(T_{2i+1}:=t_i/(2i+1)!!\) for arbitrary \(s_*\).

> Conjecture 3.2. \(Z(t_*,s_*)\) is a \(\tau\)-function for KdV-hierarchy in variables \(T_{2i+1}:=s_i/(2i+1)\) for arbitrary \(t_*\).

The paper calls them two dual conjectures, expressing uncertainty about their truth. They assert different differential identities with respect to disjoint sets of variables. The [exact OpenAlex record W1972563066](https://api.openalex.org/works/W1972563066?select=id,doi,display_name,cited_by_count,primary_location,type) returned **1,730 citations** on December 5, matching the DOI and reporting `publishedVersion` in *Communications in Mathematical Physics*. No counts were combined.

**Exact conventions.** The image of [printed p. 3](https://www.ihes.fr/~maxim/TEXTS/Intersection%20theory%20and%20Airy%20function.pdf#page=3) gives \(t_j(\Lambda)=-(2j-1)!!\operatorname{tr}(\Lambda^{-2j-1})\); the leading minus sign is missing from some extracted text. The measure \(\mu_\Lambda\) is the probability measure on Hermitian matrices with density proportional to \(\exp(-\operatorname{tr}(X^2\Lambda)/2)\), for positive definite \(\Lambda\). In §3.3, immediately before the conjectures, \(Z\) with these \(t\)-variables is the asymptotic series of the Gaussian expectation of
\[
\exp\!\left(\mathrm i\sum_{j\ge0}(-1/2)^j\frac{s_j}{2j+1}\operatorname{tr}X^{2j+1}\right).
\]
The paper states that coefficients in the formal \(s\)-series are polynomials in \(t\); at the finite coefficients used here the Gaussian expectation gives those polynomials. The Gaussian is normalized, and the coefficient includes \(\mathrm i=\sqrt{-1}\). Theorem 1.2 is the ordinary Witten–Kontsevich theorem at the cubic slice, separate from 3.1 and 3.2. Conjectures 3.3 and 3.4 are also distinct.
