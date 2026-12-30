# Efron–Hastie–Johnstone–Tibshirani (2004): degrees of freedom at the last Lasso model of a given size

December 5, 2026 Pacific. Bradley Efron, Trevor Hastie, Iain
Johnstone and Robert Tibshirani, “Least Angle Regression,”
*Annals of Statistics* **32**(2), 407–451 (original article;
discussion and rejoinder through p. 499), DOI
[10.1214/009053604000000067](https://doi.org/10.1214/009053604000000067).
[Institute of Mathematical Statistics version of record](https://projecteuclid.org/journals/annals-of-statistics/volume-32/issue-2/Least-angle-regression/10.1214/009053604000000067.full);
[peer-reviewed publication record at the author institution's repository](https://scholarship.miami.edu/esploro/outputs/journalArticle/Least-angle-regression/991031598666102976).
The exact DOI-matched [OpenAlex W2063978378](https://api.openalex.org/works/https://doi.org/10.1214/009053604000000067?select=id,doi,display_name,cited_by_count,publication_year,primary_location)
has **10,795** citations, 2004, journal article in the
*Annals of Statistics*, \(\texttt{publishedVersion}\).
Retrieved December 5, 2026 Pacific (December 6 UTC).
No count borrowed from Tibshirani (1996), a technical
report, or the independent follow-up. No matching history
in the Phase C exclusions or prior campaign tallies.

**Exact original claim.** [Published p. 426, §4, immediately
before §4.1](https://sites.stat.washington.edu/courses/stat527/s14/readings/efronetal04.pdf#page=20):
the “degrees of freedom is well approximated by the number
of nonzero predictors in the model.” They define
\(\ell(k)\) as the last Lasso fit of size \(k\), display
\(df(\widehat\mu_{\ell(k)})\doteq k\), and say they do not yet
have mathematical support. Use their approximation symbol;
the original is not an exact-equality theorem. This is a
specific proposed degrees-of-freedom formula for their
Lasso procedure, with explicit estimator and index, following
their ordinary LARS calculation. It is not an incidental
comment about a particular data set. The full verbatim
paragraph is at the linked printed page. The covariance
definition and independent Gaussian observation model
are in [§4, printed pp. 423–424, equations (4.1), (4.4)](https://sites.stat.washington.edu/courses/stat527/s14/readings/efronetal04.pdf#page=17).

**Strict test of the intended approximation.** Show that at
fixed \(k=2\), with full-rank centered unit columns and the
original Gaussian independent-error model, the covariance
degrees of freedom of the last Lasso fit with two nonzero
coefficients grows without bound. This is strictly stronger
than finding a small nonzero departure from an exact equality
that the original did not assert. It leaves untouched the
ordinary LARS estimator (without dropout), fixed-penalty
Lasso, and the positive-cone subclass.

**Independent follow-up.** [Zou–Hastie–Tibshirani, *Annals
of Statistics* 35 (2007), 2173–2192, §3, Lemmas 7–8 and
Fig. 4](https://pages.stat.wisc.edu/~wahba/stat860/pdf1/zou.hastie.tibshirani.lasso09.pdf#page=11),
DOI [10.1214/009053607000000127](https://doi.org/10.1214/009053607000000127),
is independently led by Hui Zou and studies exactly the
last-size-\(k\) rule. It gives a rigorous positive-cone
subclass, establishes the locally linear trace on regular
cells, and finds departures from equality in a Monte Carlo
example. It explicitly continues to regard \(k\) as a good
approximation outside the guaranteed subclass. The simulation
is prior evidence against exact equality; do not claim to be
the first to notice any discrepancies. A rigorous unbounded
error for the exact estimator would go beyond those departures
and rules out a uniform predictor-count calibration for
the proposed fit.

**Opening prior-art screen.** Searches on original title,
DOI, last model, LARS–Lasso, degrees of freedom,
discontinuity, counterexample and unbounded error recovered
the above direct paper and general discontinuity formulas
such as [Mikkelsen–Hansen (2018)](https://doi.org/10.1214/17-AIHP822).
The latter’s Lasso–OLS estimator refits a selected support;
it is not this last-knot estimator. [Tibshirani–Taylor
(2012)](https://arxiv.org/abs/1111.0653) handle fixed
penalty instead of this random knot. No earlier proof
of unbounded degrees of freedom for this exact rule was
found in the checked sources. World priority is unknown.
