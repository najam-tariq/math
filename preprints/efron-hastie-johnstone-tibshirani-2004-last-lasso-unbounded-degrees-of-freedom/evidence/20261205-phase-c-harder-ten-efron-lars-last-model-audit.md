# Same-author verification and earlier work: the last two-predictor Lasso fit

December 5, 2026 Pacific. Separate check of the
[explicit witness and covariance proof](20261205-phase-c-harder-ten-efron-lars-unbounded-df.md).
[Published-statement and citation receipt](20261205-phase-c-harder-ten-efron-lars-last-model-admission.md).

## Scope and mathematical checks

- **The actual conjectural approximation.** The [original
  printed p. 426](https://sites.stat.washington.edu/courses/stat527/s14/readings/efronetal04.pdf#page=20)
  predicts a good approximation by the nonzero predictor count
  at the *last* fit of that size on the forward Lasso path.
  The four-column design is centered, normalized and full rank,
  with independent Gaussian observation errors as in the
  original model. This is an unbounded relative and absolute
  error at fixed \(k=2\), not just a failure of exact equality.
  It makes no assertion about the original diabetes design,
  about the positive cone, or about a fixed penalty.
- **Knot selection and absence of a tie rule.** Read the path
  from zero penalty upwards. On both sides it first drops
  column 4 with its coefficient negative from the least-squares
  fit, leaving three active columns. On one side column 3
  then drops before 4 rejoins, so the last two-column forward
  fit is supported on \(\{1,2\}\). On the other side 4
  rejoins first; 3 subsequently leaves while 4 has a strictly
  positive coefficient. Only later does 2 leave and deliver
  the last two-column forward fit, on \(\{1,4\}\).
  When 3 is inactive after the switch, its residual
  correlation's slope \(-1/7\) keeps it strictly inside
  both KKT bounds, so it does not interrupt the latter
  segment. These are exact support changes on open
  half-neighborhoods. The boundary itself need never be
  assigned a fit, as the four Gaussian correlations have
  a density. The true mean of the finite witness is strictly
  to one side as well.
- **The jump matters for the covariance.** The central
  positive-side terminal penalty is \(17/10\) and its fit
  is \(X_1+X_4/2\). The opposite-side limit is \(2X_1+X_2\).
  The normal \(g=(2e_3+\sqrt6 e_4)/5\) is orthogonal to
  \(X_1,X_2\) and has \(g^{\mathsf T}X_4=8/25\), so the
  jump has normal component \(4/(5\sqrt{10})>0\).
  The covariance limit is the direct expectation of this
  jump against a truncated first Gaussian moment. Taking
  a divergence of a locally linear path and ignoring the
  interface would miss the effect.
- **Explicit finite bound.** With \(\sigma=10^{-6}\) and
  the mean displaced by one \(\sigma\) in the positive
  normal direction, the normalized covariance is bounded
  below by its half-space value minus \(100\sigma\) and
  a tail less than \(10^{-6}\). The half-space value is
  greater than \(1/30\), yielding \(df>25{,}000\) without
  numerical integration. This also persists as a strict
  error on an open neighborhood. Scaling the mean by
  \(1/\sigma\) produces the same phenomenon with unit
  variance. Nothing in the model has to become
  rank-deficient or use an incorrect knot.

## Prior art and provenance

[Zou–Hastie–Tibshirani (2007), §3, printed pp. 2183–2185
and Fig. 4](https://pages.stat.wisc.edu/~wahba/stat860/pdf1/zou.hastie.tibshirani.lasso09.pdf#page=11)
explicitly study this stopping rule. They prove the
positive-cone case and show small apparent departures
from equality by Monte Carlo at the 64-predictor
diabetes-derived design. That is earlier negative evidence
for exact equality, and is not being rediscovered or
represented as a theorem of unbounded error. They
expressly say the number of predictors remains a good
approximation despite the discrepancy. The present
result proves that the approximation itself can be
arbitrarily poor, even for four predictors and \(k=2\).

[Mikkelsen–Hansen (2018)](https://doi.org/10.1214/17-AIHP822)
establish general discontinuity corrections and treat
best subset and Lasso–OLS, not this estimator, which
retains the penalized fit at the last selected knot.
[Tibshirani–Taylor (2012)](https://arxiv.org/abs/1111.0653)
address fixed tuning. The identity between covariance
degrees of freedom and expected support size in that
setting is not contradicted.

The new pieces are the four-column construction,
the explicit order reversal of the insertion and deletion
events, and the hand derivation of an unbounded and
quantitatively large covariance error for the actual rule.
Exact-title, DOI, “last model,” “LARS–Lasso,” “covariance,”
“discontinuous,” “unbounded,” and “counterexample” searches
located the neighboring results above, but no earlier
proof of unboundedness for that rule. Historical priority
is unknown. Construction and check were done in the
same native chat and are not independent proof reviews.
No computational witness search, compilation claim, or
publication.
