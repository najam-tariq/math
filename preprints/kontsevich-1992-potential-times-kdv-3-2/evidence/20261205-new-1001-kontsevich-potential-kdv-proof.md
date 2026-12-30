# Kontsevich Conjecture 3.2 fails in the potential variables

December 5, 2026. Solo hand counterexample to [the exact printed p. 12 prediction and 1,730-citation original](20261205-new-1001-kontsevich-airy-source.md). The normalizations below are the printed ones.

A necessary KdV tau-function identity in the standard odd times is \((D_1^4-4D_1D_3)\tau\cdot\tau=0\), with \(D\) the bilinear Hirota derivative (e.g. [Alexandrov, *KdV solves BKP*](https://doi.org/10.1073/pnas.2101917118)). For \(F=\log\tau\), expansion and division by \(2\tau^2\) give
\[
F_{1111}+6 F_{11}^2-4 F_{13}=0.
\]
This uses \(\tau\) with invertible constant term and is valid for the formal series.

For Conjecture 3.2 set \(T_1=x=s_0\), \(T_3=y=s_1/3\); put \(s_{j\ge2}=0\). Specialize the fixed \(t\)-parameters by a scalar positive \(\Lambda=(\lambda)\), and write \(v=1/\lambda\). With \(X\) a centered real Gaussian of variance \(v\), the formal series is
\[
Z=\mathbb E\exp(\mathrm i x X-\mathrm i y X^3/2).
\]
Let \(F=\log Z\). At \(y=0\), \(F=-vx^2/2\), so \(F_{11}=-v\), \(F_{1111}=0\). Differentiating once in \(y\) at zero uses the Gaussian tilted by \(\exp(\mathrm i x X)\). Its formal mean is \(\mathrm i v x\) and variance \(v\) (complete the square as a moment identity, without needing convergence of an integral with complex parameters). Therefore
\[
F_3(x,0)=-\tfrac{\mathrm i}{2}\left((\mathrm i v x)^3+3v\,\mathrm i v x\right)
=\tfrac32 v^2x-\tfrac12 v^3x^3,
\qquad
F_{13}(x,0)=\tfrac32v^2-\tfrac32v^3x^2.
\]
The first KdV identity would require \(0+6v^2-4F_{13}=0\), but the residual is exactly \(6v^3x^2\). It agrees at \(x=0\) and fails at the next even coefficient. In terms of the field \(U=F_{11}\), this also violates the actual evolution equation: \(U\) is spatially constant at \(y=0\), yet \(\partial_y U=-3v^3x\).

**Arbitrarily large matrices and the formal specialization.** For positive diagonal \(\Lambda\) in any size, the linear tilt shifts \(X\) formally to \(X+\mathrm i x\Lambda^{-1}\) and changes no covariance. Thus \(F(x,0)=-x^2\operatorname{tr}(\Lambda^{-1})/2\). In \(F_3(x,0)=-\mathrm i\mathbb E\operatorname{tr}(X+\mathrm i x\Lambda^{-1})^3/2\), the coefficient of \(x^3\) is \(-\operatorname{tr}(\Lambda^{-3})/2\); centered odd terms vanish and the others are at most linear in \(x\). The coefficient of \(x^2\) in the residual is therefore \(6\operatorname{tr}(\Lambda^{-3})\) in every size. It is nonzero also under the formal scaling \(\Lambda=\lambda I_N\), as the coefficient \(6N\lambda^{-3}\). Thus this is a failure at a finite asymptotic coefficient and does not rely on identifying independent external times at size one.

This disproves the asserted tau-function property in the potential variables. It does not dispute the usual cubic model's hierarchy in the external variables. Constructed and checked by hand in this native chat, with no independent verification. See the [separate priority screen](20261205-new-1001-kontsevich-airy-prior-art.md).
