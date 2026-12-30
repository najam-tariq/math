# Cohn–Elkies 7.2, second clause: rational sampling constraints on every one-dimensional lift

2026-12-04. Solo pen-and-paper test, **no disproof**. [Published claim and exact 580-citation admission](20261204-cohn-elkies-one-dimensional-lifts.md). This is a new necessary condition, not a restriction on any chosen representation of the correction. It uses nonnegativity of the Fourier transform and its exact mass on each translate of the integer lattice. The archived spline [still does not have a verified no-lift proof](20261204-cohn-elkies-lift-tail-correction.md).

## A rational sampling inequality

Suppose an admissible optimal \(g\) in dimension one has an optimal lift \(f\). The sign radius is one. By symmetrization take \(f\) even and write \(b=f(0)=\widehat f(0)>0\). Poisson on \(\mathbb Z\), \(f(n)\le0\) for every nonzero integer and \(\widehat f\ge0\) force both \(f\) and \(\widehat f\) to vanish there. Thus
\[
\sum_{m\in\mathbb Z}\widehat f(m+t)=b\qquad(t\in\mathbb R).
\]
The sums converge uniformly for \(t\) in a compact interval, by admissibility. Equivalently this identity follows by taking Fourier coefficients of the continuous periodization. Fourier inversion now gives for any real \(c_1,\ldots,c_{q-1}\)
\[
\sum_{j=1}^{q-1}c_j f(j/q)
\ \le\
b\int_{-1/2}^{1/2}\max_{0\le m<q}
\left(\sum_{j=1}^{q-1}c_j\cos(2\pi j(m+t)/q)\right)\,dt .
\]
Indeed group the inverse Fourier integrals into cosets of \(\mathbb Z\). At each \(t\) the numbers \(\widehat f(m+t)/b\) are nonnegative and have sum one, so the integrand divided by \(b\) is an average of the \(q\) cosine scores. This uses every translate, rather than just the elementary positive-definite matrix at three locations.

When \(c_j\ge0\), the inequality also holds with the left side replaced by \(-\sum c_jg(j/q)\), since \(\widehat f=f+g\ge0\). A single coordinate \(j=p\), with \(p,q\) coprime, gives the explicit bound
\[
-g(p/q)\ \le\ f(p/q)\ \le\ b\,\frac{q}{\pi}\sin(\pi/q).
\]
The averaging is over the cosine closest to zero angle among \(q\) equally spaced angles. Writing \(u=pt\) shows that the integral averages over exactly \(p\) periods of that maximum, each obtained by integrating cosine between \(-\pi/q\) and \(\pi/q\).

## Two exact tests with strict inequalities

For \(q=2\) and \(c_1=1\), this gives \(-g(1/2)\le f(1/2)< 2b/\pi\). The strict upper bound follows because on \(-1/2<t<1/2\) the unique maximizing congruence class is \(m=0\bmod 2\). If the integral were an equality, every \(\widehat f(m+t)\) with \(m\) odd would vanish identically on that interval, since each is continuous and the nonnegative deficit integrates to zero. Continuity at the endpoints would then give \(\widehat f(m+1/2)=0\) for every \(m\): for an odd \(m\) approach from the left, and for an even \(m\) approach from the right in the next alias class \(m+1\). This contradicts the mass \(b\) on the half-integer translate.

For \(q=3\), \(c_1=c_2=1\) gives
\[
-g(1/3)-g(2/3)\ \le\ f(1/3)+f(2/3)\ <\frac{9\sqrt3}{4\pi}b.
\]
To calculate the maximum, let \(x_i\) be the three cosines of the angles \(2\pi(m+t)/3\). The score is \(2x_i^2+x_i-1\), so only the smallest and largest \(x_i\) can maximize. The difference of their scores is \((x_{\max}-x_{\min})(1-2x_{\rm mid})\) because their sum is \(-x_{\rm mid}\). For \(-1/2<t<1/2\), the middle cosine is strictly below \(1/2\), so the maximum is uniquely the score of the closest angle to zero, again \(m=0\bmod3\). Integrating \(\cos\theta+\cos2\theta\) over \(-\pi/3\le\theta\le\pi/3\) with density \(3/(2\pi)\) gives \(9\sqrt3/(4\pi)\). Strictness follows as before: at a half-integer, the two one-sided permitted congruence classes are disjoint, so continuity would force all spectral mass there to vanish.

Separately, the spatial periodization gives \(f(1/2)\ge b/2\) since all other points of that translate have absolute value at least \(3/2\). Together the two periodizations give the band \(b/2\le f(1/2)<2b/\pi\). The upper bound is stronger than the elementary three-point bound \(b/\sqrt2\). The \(q=3\) inequality is stronger than the sum of the two one-coordinate upper bounds.

For an optimizer differentiable at every integer, the [earlier first-moment condition](20261204-cohn-elkies-lift-tail-correction.md) gives \(b=2g'(1)\): all nonzero integer derivatives other than at \(\pm1\) vanish at exterior minima, and evenness relates the remaining two. In that case a prospective disproof can check the sample values against \(4g'(1)/\pi\) and \(9\sqrt3 g'(1)/(2\pi)\) directly from \(g\), without making any choice of lift.

## Apply the tests to the archived spline

In the [archived notation](20261204-cohn-elkies-no-lift-counterexample.md), \(h=cT+K,\ c=1/6\), and \(g=\widehat h-h\). The [verified first-moment identity](20261204-cohn-elkies-lift-tail-correction.md) forces \(b=c+1/2=2/3\) for any lift. On \(0\le x\le1\), putting \(w=1-x\) in the spline formulas gives
\[
h(x)=\frac{w}{6}+\frac{(1+w)^2w^2(2+w)}{24}
+\frac{w(1-w^2)(w^2+4)}8 .
\]
It follows that \(h(1/2)=131/384<14/33<2b/\pi\) and \(h(1/3)+h(2/3)=331/486<35/44<9\sqrt3 b/(4\pi)\), using \(\pi<22/7\) and \(\sqrt3>5/3\).

Also \(\widehat h\) is positive at all three points. With \(z=\pi^2x^2\), at \(x=1/2\) it is \((19/30)z^{-1}+(1/2)z^{-2}-z^{-3}>0\) since \(z>2\). At \(x=1/3,2/3\) it is \((37/80)z^{-1}+(27/64)z^{-2}-(27/64)z^{-3}>0\) since \(z>1\). These substitutions use the two sine-power formulas for \(\widehat F_4,\widehat F_6\) in the archived note. Thus neither rational test contradicts a lift of this spline. The gaps are already strict if the positive \(\widehat h\) terms are dropped from the estimates of \(-g\).

**Decision.** Reopen via a new optimizer with a verified large negative rational sample relative to its forced \(b\), or another concrete way of using the rational inequalities. Do not infer a contradiction for the archived optimizer from these tests. Searches for the exact universal lift claim and one-dimensional extremizers located work on the sharp radius, [regularity of minimizing sequences](https://arxiv.org/html/2003.10765v2), and [Logan's bandlimited problem](https://doi.org/10.1137/0514023), but no exact resolution in the inspected sources. No priority claim for this necessary inequality.
