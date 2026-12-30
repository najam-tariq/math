# Cohn–Elkies 7.2: Fourier-tail correction and a different necessary condition

2026-12-04. [Exact published source and 580-citation record](20261204-cohn-elkies-no-lift-citation.json). **No disproof established.** The monitor found a real error in the Fourier-integral upper estimate in the [archived spline draft](20261204-cohn-elkies-no-lift-counterexample.md). This note checks the exact missing first-order term and records a separate necessary condition for a lift. Nothing here restores the draft to the count.

### The two leading coefficients agree

Set \(s(t)=\sin^2(\pi t)\) and \(z=\pi^2t^2\). In the draft's notation \(S=s/z\), so
\[
\widehat K(t)=\frac{s(t)^2-(8/15)s(t)^3}{\pi^2t^2}
       +O((1+|t|)^{-4})\qquad (|t|\ge1).
\]
It has order \(t^{-2}\) along the half-integers. The means of \(s,s^2,s^3\) are \(1/2,3/8,5/16\), respectively, so the periodic numerator has mean \(5/24\). Its insertion in the inversion inequality contributes \(5\epsilon/12+O(\epsilon^2)\), not \(O(\epsilon^2)\). To verify the coefficient, a constant numerator \(a\) gives \(2a\epsilon\) by \(\int_{\mathbb R}(1-\cos(2\pi\epsilon t))/(\pi^2 t^2)\,dt=2|\epsilon|\). A nonconstant cosine at integer frequency \(n\) integrates to zero for \(0<\epsilon<1\): the integral is the centered second difference of \(|n|\) with step \(\epsilon\). Changing the integrand over a bounded interval or adding the stated decay remainder incurs \(O(\epsilon^2)\). Thus the upper slope is \(c+5/12\), precisely the slope of the shifted-Poisson lower bound. The old contradiction is gone, even after exact repair of the estimate. The sign, decay, and optimality checks for \(g\) itself did not use that false upper estimate.

### A weighted, rather than unweighted, shifted-sum test

Here is a necessary condition valid for any admissible even lift \(f\), not just splines. Write \(b=f(0)=\widehat f(0)>0\). At radius one, Poisson and the signs give \(f(n)=\widehat f(n)=0\) for each nonzero integer. The periodization \(\sum_m\widehat f(m+r)=b\) and nonnegativity imply \(\widehat f(r)\le b\). Fourier inversion of the reflected transform, together with \(f(t)\le0\) off \([-1,1]\), gives
\[
0\le b-\widehat f(r)=\int_{\mathbb R} f(t)(1-\cos(2\pi rt))\,dt .
\]
Move the nonpositive tail to the other side, divide by \(r^2\), and use Fatou: the integral of \(t^2|f(t)|\) on the tail is bounded by the finite second moment of \(|f|\) on \([-1,1]\). Thus \(\widehat f\) is \(C^2\). Its derivative vanishes at all integer minima and at the origin by evenness. Consequently the periodic integrable function \(P(\epsilon)=\sum_n(n+\epsilon)f(n+\epsilon)\) vanishes almost everywhere: its Fourier coefficients are scalar multiples of \(\widehat f'(n)=0\). Unweighted shifted Poisson gives \(\sum_n f(n+\epsilon)=b\), so
\[
\sum_n n f(n+\epsilon)=-b\epsilon\qquad\text{for almost every }\epsilon.
\]
To control the first-order limit in this formula, fix \(0<\epsilon<1\). Poisson with modulation and \(\widehat f\ge0\) give
\[
\left|\sum_n f(n+\epsilon)e^{in\theta}\right|
\le \sum_m\widehat f\bigl(m+\theta/(2\pi)\bigr)=b .
\]
The omitted overall phase has modulus one; the sign of the frequency shift is immaterial. Taking real parts and using the sole potentially positive nonzero-index summand \(n=-1\), then letting \(\theta\) tend to zero and using Fatou, gives
\[
\sum_{n\ne -1,0} n^2[-f(n+\epsilon)]\le f(\epsilon-1).
\]
If \(g\) has finite one-sided derivatives at the integers, a lift satisfies \(f(n+\epsilon)/\epsilon\to-g'_+(n)\) for each \(n\ne0\), since \(\widehat f\) and its derivative vanish there. In particular \(f(\epsilon-1)=O(\epsilon)\). The preceding inequality bounds the contribution from \(|n|\ge N\) in the first-moment sum divided by \(\epsilon\) by \(O(1/N)\). Passing to the limit along the full-measure set therefore forces
\[
b=\sum_{n\ne0} n\,g'_+(n).
\]
The series is absolutely convergent if the lift exists, by the same nonnegative tail estimate and Fatou. For the archived spline, only \(n=-1,2,-3\) contribute; the last two weighted contributions cancel, so the condition gives \(b=c+1/2\), which is positive and supplies no contradiction. However, **an admissible optimal \(g\) with zero right derivative at every nonzero integer would fail to lift**. That is a conditional construction target; the existence of such an optimizer has not been shown here.

There is a concrete design test: for even \(\psi\) supported on \([-1,1]\), set \(h(x)=2\psi(x)-\psi(x+1)-\psi(x-1)\). Then \(\widehat h=4\sin^2(\pi t)\widehat\psi(t)\), and both the unweighted and linear-weight periodizations of \(h\) vanish by finite differences. If \(\psi\) vanishes at \(0,1\), \(h\) vanishes at all integers too. If \(\psi\) is differentiable with zero first derivatives there and \(\widehat h\) is admissible, the proposed \(g=\widehat h-h\) meets the zero-slope condition. The actual gate is \(\widehat\psi(t)\ge0\) for \(|t|\ge2\), and \(\psi(x-1)+4\sin^2(\pi x)\widehat\psi(x)\ge0\) throughout \(1\le x\le2\). Two hand trials fail in opposite ways: \(T(1-\cos 2\pi x)^2\) has a nonnegative transform past 2 (a fourth difference of \(1/t^2\)) but fails just to the right of 1; \((T+\sin(2\pi|x|)\mathbf 1_{[-1,1]}/(2\pi))(1-\cos 2\pi x)\) has nonnegative transform past 2 (a convex second difference of \(1/(t^2(t^2-1))\)) but fails just to the left of 2. Do not rescore the original spline or assume the conditional construction works.

### Why the regular unit-support finite-difference trial cannot work

In fact the entire trial above fails when \(\psi\) has one-sided third-order Taylor expansions at 0 and 1 and \(\sum_n n^2|\widehat\psi(n)|<\infty\). Keep the assumptions \(\psi(0)=\psi(1)=\psi'(0+)=\psi'(1-)=0\). Let \(P(x)=\psi(x)+\psi(1-x)\) on \([0,1]\), the unweighted periodization. Its Fourier coefficients are \(\widehat\psi(n)\). The required signs just to the right of 1 and just to the left of 2 give
\[
\psi''(0+)+8\pi^2\widehat\psi(1)\ge0,\qquad
\psi''(1-)+8\pi^2\widehat\psi(2)\ge0.
\]
Their sum, by termwise differentiation of \(P\) at zero, is
\[
-8\pi^2\left(3\widehat\psi(2)+\sum_{n\ge3}n^2\widehat\psi(n)\right).
\]
All the terms in parentheses are nonnegative by the required sign past 2. Both inequalities must therefore be equalities, and \(\widehat\psi(n)=0\) for every \(n\ge2\). The periodization \(P\) is an even trigonometric polynomial with modes only 0 and 1.

The cubic terms at the same endpoints now give \(\psi'''(0+)/6+4\pi^2\widehat\psi'(1)\ge0\) and \(-\psi'''(1-)/6-4\pi^2\widehat\psi'(2)\ge0\). Since \(P'''(0)=0\), their sum implies \(\widehat\psi'(1)\ge\widehat\psi'(2)\). For every \(n\ge3\), \(\widehat\psi'(n)=0\) by the nonnegative sign and the integer zero. Thus the odd linear-weight periodization
\[
R(x)=x\psi(x)-(1-x)\psi(1-x)\qquad(0\le x\le1)
\]
has only modes 1 and 2. Its sine coefficients are \(-\widehat\psi'(n)/\pi\), so \(R'(0)=0\) implies \(\widehat\psi'(1)+2\widehat\psi'(2)=0\). The required sign for \(t\ge2\) with \(\widehat\psi(2)=0\) implies \(\widehat\psi'(2)\ge0\). The two derivative relations force both derivatives to be zero, hence \(R=0\). Solving the two periodization identities gives \(\psi(x)=(1-x)P(x)=a(1-x)(1-\cos2\pi x)\) for \(0\le x\le1\), where \(P(0)=0\) fixed the constant term. Its cubic coefficients in \(\psi(\epsilon)\) and \(\psi(1-\epsilon)\) are opposite, nonzero when \(a\ne0\). The nonnegative cubic inequalities with both Fourier derivatives zero force \(a=0\).

**Decision:** Do not tune this regular unit-support finite-difference family further. A flat-at-the-integers optimizer would need a different support or a mechanism that does not use this generator, or a concrete nonregular construction that escapes the endpoint proof. The weighted implication about lifts is still valid.

### Distinct failure: forcing double zeros by a commuting operator

Let \(Dp(t)=2p(t)-p(t-1)-p(t+1)\), and let \(M\) multiply by \(4\sin^2(\pi t)\). These commute because the multiplier is periodic; Fourier transformation interchanges them. Thus for an even admissible Fourier \(-1\) eigenfunction \(p\), the proposed \(g=M^kD^kp\) is again a \(-1\) eigenfunction and is flat at each integer if \(p\) is continuous. This initially looked like a way to enforce the zero-slope obstruction without compactly supported generators. It cannot give a nonzero admissible optimum for any integer \(k\ge1\). Indeed \(g\ge0\) for \(t\ge1\) would imply \(D^kp\ge0\) there by division away from the integers and continuity. With the forward difference \(\Delta\), \(D^kp(x+k)=(-1)^k\Delta^{2k}p(x)\), so \(\Delta^{2k}((-1)^kp)(x)\ge0\) for every \(x\ge0\). Successive differences tend to zero at \(+\infty\); summing back along each integer progression shows that the preceding differences have alternating signs, and in particular \((-1)^kp(x)\ge0\) for every \(x\ge0\). Evenness makes \(p\) one-signed on the line. Since \(\int p=\widehat p(0)=-p(0)\), this forces \(p=0\). This rules out changing the power or choosing another decaying Hermite input for this operator. It makes no assertion about a distributional input or a construction outside this family.
