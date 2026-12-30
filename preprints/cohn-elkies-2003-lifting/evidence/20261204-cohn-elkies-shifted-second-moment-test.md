# Cohn–Elkies 7.2: a shifted second moment test and its local obstruction

2026-12-04. Solo pen-and-paper result, **unscored**. [Original lifting assertion and 580-citation receipt](20261204-cohn-elkies-no-lift-citation.json), [verified tail correction and first moment identity](20261204-cohn-elkies-lift-tail-correction.md). The new inequality applies to every one-dimensional lift. An explicit family with support-two generators was investigated as a possible violation; its near-boundary route is ruled out below.

## Necessary for every optimal lift

Take an admissible even lift \(g=\widehat f-f\) at radius one and set \(b=f(0)=\widehat f(0)>0\). The first-moment proof in the linked correction gives \(\sum_n f(n+t)=b\) and \(\sum_n(n+t)f(n+t)=0\), the second initially almost everywhere. For \(0<t<1\), modulated Poisson gives
\[
\left|\sum_{n\in\mathbb Z} f(n+t)e^{i(n+t)\theta}\right|\le b,
\]
because \(\widehat f\ge0\) and its shifted periodization is identically \(b\). Take the real part, subtract from the unmodulated sum, and divide by \(\theta^2/2\). For \(n\ne-1,0\), the entries \(f(n+t)\) are nonpositive. Move these terms to the other side and apply Fatou as \(\theta\to0\): the tail second moment is finite and
\[
\sum_n(n+t)^2f(n+t)\ge0.
\]
The same estimate bounds the absolute tail second moment locally uniformly in \(t\), since the two remaining values of \(f\) are continuous. The weighted first moment consequently has locally uniform tails and its identity extends to every \(0<t<1\).

Let \(u_n=-f(n+t)\ge0\) for \(n\ne-1,0\). The first two linear identities give \(f(t)=(1-t)b+\sum_{n\ne-1,0}(n+1)u_n\). Substituting both identities into the second moment gives
\[
\sum_{n\ne-1,0}n(n+1)u_n\le t(1-t)b.
\]
The terms \(n\le-2\) can only decrease the sum defining \(f(t)\); the remaining terms satisfy \(n+1\le n(n+1)\). Thus every lift obeys
\[
-g(t)\le f(t)\le (1-t^2)b,\qquad 0<t<1.
\]
This complements, rather than replaces, the [stronger bounds at selected rational samples](20261204-cohn-elkies-rational-fiber-lift-test.md). Its advantage is near the sign radius: both its slope and its quadratic term are fixed.

## Why a saturated-slope spline cannot violate it to second order near one

Consider a real \(C^4\) function \(q\) on \([0,1]\), with \(q(0)=q(1)=q'(0)=0\) and \(q'(1)=-b/2\), where \(b>0\). Extend it by reflection and zero outside \([-1,1]\) to \(q_e\). Let \(Dq_e(t)=2q_e(t)-q_e(t+1)-q_e(t-1)\), \(T(t)=(1-|t|)_+\), and \(h=bT+Dq_e\). For \(0<t<1\),
\[
h(t)=(1-t)b+2q(t)-q(1-t),\qquad h(1+t)=-q(t).
\]
Write \(a=2\pi\), \(Q(x)=\widehat q_e(x)\), and \(W(x)=b/(a^2x^2)+Q(x)\) for \(x>0\), so that \(\widehat h(x)=4\sin^2(\pi x)W(x)\). This makes the nonzero integer Fourier samples double zeros. The spatial integer samples of \(h\) vanish too. If \(g=\widehat h-h\) satisfies the required sign outside radius one and has a lift, the first-moment identity fixes the lift normalization to this same \(b\): the only nonzero slopes contributing are \(g'_+(-1)=-2b\) and \(g'_+(-2)=b/2\).

Put \(A=q''(1)/2\), \(B=q''(0)/2\), and \(R_n=a^2 W(n)\). The sign of \(g\) on \(x\ge2\) gives \(W(x)\ge0\) there by continuity, hence \(R_n\ge0\) for \(n\ge2\). Its right-hand sign at \(x=1\), where \(g(1+t)=(B+R_1)t^2+o(t^2)\), gives \(B+R_1\ge0\). The period-one function
\[
P(t)=q(t)+q(1-t)-\tfrac b2t(1-t),\quad 0\le t\le1,
\]
is \(C^2\) periodically; its nonzero Fourier coefficients are \(W(n)\). Integrating by parts four times at the nonzero integer frequencies gives \(W(n)=O(n^{-4})\), since the order-two endpoint term in \(Q(n)\) is \(-b/(a^2n^2)\) and the sine endpoint terms vanish. Differentiate twice at zero to get
\[
A+B+b/2=-\sum_{n\ge1}n^2 R_n .
\]
At \(t=1-\epsilon\), \(-g(t)=2b\epsilon+(2A-B-R_1)\epsilon^2+o(\epsilon^2)\). The gap in the quadratic coefficient relative to the proposed violating value \(-b\) is
\[
2A-B-R_1+b=-3(B+R_1)-2\sum_{n\ge2}n^2R_n\le0 .
\]

In fact the gap is strict in this family. If all \(R_n\) with \(n\ge2\) were zero, then \(W'(n)=0\) for \(n\ge3\), since those zeros are interior minima in the tail. Define \(U(t)=tq(t)-(1-t)q(1-t)\); by reflection,
\[
Q'(n)=-a\int_0^1 U(t)\sin(a n t)\,dt .
\]
The cubic \(U_0(t)=(b/6)t(1-t)(2t-1)\) has exactly the sine coefficients giving \(Q'(n)=2b/(a^2n^3)\), as follows by integration by parts. Hence \(U-U_0\), a continuous odd periodic function, has only the first two sine modes. Its one-sided second derivative at zero is zero. But \(U''(0+)=b-2A\) and \(U_0''(0)=b\), forcing \(A=0\); the displayed Fourier identity would then give \(B+R_1=-b/2\), contrary to the right-hand sign. At least one \(R_n\) with \(n\ge2\) is therefore strictly positive.

**Decision.** The concrete spline attempt used \(q'(1)=-b/2\) to make the left slope equal to the upper bound \(2b\), then varied endpoint curvatures to seek a second-order contradiction. The shifted condition is sound but the same exterior sign checks preclude that contradiction across the entire family. This does not rule out a violation at an interior sample or an obstruction using a different generator; reopen only on such a concrete mechanism. The archived no-lift draft remains excluded.
