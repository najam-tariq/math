# An optimal sign eigenfunction with no Cohn–Elkies lift

**Historical draft — not a disproof.** The original text below is preserved; its last upper bound uses incorrect Fourier decay, and the omitted term exactly cancels the apparent linear gap. See the [correction and valid necessary condition](20261204-cohn-elkies-lift-tail-correction.md). The candidate is excluded from the verified tally.

2026-12-04. Pen-and-paper disproof of the universal lifting clause of Cohn–Elkies Conjecture 7.2, [Annals of Mathematics 157 (2003), printed p. 706](https://annals.math.princeton.edu/wp-content/uploads/annals-v157-n2-p09.pdf#page=18). See the [source and citation receipt](20261204-cohn-elkies-no-lift-citation.json) and [separate prior-art screen](20261204-cohn-elkies-no-lift-prior-art.md).

Use \(\widehat v(t)=\int_{\mathbb R}v(x)e^{2\pi ixt}\,dx\). In dimension one Proposition 7.1 requires a nonzero, real, even, admissible \(g\) with \(\widehat g=-g\), \(g(0)=0\), and \(g(x)\ge0\) for \(|x|\ge r\). An admissible \(f\) in Theorem 3.2 has \(f(0)=\widehat f(0)>0\), \(f(x)\le0\) for \(|x|\ge r\), and \(\widehat f\ge0\) everywhere. Admissibility uses continuity and decay of both functions as \(O((1+|x|)^{-1-\delta})\) for some \(\delta>0\). Both optimal radii are one. For Proposition 7.1 this follows from the shortest vector of the isodual lattice \(\mathbb Z\) and the tent example below. For Theorem 3.2 the tent attains one, and if \(r<\alpha<1\), Poisson summation on \(\alpha\mathbb Z\) would give \(f(0)\ge\widehat f(0)/\alpha>f(0)\). We refute the claim that every optimal \(g\) is \(\widehat f-f\) for an optimal \(f\). The one-dimensional equality of radii still holds.

## The witness

Let \(I=\mathbf 1_{[-1/2,1/2]}\), \(B_m=I^{*m}\), and \(T=B_2=(1-|x|)_+\). Write \(S=\widehat T=(\sin(\pi x)/(\pi x))^2\), taking the continuous value at zero. Define

\[
F_4=B_4-\tfrac16B_4'',\qquad
F_6=B_6-\tfrac14B_6''+\tfrac1{30}B_6^{(4)},\qquad
K=\tfrac32F_4-F_6,\qquad
h=cT+K,\quad c=\tfrac16,\qquad
g=\widehat h-h.
\]

These spline derivatives are ordinary continuous functions. For checking the support and the signs, set \(Q_4(y)=y(y^2-1)/6\), \(Q_6(y)=y(y^2-1)(y^2-4)/120\) for \(y\ge0\), and set them to zero for \(y<0\). For \(x\ge0\),

\[
F_m(x)=\sum_{j=0}^{m}(-1)^j{m\choose j}Q_m(m/2-x-j)\qquad(m=4,6).
\]

Indeed, inclusion–exclusion on the upper bounds of the coordinates in \([0,1]^m\) gives the volume of the portion with coordinate sum at most \(s\) as \(\sum_j(-1)^j{m\choose j}(s-j)_+^m/m!\). Differentiate to obtain the convolution density, use \(s=m/2-x\) by symmetry, then apply the displayed differential operators. These formulas show that \(F_4,F_6\) equal one at zero and vanish at every other integer. With \(z=\pi^2x^2\), convolution and differentiation give

\[
\widehat F_4=(1+\tfrac23z)S^2,\qquad
\widehat F_6=(1+z+\tfrac8{15}z^2)S^3.
\]

In particular, they have the same integer values as \(F_4,F_6\). Thus \(g(0)=0\), and \(g\) also vanishes at all nonzero integers. All terms are continuous and even, \(h\) has support in \([-3,3]\), and \(\widehat K=O((1+|x|)^{-4})\). Fourier inversion for \(h\) gives \(\widehat g=h-\widehat h=-g\). Both \(g,\widehat g\) have the required decay, at least \(O((1+|x|)^{-2})\).

## Tail sign and optimality

For \(x\ge1\) with \(S(x)>0\), \(S(x)\le1/z\) and \(z^2\ge15/2\) give

\[
\frac{\widehat F_6(x)}{\widehat F_4(x)}
\le\frac{z^{-1}+1+(8/15)z}{1+(2/3)z}\le1.
\]

Hence \(\widehat K(x)\ge0\) on \(x\ge1\), including the zeros of \(S\). On \(1\le x\le2\), put \(u=2-x\). The spline formulas give \(F_4=Q_4(u)\) and \(F_6=Q_6(u+1)-6Q_6(u)=u(u^2-1)(u+2)(3-u)/24\), so

\[
K(x)=u^2(1-u)^2(1+u)/24\le S(x)/6.
\]

For the inequality, use \(\sin(\pi u)\ge\pi u(1-u)\) on \([0,1]\): on \([0,1/2]\) this follows from \(\sin y\ge y-y^3/6\) and \(\pi^2<12\), and the other half follows by reflection. The remaining factor satisfies \((1+u)(2-u)^2=4-3u^2+u^3\le4\). On \(2\le x\le3\), \(K=-Q_6(3-x)\le0\); past three it vanishes. Thus \(g=cS+\widehat K-K\ge0\) for \(x\ge1\), and evenness gives the other tail.

For the lift test we need the first order behavior at the integers. For \(0<\epsilon\to0\), the transform terms are \(O(\epsilon^2)\) at each fixed nonzero integer displaced by \(\pm\epsilon\). The inside limit at \(1\) uses the same polynomial as on \([1,2]\), extended to \(u=1+\epsilon\), with the correction

\[
-6Q_4(\epsilon)-15Q_6(\epsilon)=\tfrac12\epsilon+O(\epsilon^3).
\]

Thus \(h(1-\epsilon)=(c+\tfrac12)\epsilon+O(\epsilon^2)\), and \(g(1-\epsilon)=-(c+\tfrac12)\epsilon+O(\epsilon^2)\). This shows \(g\) is nonzero, with last sign radius exactly one. The double zeros of \(K\) from the \([1,2]\) side give \(g(1+\epsilon),g(2-\epsilon)=O(\epsilon^2)\). On the next interval \(K=-Q_6(3-x)\), with \(Q_6'(1)=-1/20\) and \(Q_6'(0+)=1/30\), so

\[
g(2+\epsilon)=\tfrac1{20}\epsilon+O(\epsilon^2),\qquad
g(3-\epsilon)=\tfrac1{30}\epsilon+O(\epsilon^2),\qquad
g(3+\epsilon)=O(\epsilon^2).
\]

For \(n\ge4\), \(g(n\pm\epsilon)=O(\epsilon^2/n^2)\) uniformly for \(0<\epsilon<1/2\). Indeed \(h\) vanishes there, and the formulas for \(S,\widehat F_4,\widehat F_6\) give the bound using \(|\sin(\pi(n\pm\epsilon))|\le\pi\epsilon\).

## No admissible optimal lift

Suppose an admissible optimal \(f\) satisfied \(g=\widehat f-f\). We may take \(f\) even by averaging with its reflection. Poisson summation at \(\mathbb Z\), the equality at zero, and the signs in Theorem 3.2 force \(f(n)=\widehat f(n)=0\) for every nonzero integer. Poisson summation for the translate by \(\epsilon\) now gives

\[
f(0)-f(\epsilon)=\sum_{n\ne0} f(n+\epsilon).
\]

Since \(f\ge-g\) everywhere, the expansions just proved give

\[
f(0)-f(\epsilon)\ \ge\
\big(c+\tfrac12-\tfrac1{20}-\tfrac1{30}\big)\epsilon-O(\epsilon^2)
=\big(c+\tfrac5{12}\big)\epsilon-O(\epsilon^2).
\]

Here \(n=-1\) supplies the positive linear contribution, \(n=2,-3\) are the only linear deductions, and the uniform \(O(\epsilon^2/n^2)\) estimate allows the remaining tail to be summed.

On the other hand, Fourier inversion and evenness give

\[
f(0)-f(\epsilon)=
\int_{\mathbb R}\widehat f(t)\bigl(1-\cos(2\pi\epsilon t)\bigr)\,dt.
\]

For \(|t|\ge1\), \(0\le\widehat f(t)\le g(t)\). Outside \([-3,3]\) we have \(g=cS+\widehat K\), where \(\int t^2|\widehat K(t)|\,dt<\infty\). The bounded interval contributes only \(O(\epsilon^2)\), since \(\widehat f\) is bounded there, and the \(\widehat K\) term is \(O(\epsilon^2)\) by the same bound \(1-\cos u\le u^2/2\). Extending the nonnegative \(cS\) contribution over the whole line gives the upper bound

\[
f(0)-f(\epsilon)\ \le\ c\int_{\mathbb R} S(t)\bigl(1-\cos(2\pi\epsilon t)\bigr)\,dt+O(\epsilon^2)
=c\bigl(T(0)-T(\epsilon)\bigr)+O(\epsilon^2)
=c\epsilon+O(\epsilon^2).
\]

Divide the two bounds by \(\epsilon\) and let \(\epsilon\) tend to zero. They would force \(c+5/12\le c\). The contradiction applies to every admissible lift, with no support, smoothness, or spline restriction on \(f\).

**Provenance.** This is a solo hand construction originating in this chat. The preceding [unit-interval generator test](20261204-cohn-elkies-one-dimensional-lifts.md) proved that a shorter-generator family always lifts. Here two higher convolution powers produce one-sided linear terms beyond that family; the shifted lattice sum and Fourier integral bound the same difference \(f(0)-f(\epsilon)\) in opposite ways. No numerical search, code-based discovery, distinct reviewer, or kernel verification.
