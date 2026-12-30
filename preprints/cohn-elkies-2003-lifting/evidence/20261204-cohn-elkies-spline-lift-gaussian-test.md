# A contact obstruction to Gaussian corrections of the Cohn–Elkies spline

2026-12-04. Solo pen-and-paper test, neither a lift nor a disproof. [Exact source and 580-citation receipt](20261204-cohn-elkies-no-lift-citation.json). The earlier [spline construction](20261204-cohn-elkies-no-lift-counterexample.md) does supply an optimal radius-one eigenfunction \(g=\widehat h-h\); its claimed impossibility of lifting was [withdrawn after the Fourier-tail correction](20261204-cohn-elkies-lift-tail-correction.md). Here I test a possible lift, rather than reusing that invalid contradiction.

Let \(h=cT+K,\ c=1/6\), with \(T\) the tent and \(K=\tfrac32F_4-F_6\) from the original spline. Let \(Dp(x)=2p(x)-p(x-1)-p(x+1)\) and \(M(x)=4\sin^2(\pi x)\). The operators \(D,M\) commute and Fourier transformation interchanges them, so if \(p\) is an even self-Fourier function, then \(q=M Dp\) is self-Fourier. Accordingly \(f=h+q\) would preserve \(\widehat f-f=g\). Natural hand candidates are a positive scale-mixture of Fourier-symmetric Gaussian pairs, and a signed linear combination of the degree-zero and degree-four Gaussian eigenfunctions. The contact checks below exclude both.

## Two exact contact constraints

Write \(v=1/(96\pi^2)\). For any smooth correction of this form, the spline formulas at the ends of the interval \([1,2]\) give
\[
\lim_{x\downarrow1}\frac{K(x)}{M(x)}=2v,\qquad
\lim_{x\uparrow2}\frac{K(x)}{M(x)}=v .
\]
If a lift exists, \(f\le0\) for \(x\ge1\), so \(Dp(1)\le-2v\). Also \(\widehat f/M=\widehat h/M+Dp\) off the integers. At a nonzero integer the function \(\widehat h/M\) extends smoothly, with value and derivative given by \(c/(4\pi^2 x^2)\), since the \(S^2,S^3\) spline-transform terms after division vanish at least quadratically. Thus \(\widehat f\ge0\) implies \(Dp(1)\ge-4v\).

At 2, \(\widehat h/M\) has value \(v\) and derivative \(-v\). Also \(g/M\to0\) from the left there. On \(1<x<2\), a lift needs \(0\le\widehat f\le g\); hence the extension of \(\widehat f/M\) must vanish at 2. It stays nonnegative on both sides, so its derivative at 2 must vanish too. In summary the necessary constraints are
\[
-4v\le Dp(1)\le-2v,\qquad Dp(2)=-v,\qquad (Dp)'(2)=v . \tag{1}
\]
In particular the value at 2 cannot be matched merely to rough numerical precision.

## A whole class of positive Gaussian corrections fails

For \(a\ge1\), use the self-Fourier pair \(p_a(x)=e^{-\pi a x^2}+a^{-1/2}e^{-\pi x^2/a}\). I claim
\[
Dp_a(2)>\tfrac14Dp_a(1)\quad\text{for every }a\ge1.
\]
Indeed define \(F(u)=1/4-(3/2)u+(9/4)u^4-u^9\), \(x=e^{-\pi a},y=e^{-\pi/a}\). The left side minus the right is \(F(x)+a^{-1/2}F(y)\) by direct substitution. Put \(H=-F\). Since \(e^\pi>23\), \(F(x)>17/92\) for \(a\ge1\), and \(F(x)>523/2116\) for \(a\ge2\), by dropping the positive combination \((9/4)x^4-x^9\). The bound \(e^\pi>23\) follows, for example, from \(\pi>3.14,\ e^3>20,\ e^{0.14}>1.15\), the latter two by the positive exponential series.

- If \(1\le a\le2\), then \(y<1/4\), so \(a^{-1/2}H(y)\le1/8<17/92\). Here \(H(y)\le(3/2)y-1/4\).
- If \(2\le a\le3\), then \(y<9/25\), so \(a^{-1/2}H(y)\le29/(100\sqrt2)<523/2116\).
- If \(a\ge3\), use \(H(y)\le5/12\). For \(y\le4/5\), \(H(y)\le(3/2)y-1/4-(19/10)y^4\); its positive critical point is less than \(7/12\), giving a maximum less than \(13/32<5/12\). On \([4/5,1]\), \(H'=3/2-9y^3(1-y^5)\) changes sign only from negative to positive, since \(y^3(1-y^5)\) is unimodal and starts above \(1/6\). The endpoint values are less than \(5/12\). Now \((5/12)/\sqrt3<35/144<523/2116\).

This proves the strict inequality, also for every nonzero finite nonnegative linear combination of the \(p_a\). For such a combination (1) would imply \(Dp(2)>\tfrac14 Dp(1)\ge-v\), which is impossible. The zero combination fails (1) as well.

## The signed two-mode Gaussian trial also fails

Write \(G=e^{-\pi x^2}\), \(J=(x^4-\kappa x^2)G\) with \(\kappa=3/(2\pi)\). Fourier differentiation gives \(\widehat J=J\). The most basic signed trial is \(p=A G+B J\), with arbitrary real \(A,B\). Solving the two exact constraints at 2 leaves no freedom at 1.

For a hand enclosure put \(x=e^{-\pi}\), \(1/24<x<1/23\), and define
\[
a=-DG(2)/x,\quad b=-DJ(2)/x,\quad
c=(DG)'(2)/x,\quad d=(DJ)'(2)/x .
\]
The following loose decimal intervals have rational endpoints:

| quantity | lower | upper |
|---|---:|---:|
| \(a\) | .999 | 1.001 |
| \(b\) | .519 | .524 |
| \(c\) | 6.27 | 6.30 |
| \(d\) | .20 | .26 |
| \(DG(1)\) | -.917 | -.913 |
| \(DJ(1)/x\) | 1.042 | 1.047 |

For checking the table, \(a=1-2x^3+x^8,\ b=1-\kappa-2(16-4\kappa)x^3+(81-9\kappa)x^8,\ c=2\pi(1-4x^3+3x^8)\), while \(DG(1)=2x-1-x^4\) and \(DJ(1)/x=2(1-\kappa)-(16-4\kappa)x^3\). In \(d=-J'(1)/x+2J'(2)/x-J'(3)/x\), the first term is \(2\pi+2\kappa-7\in(.23,.25)\); \(J'(2)/x^4\in(-160,-140)\) and \(J'(3)/x^9\in(-1600,0)\) from differentiating the displayed \(J\) and using \(3.141<\pi<3.142,\ .477<\kappa<.478\). The bound \(e^\pi<24\) follows from \(e^3<20.1\) by the exponential series with a geometric bound on the remainder, and \(e^{.142}\le1/(1-.142)\).

Set \(U=Ax/v,\ W=Bx/v\). Equations (1) give \(aU+bW=1,\ cU+dW=1\), so \(U=(b-d)/(bc-ad), W=(c-a)/(bc-ad)\). The table gives positive denominators and \(0<U<.109,\ W>1.69\). Consequently
\[
\frac{Dp(1)}{v}=\frac{DG(1)}x U+\frac{DJ(1)}x W
>-.917\cdot24\cdot.109+1.042\cdot1.69>-1 .
\]
This contradicts the upper bound \(-2\) in (1). The argument tests an arbitrary signed pair of coefficients, not just a preferred scaling.

**Decision.** Neither positive Gaussian scale-mixtures nor the two-mode signed trial give a lift of the archived optimizer. This does not show there is no lift: other self-Fourier corrections need not factor through \(MD\), and more general signed inputs could also meet (1). The value-and-slope test at 2 is a reusable constraint distinct from the previously invalid estimate at infinity. The archived spline remains unscored.
