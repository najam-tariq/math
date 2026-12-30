# Cohn–Elkies 7.2: rapid decay obstructs the flat-zero witness

2026-12-04. Pen-and-paper exclusion, not a resolution of the conjecture. [Exact published statement and citation receipt](20261204-cohn-elkies-no-lift-citation.json), [earlier weighted lift test](20261204-cohn-elkies-lift-tail-correction.md). That lift test would disprove the universal lift clause if there were an admissible optimal \(g\) at radius one with all nonzero integer slopes zero. I tested the idea of producing such a \(g\) with higher-degree compact splines: if its Fourier tail is \(O(|x|^{-4})\) and it is smooth at the integer knots, the following general obstruction applies. This goes beyond excluding a particular choice of spline.

### Dilation and integer second derivatives

Let \(g\) be real, even, admissible, with \(\widehat g=-g,\ g(0)=0\), and \(g\ge0\) on \(|x|\ge1\). At lattice spacing one Poisson gives \(\sum_n g(n)=0\), so \(g(n)=0\) at every integer. Suppose \(g\) is \(C^2\) and \(g'(1)=0\). For \(1<a<2\) the shifted scale identity is
\[
\sum_{n\ge1}\left[g(an)+a^{-1} g(n/a)\right]=0.
\]
Every summand after the first is nonnegative. In particular \(g(a)+a^{-1}g(1/a)\le0\). Write \(a=1+\epsilon\). The first summand is \(g''(1)\epsilon^2+o(\epsilon^2)\), so \(g''(1)\le0\); the right-hand nonnegativity of \(g\) also gives \(g''(1)\ge0\). Thus this second derivative is zero. For each integer \(n\ge2\), \(g'(n)=0\) because \(n\) is a local minimum, and
\[
0\le g(an)\le -g(a)-a^{-1}g(1/a)=o(\epsilon^2)
\]
forces \(g''(n)=0\) as well. By evenness these conclusions hold at negative integers.

### Three periodizations

Assume additionally \(g(x)=O((1+|x|)^{-3-\delta})\) for some \(\delta>0\); in this case \(C^2\) already follows from the finite second moment of \(\widehat g=-g\) by inversion. The periodizations
\[
P_j(t)=\sum_{n\in\mathbb Z}(n+t)^j g(n+t),\qquad 0\le j\le2,
\]
converge absolutely and uniformly on one period. Their \(k\)-th Fourier coefficients are constant multiples (and possibly a reflection depending on the transform convention) of \(\widehat g^{(j)}(k)\). Under the flatness assumption proved above all nonconstant Fourier coefficients vanish. At \(t=0\) the values are zero since \(g(n)=0\) at all integers. Each \(P_j\) is therefore identically zero.

For \(0<t<1\) it follows that
\[
\sum_n n(n+1)g(n+t)=P_2(t)+(1-2t)P_1(t)+t(t-1)P_0(t)=0.
\]
The weights for \(n=0,-1\) vanish, and every other term has a positive weight and a nonnegative \(g\)-value. Hence \(g(x)=0\) for all \(|x|>1\). Its transform is entire since \(g\) is compactly supported, but equals \(-g\), so vanishes on an open interval and is identically zero. In particular a nonzero optimizer with this decay **must have \(g'(1)>0\)**. Rapidly decaying smooth constructions cannot pass the earlier flat-zero obstruction.

With \(C^4\) regularity but without the rapid-decay assumption there is a useful additional local comparison in the flat case. If \(g(1+t)=A t^3+B t^4+o(t^4)\), then \(g(1+\epsilon)+(1+\epsilon)^{-1}g((1+\epsilon)^{-1})=(4A+2B)\epsilon^4+o(\epsilon^4)\), so \(B\le-2A\). At integers \(n\ge2\) the second derivatives are zero by the dilation argument, the third derivatives vanish at the local minima, and the fourth derivatives are nonnegative there. Applying the same bound to each finite set of later dilation summands yields
\[
4A+2B+2\sum_{n\ge2} n^4 g^{(4)}(n)/24\le0 .
\]
This does not assume differentiability of an infinite lattice sum. In particular a positive pure cubic leading term with zero quartic correction cannot give the proposed flat optimizer.

### The previous unit-interval trial needs no third-order assumption

For the earlier finite-difference construction, let \(\psi\) be continuous and even, supported on \([-1,1]\), with \(\psi(0)=\psi(1)=0\), and write \(h=2\psi-\psi(\cdot-1)-\psi(\cdot+1)\). The sign tests from the [earlier note](20261204-cohn-elkies-lift-tail-correction.md) are \(\widehat\psi(t)\ge0\) for \(t\ge2\), and, with \(s=\sin^2(\pi\epsilon)\),
\[
\psi(\epsilon)+4s\widehat\psi(1+\epsilon)\ge0,\qquad
\psi(1-\epsilon)+4s\widehat\psi(2-\epsilon)\ge0\quad (0<\epsilon<1).
\]
Let \(P(\epsilon)=\psi(\epsilon)+\psi(1-\epsilon)\). Its Fourier coefficients are \(\widehat\psi(n)\), \(P(0)=0\), and the coefficients at \(|n|\ge2\) are nonnegative. Fejér means at zero and Fatou give \(\sum_{n\ge2}\widehat\psi(n)<\infty\); the weights \(1-|n|/N\) increase to one, and the finitely many possible negative contributions stay bounded. Thus its Fourier series is absolutely convergent. Sum the two sign inequalities, substitute the series for \(P(\epsilon)-P(0)\), and divide by \(4s\) to get
\[
\sum_{n\ge2}\widehat\psi(n)\frac{\sin^2(\pi n\epsilon)}{\sin^2(\pi\epsilon)}
\le\widehat\psi(1+\epsilon)-\widehat\psi(1)+\widehat\psi(2-\epsilon).
\]
Fatou gives \(\sum_{n\ge2}n^2\widehat\psi(n)\le\widehat\psi(2)\), forcing all these coefficients to vanish. Therefore \(P(\epsilon)=a(1-\cos(2\pi\epsilon))\), with \(\widehat\psi(1)=-a/2\). The summed sign inequality now gives \(\widehat\psi'(1)\ge\widehat\psi'(2)\), using the differentiability of the compactly supported function's Fourier transform. Also \(0-O(\epsilon^3)\le\psi(1-\epsilon)\le O(\epsilon^2)\) in the sense of two-sided bounds, by the second sign inequality and the first subtracted from \(P\).

Now \(R(\epsilon)=\epsilon\psi(\epsilon)-(1-\epsilon)\psi(1-\epsilon)\), the odd linear-weight periodization, has \(R'(0)=0\). For \(n\ge3\) the zero of \(\widehat\psi(n)\) is a minimum, so its derivative vanishes. Thus \(R\) only has modes 1 and 2, with sine coefficients \(-\widehat\psi'(n)/\pi\). Its zero derivative at 0 gives \(\widehat\psi'(1)+2\widehat\psi'(2)=0\), and \(\widehat\psi'(2)\ge0\) by the outside sign. Both derivatives vanish. Solving \(P,R\) gives \(\psi=(1-x)a(1-\cos2\pi x)\) on \([0,1]\). Its cubic terms at the two ends have opposite signs, while both must be nonnegative by the two sign inequalities (their respective quadratic terms cancel and the Fourier derivatives vanish). Thus \(a=0\). This closes the entire continuous unit-interval ansatz, not just the earlier smooth case, so a lower-regularity cusp within that ansatz does not reopen it.

**Decision.** A flat-zero counterexample through the weighted lift test would need a materially different, slowly decaying optimizer. Do not continue by raising the degree of rapidly decaying smooth splines. A nonflat optimizer would need a different obstruction to lifting. The literature checks against [the published conjecture](https://annals.math.princeton.edu/wp-content/uploads/annals-v157-n2-p09.pdf#page=18) and [work on Schwartz approximating sequences for the sign problem](https://arxiv.org/html/2003.10765v2) did not supply an optimizer meeting these conditions. No exact disproof follows here.
