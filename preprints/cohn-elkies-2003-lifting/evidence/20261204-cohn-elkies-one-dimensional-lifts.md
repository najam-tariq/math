# Cohn–Elkies 7.2: exact lifts for generators supported on the unit interval

2026-12-04. Solo pen-and-paper candidate test; no disproof. Henry Cohn and Noam Elkies, [*New upper bounds on sphere packings I*](https://doi.org/10.4007/annals.2003.157.689), *Annals of Mathematics* 157(2), 689–714 (2003), is an [original research article in the peer-reviewed Annals](https://annals.math.princeton.edu/). The [exact journal row on Cohn's Google Scholar profile](https://scholar.google.com/citations?view_op=view_citation&hl=en&user=8O8MQEUAAAAJ&citation_for_view=8O8MQEUAAAAJ:9yKSN-GCB0IC), article ID 8O8MQEUAAAAJ:9yKSN-GCB0IC, displayed **580** citations on 2026-12-04. Verified on the [profile row](https://scholar.google.com/citations?user=8O8MQEUAAAAJ&hl=en&pagesize=100) against the two authors, Annals volume, year and pages. The older [exact OpenAlex record W3104302389](https://openalex.org/W3104302389) has 428; these counts have not been added.

### Exact statement and scope

In [published Conjecture 7.2, printed p. 706](https://annals.math.princeton.edu/wp-content/uploads/annals-v157-n2-p09.pdf#page=18), they propose that the two optimal radii in Proposition 7.1 and Theorem 3.2 coincide, and that “for each optimal \(g\) from Proposition 7.1, there exists an optimal \(f\) from Theorem 3.2 such that \(g=\widehat f-f\).” The second clause is the target here. An eligible \(g\) is nonzero, radial, admissible, satisfies \(g(0)=0,\ \widehat g=-g\), and is nonnegative outside the optimal radius. A lift must be admissible with \(f(0)=\widehat f(0)>0,\ \widehat f\ge0\) everywhere, and \(f\le0\) outside that same radius. Admissibility is the original simultaneous \(O((1+|x|)^{-n-\delta})\) decay for \(f\) and \(\widehat f\), with their continuous representatives.

The [Cohn–Gonçalves paper, Problem 1.3](https://doi.org/10.1007/s00222-019-00875-4) discusses these clauses separately and records the one-dimensional optimal radius \(1\). Searches for Conjecture 7.2, reconstruction of \(f\) from an optimal \(-1\) eigenfunction, and one-dimensional lift/non-lift examples did not locate an exact disproof. Sharp sphere-packing certificates in dimensions eight and 24 and recent high-dimensional asymptotics address different statements. The standard tent function and the radius in dimension one are prior art; the family calculation below is the current test.

### The hand construction and its full lifting test

In dimension one take any continuous, even real function \(h\) supported on \([-1,1]\), and suppose \(g=\widehat h-h\) is admissible, nonzero, has \(g(0)=0\), and is nonnegative for \(|x|\ge1\). It is automatically an optimal Proposition 7.1 candidate. Indeed, no admissible nonzero even \(-1\) eigenfunction with zero at zero can turn nonnegative before radius \(1\): Poisson summation on \(a\mathbb Z\), or Proposition 7.1 applied to the self-dual lattice \(\mathbb Z\), gives the lower bound \(1\). The original Theorem 3.2 is sharp at \(1\), as certified by the tent example in §3.

Let \(T(x)=(1-|x|)_+\), \(S(\xi)=\widehat T(\xi)=(\sin\pi\xi/(\pi\xi))^2\) with its continuous value at zero. We show that every \(h\) in this test must have the form
\[
h(x)=cT(x)-k\sin(2\pi|x|)\,\mathbf1_{[-1,1]}(x),\qquad
k\ge0,\quad c+2\pi k\ge0,
\]
and that its \(g\) always lifts, even when the initial \(h\) does not.

First, Poisson on \(\mathbb Z\) and \(\widehat g=-g\) give \(\sum_{n\in\mathbb Z}g(n)=0\). Every summand is nonnegative, so they all vanish. Since \(h(n)=0\) for every nonzero integer (also at the endpoints by continuity), this gives \(\widehat h(n)=0\) at every nonzero integer. At \(|n|\ge2\), \(\widehat h\) agrees near \(n\) with nonnegative \(g\) and is differentiable, so also \(\widehat h'(n)=0\). Let \(c=h(0)=\widehat h(0)\).

For \(0<x<1\) the periodization of \(h\) is \(h(x)+h(1-x)=c\), by its Fourier coefficients just calculated. The periodization of \(xh(x)\) is odd, and its Fourier coefficients vanish at all integers \(|n|\ge2\) by the derivative calculation. Hence it is a multiple of \(\sin(2\pi x)\). On the same interval it equals
\[
x h(x)-(1-x)h(1-x)=h(x)-(1-x)c .
\]
Consequently \(h=cT-k\sin(2\pi|x|)\mathbf1_{[-1,1]}(x)\) for some initially unrestricted \(k\).

Write \(B=2\pi k\) and \(H(x)=-k\sin(2\pi|x|)\mathbf1_{[-1,1]}(x)\). Direct integration of \(2\sin(2\pi x)\cos(2\pi \xi x)\) on \(0\le x\le1\) gives
\[
\widehat H(\xi)= B\,S(\xi)\frac{\xi^2}{\xi^2-1},
\]
with continuous limits at \(\xi=\pm1\). On \(|\xi|>1\) the sign of \(\widehat h\) away from its integer zeros is that of \(c+B\xi^2/(\xi^2-1)\). Nonnegativity near \(1\) forces \(B\ge0\) and nonnegativity arbitrarily far out forces \(c+B\ge0\). These two conditions also suffice. For example, \(k>0,c=0\) makes \(\widehat h<0\) inside the unit interval, so the direct \(h\) is not a possible lift.

Nevertheless the explicit corrected lift is
\[
f = cT+B(T+S)-\widehat H .
\]
Indeed
\[
\widehat f = (c+B)S+B T-H,\qquad \widehat f-f=g .
\]
The term \(BT-H\) is nonnegative everywhere: for \(0\le x\le1/2\), \(H(x)\le0\); for \(1/2\le x\le1\), \(H(x)=k\sin(2\pi(1-x))\le B(1-x)\); extend by evenness and zero support. Hence \(\widehat f\ge0\). Outside the unit interval,
\[
f(x)=-B\,\frac{S(x)}{x^2-1}\le0
\]
with the continuous limit at the endpoints. Finally \(f(0)=\widehat f(0)=c+2B>0\), since \(c+B\ge0,\ B\ge0\) and nonzero \(g\) excludes \(c=B=0\). Both functions are admissible by their \(O(|x|^{-2})\) decay or compact support. The lift is therefore optimal at radius one.

**Decision.** The sine correction to the tent is not a counterexample; all optimal sign-uncertainty functions arising from even continuous generators supported on \([-1,1]\) pass the lift clause, including \(c=0<k\), where the direct generator fails both the normalization and the Fourier sign, and \(c=-2\pi k\), the boundary of tail positivity. A genuine one-dimensional counterexample would have to use a different class of generators. No assertion is made about the lift clause for general \(g\), higher dimensions, or Conjecture 7.4.
