# An irreducible kernel whose giant-component fraction is not analytic above threshold

2026-12-04. Hand proof of the negation of [Bollobás–Janson–Riordan Conjecture 15.6](20261204-bjr-analyticity-source.md). We give a single explicit symmetric kernel with \(0<c_0\le1/8\). At \(c=1\), the centered second difference quotient of its integrated survival probability tends to \(+\infty\). Nothing here relies on numerical experiments.

## Kernel and branching equations

On the countable discrete type space \(\mathcal S=\{0,1,2,\ldots\}\), put \(w_i=2^{-i-1}\) for \(i\ge0\), and set \(b_i=2^{-4i-8}\) for \(i\ge1\). The kernel is
\[
\kappa(0,0)=8/w_0,\qquad
\kappa(i,i)=1/w_i\;(i\ge1),\qquad
\kappa(i,0)=\kappa(0,i)=b_i/w_0\;(i\ge1),
\]
and zero otherwise. It is finite everywhere, nonnegative, symmetric, continuous on the discrete space, and irreducible: every positive-mass type outside 0 is joined to 0 by a positive entry. Its row sums against \(\mu(\{i\})=w_i\) are uniformly bounded by 9, hence it is integrable. It is graphical for iid sampled types: \(\mathbb E[e(G_n)]/n=((n-1)/(2n))\mathbb E[\min(c\kappa(X,Y),n)]\to\tfrac12 c\int\kappa\) by monotone convergence, with independent \(X,Y\) sampled from \(\mu\). The type-wise mean counts are finite. Condition (3.11) does not hold, since the diagonal contributes \(1/w_i\) to the squared row norm. The symmetric bounded-row-sum estimate on \(L^2(\mu)\) gives \(\|T_\kappa\|\le9\) (apply weighted Cauchy–Schwarz in each row and then sum using symmetry). The normalized type-0 indicator has Rayleigh quotient 8, and adding a sufficiently small positive multiple of the normalized type-1 indicator strictly increases that quotient, because the cross entry is positive. Thus \(1/9\le c_0<1/8\).

Let \(u(c)\) be the type-0 survival probability and \(R_i(c)\) the type-\(i\) probability for \(i\ge1\). Put \(h(s)=-\log(1-s)\), and \(a_i=w_i b_i/w_0\). The independent Poisson offspring equations give
\[
h(R_i(c))-cR_i(c)=c b_i u(c),\qquad
h(u(c))=c\left(8u(c)+\sum_{i\ge1}a_i R_i(c)\right),\qquad
\rho(c)=w_0u(c)+\sum_{i\ge1} w_i R_i(c).
\]
For \(3/4<c<5/4\), the process restricted to 0 alone has mean \(8c>6\) and survival probability above \(19/20\). Indeed its positive fixed point lies above \(19/20\) since \(h(19/20)=\log20<4<6(19/20)\). This is a lower bound on \(u(c)\). Uniformly bounded row means also bound \(u(c)\) away from 1 on this interval, using the positive probability of zero offspring.

## Bounds for one weakly coupled type

For \(3/4\le c\le5/4\), \(9/10\le u<1\), and \(0<b\le2^{-8}\), write \(r=r(c,u;b)\) for the unique positive root of \(h(r)-cr=cbu\), and \(D=h'(r)-c\). Convexity of \(h(s)-cs\), its value zero at zero, and its divergence at 1 give uniqueness and \(D>0\) at this root. All roots satisfy \(r<1/2\), since \(h(1/2)-c/2\ge\log2-5/8>1/24>cbu\). In particular the root is smooth in \((c,u)\), and \(h''\) is uniformly bounded on its range. Two lower bounds are
\[
D\ge\sqrt{cbu},\qquad D\ge r/2.
\]
For the first, put \(g(s)=h(s)-cs\), and let \(r_*\) minimize \(g\) on \([0,1)\). Then \(g(r_*)\le0\), \(g'(r_*)\ge0\) (zero unless the minimizer is the left endpoint), and \(g''\ge1\). Thus \(r-r_*\le D\), and \(cbu=g(r)\le D(r-r_*)\le D^2\). For the second, \(c<h(r)/r\), so \(D>r^{-1}\int_0^r(h'(r)-h'(s))\,ds\ge r/2\).

Implicit differentiation, holding the other argument constant for each partial derivative, yields
\[
 r_c=\frac{r+bu}{D}=\frac{h(r)}{cD},\qquad r_u=\frac{cb}{D},\qquad
 D r_{cc}=2r_c-h''(r)r_c^2,\quad
 D r_{cu}=r_u+b-h''(r)r_c r_u,\quad
 D r_{uu}=-h''(r)r_u^2.
\]
The two lower bounds for \(D\) imply \(r_c=O(1)\), \(r_u\le2\sqrt b\), \(r_{cc}=O(b^{-1/2})\) in absolute value, \(r_{cu}=O(1)\), and \(r_{uu}=O(\sqrt b)\), uniformly on the displayed domain. There is also a uniform **lower** bound \(r_{cc}\ge-C\), with no factor \(b^{-1/2}\). To see this, \(h''(r)h(r)/r=1+O(r)\) uniformly for \(r\le1/2\), and \(1/c\le1+(4/3)D\) since \(1-c\le D\). Using \(r\le 2D\) and bounded \(D\) gives
\[
 h''(r)r_c=\frac{r}{D}\frac{h''(r)h(r)}{r}\frac1c
 \le 2+O(D).
\]
Insert this into the formula for \(r_{cc}\), with \(r_c\) bounded and nonnegative, to obtain the asserted lower bound.

At \(c=1\) and fixed \(u>0\), \(h(r)-r=bu\) gives \(r\sim\sqrt{2bu}\) as \(b\downarrow0\). Here \(D=r/(1-r)\sim r\) and \(r_c=h(r)/D\to1\), so
\[
\sqrt b\, r_{cc}(1,u;b)\longrightarrow (2u)^{-1/2}.
\]

## The feedback preserves the singularity

Define \(F(c,u)=h(u)-c(8u+\sum_{i\ge1}a_i r(c,u;b_i))\). All terms and the first and second derivatives of the weighted sum converge uniformly on compact rectangles of the indicated domain: the only derivative bound growing as \(b_i\to0\) is \(O(b_i^{-1/2})\), and \(a_i=(w_i/w_0)b_i\). For \(u\ge19/20\), \(F_u>0\), since \(h'(u)\ge20\), \(8c\le10\), and \(\sum_i a_i r_u\le 2\sup_i b_i^{3/2}<1\). For every nearby \(c\), the actual survival probability \(u(c)>19/20\) solves \(F(c,u)=0\), and it is the only root in that range. The implicit function theorem at \((1,u(1))\) and this uniqueness show that \(u(c)\) is \(C^2\) on a neighborhood of 1. Restrict to a smaller closed neighborhood to bound its first two derivatives.

Now \(R_i(c)=r(c,u(c);b_i)\) there. The chain rule, the uniform lower bound for \(r_{cc}\), and the uniform bounds for \(r_{cu},r_{uu},r_u\) give \(R_i''(c)\ge-C'\) uniformly in \(i\). The same estimates and the limit at \((1,u(1))\) give \(\sqrt{b_i}R_i''(1)\to(2u(1))^{-1/2}>0\). Since \(w_i/\sqrt{b_i}=2^{i+3}\), the series \(\sum_i w_i(R_i''(1)+C')\) diverges to \(+\infty\).

For \(t\ne0\) near zero write \(\Delta_t f=(f(1+t)+f(1-t)-2f(1))/t^2\). By the uniform lower bound, \(\Delta_t R_i+C'\ge0\). Fatou's lemma for the weighted sum, along any sequence \(t\to0\), gives
\[
\liminf_{t\to0}\sum_{i\ge1} w_i(\Delta_t R_i+C')
\ge \sum_{i\ge1} w_i(R_i''(1)+C')=+\infty.
\]
The type-0 summand has finite second difference limit, so \(\Delta_t\rho\to+\infty\). Analyticity at 1 would give a finite limit; the conjecture requires it there because \(1>c_0\). This refutes the exact claim for an irreducible graphical kernel, without using a reducible collection of components or moving the initial threshold to the singular point.

**Provenance.** The explicit rates, feedback estimates and finite-difference obstruction were derived by hand in this chat. The follow-up check found that the same hub-and-types kernel template already occurs in the authors' Example 12.4 for different conclusions about small components and criticality of the dual kernel. Credit goes to that original example for the template; no novelty is claimed for its shape. The separate [exact-claim screen](20261204-bjr-analyticity-prior-art.md) did not locate the nonanalyticity conclusion or its proof. No worker, computational search, independent review, or kernel check.
