# Qi Conjecture 4: one directed coupling does not confine the complex eigenvectors

2026-12-04. Solo pen-and-paper witness test; **no disproof**. Qi's [published Conjecture 4, printed p. 1319](https://www.math.ucdavis.edu/~saito/data/tensor/qi-eigen-1.pdf#page=18) is separate from his real H-eigenvector Conjecture 5. The [eligibility and exact-claim search](20261204-qi-complex-span-hand-test.md) records the DOI 10.1016/j.jsc.2005.05.007, exact [OpenAlex W2090208105](https://openalex.org/W2090208105) with 1,585 citations, and journal source. A fresh exact wording and number search found the same original and no exact resolution; it also found no identification of the construction below. No mathematical priority is asserted.

## Candidate and obstruction

Write \(m=d+1\ge4\) even and \(D=x^m+y^m+z^m\). For a ternary form \(f\), the complex eigenvector condition is \(\nabla f=\lambda\nabla D\). Test the family \(f=cx^m+a x z^d+P(y,z)\), with \(a\ne0\) and \(P\) a binary homogeneous form of degree \(m\). The coupling removes the \(z\)-axis as a candidate direction. Adding a nonzero \(y^d z\) term to \(P\) also removes the \(y\)-axis. This gives a concrete attempt to leave only the \(x\)-axis and directions in a single plane through it. In fact this entire family spans, even with complex coefficients.

Subtracting \(cD\) shifts eigenvalues and lets us take \(c=0\), changing only \(P\) by a diagonal binary form. With \(p(y)=P(y,1)\) and \(q(y)=mp(y)-yp'(y)\), the equations in the chart \(z=1\) are
\[
a=m\lambda x^d,\qquad p'(y)=m\lambda y^d,\qquad da x+q(y)=m\lambda.
\]
The direction \([1:0:0]\) always solves the full homogeneous system.

Suppose \(p'(y)=y^r v(y)\) with \(v(0)\ne0\) and \(0\le r<d\). At \(y\ne0\), solving for \(\lambda\) and \(x\) reduces the equations exactly to
\[
v(y)T(y)^d=d^d a^{d+1}y^{(d-r)(d+1)},\qquad
T(y)=v(y)-y^{d-r}q(y).
\]
Every root of this polynomial equation is nonzero, since \(T(0)=v(0)\ne0\). At a root, both \(v\) and \(T\) are nonzero. Conversely such a root gives a solution by \(m\lambda=v(y)/y^{d-r}\) and \(x=T(y)/(da\,y^{d-r})\).

Here is a bound on the number of distinct roots. Put \(A=vT^d\), \(B=-d^d a^{d+1}y^{(d-r)(d+1)}\), and \(C=A+B\). These are pairwise coprime since \(A(0)\ne0\). If \(s_F\) counts the distinct roots of a nonzero polynomial \(F\), the polynomial [Mason–Stothers inequality](https://doi.org/10.1093/qmath/32.3.349) gives \(\deg A\le s_A+s_B+s_C-1\). In this case it follows directly by taking \(W=B'C-BC'\): it is nonzero because \(B\) and \(C\) are not proportional, it has degree at most \(\deg B+\deg C-1\), and \(F/\operatorname{rad}F\) divides \(W\) for each of \(F=A,B,C\) (replace \(C\) or \(B\) using \(C=A+B\)). These three divisors are coprime. Comparing degrees gives the bound. Since \(s_B=1\), \(s_A\le\deg v+\deg T\) and \(\deg A=\deg v+d\deg T\), it follows that
\[
s_C\ge(d-1)\deg T.
\]

- If \(p'(0)\ne0\), use \(r=0\). The coefficient of \(y\) in \(q\) is \(d p'(0)\ne0\), so \(\deg(y^d q)\ge d+1>\deg v\). Thus \(\deg T\ge d+1\), and at least \((d-1)(d+1)\ge8\) different values of \(y\) occur. Any two yield directions \([x_1:y_1:1]\), \([x_2:y_2:1]\) that span with \([1:0:0]\), since \(y_1\ne y_2\).
- If \(p'(0)=0\), the chart equations always have a solution at \(y=0\): solve \(a=x^d(da x+mp(0))\), whose nonconstant right side is zero at \(x=0\). If the coefficient \(p_d\) of \(y^d\) is zero, the homogeneous equations also hold at \([0:1:0]\), giving spanning immediately. If \(p_d\ne0\), then \(1\le r\le d-1\) and \(q\) has degree \(d\) with leading coefficient \(p_d\). Therefore \(\deg T=2d-r>\deg v\), and the displayed root bound yields a chart solution with \(y\ne0\). That, the \(y=0\) chart solution, and \([1:0:0]\) again span.

For the real subfamily with \(a=0\), the \(x\)-axis and two independent binary eigenvectors already span: the binary ratio \(P(y,z)/(y^m+z^m)\) has two distinct real extremal directions if nonconstant, and all directions are eigenvectors if constant.

## The constant restriction route also fails

For real \(f\), suppose all complex eigenvectors lie in a hyperplane. Choose a real hyperplane \(H\) containing them, by conjugation invariance of their span. Every real extremum of \(f/D\) on real projective space is an eigenvector, and hence lies in \(H\). Therefore \(f/D\) cannot be constant on \(H\) unless its global maximum and minimum agree and \(f\) is a scalar multiple of \(D\); in that case every direction is an eigenvector and they span. In particular the zero restricted gradient determinant case in the [previous ternary degeneracy test](20261204-qi-complex-span-hand-test.md) cannot occur at a counterexample. A candidate must have at least two different eigenvalues already on its proposed containing plane.

**Decision.** Park further one-coupling variants. Reopen only with a concrete interaction outside this family and a mechanism to control every complex eigenvector, including all affine chart solutions and directions at infinity. None of these exclusions is a campaign disproof.
