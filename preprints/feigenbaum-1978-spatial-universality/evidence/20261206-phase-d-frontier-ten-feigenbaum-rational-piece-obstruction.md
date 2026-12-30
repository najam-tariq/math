# Rational pieces cannot repair the exact Feigenbaum return construction

December 6 Pacific. Solo hand test for [the provisional Feigenbaum candidate](20261206-phase-d-frontier-ten-feigenbaum-admission.md). The [previous return-pairing test](20261206-phase-d-frontier-ten-feigenbaum-return-pairing.md) showed that asymmetric branches or alternating full parabolic branches cannot remove the stationary right inverse in the existing exact construction. A different repair would replace the noncentral formulas by polynomial or rational patches and match a regular slope there. The degree identity below precludes this in an entire finite cycle of exact affine-normalized returns. It allows unbounded degrees and infinitely many patch boundaries. The obstruction is to this construction strategy and does not require the stationary-inverse assumption in [Feigenbaum's published local argument, p. 31](https://sites.math.rutgers.edu/~zeilberg/Bio21/MF78.pdf#page=8).

## Setup and statement

Use the notation of the return-pairing note, with \(j\bmod p\), \(s_j=-a_j\), \(0<a_j<1\), \(F_j(0)=1\), \(F_j(1)=-a_j\), and continuous strictly monotone branches on the corresponding sides of zero. Assume the whole exact return
\[
 F_j^2(s_j x)=s_jF_{j+1}(x),\qquad
 F_j(s_j[-a_{j+1},1])\subseteq[0,1].
\]
Assume the full two-sided tip \(1-F_j(x)\sim K_j|x|^z\), \(K_j>0,\ z>1\). The return-pairing proof makes \(F_j(-u)=F_j(u)\) for \(0\le u\le a_j\): the equal-height pairing commutes with a nontrivial contraction after an even full cycle, and its ratio to the identity tends to one at the tip. Thus \(T_j(x)=F_j(a_j x)=F_j(-a_j x)\) is strictly decreasing on \((0,1)\), its image is in \((0,1)\), and
\[
 F_j(T_j(x))=-a_j F_{j+1}(x). \tag{1}
\]

Call a point rational for a branch if the branch agrees with a rational function on an open interval about that point. The rational points form an open set. **If some phase has a rational formula on a one-sided neighborhood of the tip, or if every phase has a rational formula on a one-sided neighborhood of the critical value \(1\), then at least one phase has an open subinterval in \((0,1)\) with no rational point.** In particular no finite piecewise rational model of this type works, even if it abandons the full parabolic transition and tunes all the inverse slopes.

## Generic degree identity

Suppose to the contrary all the rational-point sets \(U_j\subset(0,1)\) are dense. Pull their intersection back by every finite word, including the empty word, in the maps \(x\mapsto a_j x\) and \(T_j\), all \(j\). These maps take open subintervals to open subintervals of \((0,1)\), so each pullback is open dense. Their intersection \(E\) is dense by Baire and closed under applying any of these maps. In particular \(x,a_j x,T_j x\in U_i\) for all \(i,j\) and \(x\in E\).

Let \(d_j(x)\ge1\) be the degree on the Riemann sphere of the rational function of a rational germ at \(x\), after cancellation. Uniqueness of the formula on an open interval makes this well-defined; nonconstancy follows from strict monotonicity. For \(x\in E\), apply (1) on a small interval staying in the relevant pieces. The rational functions agree identically because they agree on that interval. Hence
\[
 d_{j+1}(x)=d_j(T_j(x))\,d_j(a_j x). \tag{2}
\]
For a direct degree check, a generic complex target has exactly the outer degree many distinct preimages, away from the finite exceptional values of the inner map, and each has exactly the inner degree many distinct preimages. This counts the degree of the composition without assuming that displayed numerators and denominators were already reduced. Precomposition by \(x\mapsto a_jx\) or multiplication of values by \(-a_j\) does not change the degree.

To iterate (2) starting at phase \(i\) and \(x_0=x\in E\), set \(x_{r+1}=a_{i-r-1}x_r\), with indices modulo \(p\). After \(k\) steps \(d_i(x)\) equals \(d_{i-k}(x_k)\) times the product of the \(k\) factors \(d_{i-r-1}(T_{i-r-1}(x_r))\) for \(0\le r<k\). Both points in every factor stay in \(E\). Also \(x_r\to0\).

## A rational tip germ in even one phase is impossible

Suppose phase \(\ell\) is rational just to the right of zero. Its rational formula extends across zero because the finite limit there rules out a pole. The tip order greater than one makes its derivative zero there. It cannot have degree one: a nonconstant Möbius function has no zero derivative where its value is finite. Thus this phase has a germ of degree at least two. From any phase \(i\) and any point \(x\in E\), iterate (2) until \(i-k=\ell\bmod p\) and \(x_k\) is in that tip germ. Every product factor is at least one, so \(d_i(x)\ge2\) for every \(x\in E\) and every \(i\). Now iterate (2) again. Since the points in *all* factors are in \(E\), the product is at least \(2^k\) for arbitrary \(k\), impossible for the fixed integer \(d_i(x)\).

## Rational collars at the critical value force a forbidden tip germ

Suppose instead that all phases have rational formulas in intervals just below \(1\); write \(c_j\) for their degrees. As \(r\to\infty\), the point \(T_{i-r-1}(x_r)\) enters its phase's collar (there are only finitely many phases). Each \(c_j\) occurs infinitely often among the factors of (2). If any \(c_j>1\), the partial products grow without bound. Thus all collars are Möbius.

Let \(R_j\) be this Möbius formula on the collar, and \(M_j=R_j^{-1}\circ(u\mapsto-a_j u)\). The collar formula gives \(R_j(1)=-a_j\), again with no pole, so \(M_j(1)=1\). Equation (1) gives, for sufficiently small positive \(x\),
\[
 F_j(a_j x)=M_j(F_{j+1}(x)).
\]
Composing around the cycle gives
\[
 F_j(A x)=M(F_j(x)),\qquad A=\prod_{i=0}^{p-1}a_i,\qquad
 M=M_j\circ M_{j+1}\circ\cdots\circ M_{j+p-1}.
\]
Here \(M(1)=1\) and \(M'(1)=A^z\), by taking the ratio of the two tip deficits, with \(0<A^z<1\). This Möbius map has a second fixed point distinct from \(1\); a Möbius coordinate \(L\) sending \(1\) to zero and the second fixed point to infinity satisfies \(L(M(u))=A^z L(u)\). The quotient \(L(F_j(x))/x^z\) is invariant under \(x\mapsto A x\) and tends to \(-K_j L'(1)\ne0\) at zero. Therefore it is actually constant on the germ, so \(F_j(x)=L^{-1}(-K_j L'(1)x^z)\).

For integral \(z\ge2\) this gives a rational tip germ, already excluded. For nonintegral \(z>1\), it gives no rational formula on any interval in the germ: otherwise \(x^z=L(F_j(x))/(-K_jL'(1))\) would agree with a rational function on that interval. Real-analytic uniqueness continues the agreement toward zero (an intermediate pole would contradict the finite limit of \(x^z\) there). The resulting rational function has at zero a zero of integer order, contradicting \(z\notin\mathbb N\). In both cases the dense-rational assumption fails.

## Disposition

The archived stationary examples are consistent with the result: they use inverse branches of non-Möbius polynomials on the outer tiles, not rational formulas on every patch. The calculation excludes using a dense set of rational patches while retaining an exact tip formula in one phase or a rational collar at each critical value. It does not exclude nonrational patches, constructions with no exact finite cycle, or the models in [Chandramouli–Martens–de Melo–Tresser](https://arxiv.org/abs/0710.0667) under their distinct tip condition. Only return to this candidate with a concrete nonrational transition maintaining nonzero precritical slopes and a way to verify its multiplicative cascade. Hand proof, no independent review, priority claim, or tally credit; the existing candidate remains provisional.
