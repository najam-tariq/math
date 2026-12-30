# Gromov §8.3 p. 110: asymptotic volume minimization can fail by a factor of three

2026-12-04. Solo pen-and-paper counterexample to the [printed p. 110 expectation after conditions (1) and (2)](20261204-gromov-asymptotic-minimization-source.md). [Separate prior-art screen](20261204-gromov-asymptotic-minimization-prior-art.md).

There is a smooth, closed, embedded (disconnected) minimal two-variety \(W\subset H^3\) spanning a smooth pair of ideal circles and satisfying the stated growth condition (1), for which competitors with the same truncated boundary have asymptotically one third of its area. Unlike the [previously scored crossing witness for p. 109](20261204-gromov-visual-density-counterexample.md), \(W\) has no crossings and satisfies the local visual-density bound everywhere.

## Two distinct disjoint catenoids for the same pair of ideal circles

In hyperbolic Fermi coordinates \((r,z,\theta)\) about the axis, the metric is \(dr^2+\cosh^2r\,dz^2+\sinh^2r\,d\theta^2\), and the planes \(P_s=\{z=s\}\) are totally geodesic. For a waist radius \(b>0\), let
\[
Q(r)=\sinh r\cosh r,\qquad
u_b(r)=\int_b^r\frac{Q(b)}{\cosh t\sqrt{Q(t)^2-Q(b)^2}}\,dt,\qquad
a_b=u_b(\infty).
\]
The union of \(z=\pm u_b(r)\), \(r\ge b\), is the standard spherical catenoid. For completeness its rotational area integrand divided by \(2\pi\) is \(\sinh r\sqrt{1+\cosh^2r\,(z')^2}\); the derivative with respect to \(z'\) is the constant \(Q(b)\) on the upper graph and its negative below. Rotational symmetry makes the Euler–Lagrange condition equivalent to zero mean curvature. At the waist \(u_b\) is \(\sqrt{r-b}\) times an analytic factor nonzero at \(b\), so the two graphs join smoothly. It is properly embedded, and \(u_b'(r)=O(e^{-3r})\) gives \(a_b-u_b(r)=O(e^{-3r})\).

The function \(a_b\) is positive and continuous, and tends to zero as \(b\to0\) and as \(b\to\infty\). Indeed \(Q'(r)/Q(r)=\tanh r+\coth r\ge2\) gives
\[
0\le u_b'(b+t)\le\frac1{\cosh b\sqrt{e^{4t}-1}}\qquad(t>0).
\]
The majorant without \(\cosh b\) is integrable. For fixed \(t>0\) the integrand tends to zero as \(b\to0\) since \(Q(b)\to0\), and the factor \(1/\cosh b\) handles \(b\to\infty\). The same domination gives continuity. Take \(a=a_1/2\). There exist \(0<b_1<1<b_2\) with \(a_{b_1}=a_{b_2}=a\).

Call these catenoids \(C_1,C_2\). They are disjoint. For \(r\ge b_2\), the tail \(a-u_b(r)\) increases strictly with \(Q(b)\), since the tail integrand does, so the upper ends are strictly ordered and likewise the lower ends. At \(r=b_2\) only the second catenoid is at its waist. Both lie strictly between \(P_{-a}\) and \(P_a\). Put
\[
W=P_{-a}\ \sqcup P_a\ \sqcup C_1\ \sqcup C_2,\qquad
V=\partial_\infty P_{-a}\ \sqcup\ \partial_\infty P_a.
\]
The union is a complete closed embedded minimal variety. The two plane disks in the compactification kill both classes of \(V\), giving the published spanning condition. Each catenoid end is \(O(e^{-2r})\) from its corresponding plane as a subset, by moving in \(z\) at fixed \(r,\theta\). The same estimate in both directions applies in the sense of distance tending to zero. The geodesic cone from the axis point \((0,0)\) over \(V\) approaches the same planes: in its radial parametrization the rays satisfy \(\tanh z(t)=\pm\tanh(a)\tanh t\) and \(\sinh r(t)=\operatorname{sech}(a)\sinh t\). Thus the ideal-boundary set and the cone asymptotics as sets are both as required. The catenoids can be oriented oppositely to one another at infinity; the two disk components then give algebraic boundary exactly \(V\) after orienting its circles accordingly.

## A cheaper competitor with the exact geodesic-ball boundary

Choose \(w=(0,a)\in P_a\). The geodesic sphere of radius \(R\) about \(w\) has equation
\[
\cosh r\,\cosh(z-a)=\cosh R .
\]
For each end of \(C_i\), for all sufficiently large \(R\) there is one crossing circle of this sphere. In fact the expression on the left eventually increases strictly with \(r\) on that end, since \(z'(r)=O(e^{-3r})\); the compact waist region is inside the ball for large \(R\). Let \(r_i^\pm(R)\) be these cutoff radii and \(r_P^\pm(R)\) the cutoff radii on the planes \(P_{\pm a}\). All these radii equal \(R+O(1)\), since \(0\le |z-a|\le2a\). Taking logs of the sphere equation on the plane and on the catenoid, their \(\log\cosh r\) values differ by \(O(e^{-3R})\), using \(z=\pm a+O(e^{-3R})\) and the Lipschitz constant one of \(\log\cosh\). Its derivative in \(r\) is bounded below away from zero at these radii. Hence
\[
r_i^\pm(R)=r_P^\pm(R)+O(e^{-3R}).
\]

The two upper catenoid circles differ in both \(r\) and \(z\) by \(O(e^{-3R})\), and the same is true of the two lower circles. Join each pair by the annulus obtained by linear interpolation of the meridian coordinates \((r,z)\) and using the same angular \(\theta\) on both circles. These annuli lie in the ball because \(\log\cosh r+\log\cosh(z-a)\) is convex in \((r,z)\). Their meridian lengths in the Riemannian metric are \(O(e^{-2R})\) (the \(z\) direction has factor \(\cosh r=O(e^R)\)), and the angular circumferences are \(O(e^R)\). Each therefore has area \(O(e^{-R})\). Their entire boundary consists of exactly the four catenoid intersection circles. With the catenoids oriented oppositely these annuli can also be oriented to match those boundary orientations. Retain the two truncated plane disks as the competitors for their own intersection circles. This gives a competitor for the exact truncated boundary, whether one uses subset spanning, oriented cycles, or mod-two cycles.

Write \(A_P(R)\) for the sum of the areas of the two truncated plane disks. It is of order \(e^R\) since each area is \(2\pi(\cosh r_P^\pm-1)\). On a catenoid end its truncated area is
\[
2\pi\int_{b_i}^{r_i^\pm(R)}\sinh r\sqrt{1+\cosh^2r\,u_{b_i}'(r)^2}\,dr
=2\pi\cosh r_i^\pm(R)+O(1).
\]
Indeed at infinity the difference of the integrand from \(\sinh r\) is \(O(e^{-3r})\), and the fixed waist endpoint has an integrable square-root singularity in this graph parametrization. The radius estimate then shows each catenoid contributes \(A_P(R)+O(1)\). Consequently, denoting the constructed competitor by \(D_R\),
\[
\operatorname{area}(W\cap B_w(R))=3A_P(R)+O(1),\qquad
\operatorname{area}(D_R)=A_P(R)+O(e^{-R}),
\]
and the ratio tends to three. In particular condition (2) fails, already for \(\varepsilon=1\). Condition (1) holds at this center: the area and the comparison hyperbolic 2-ball area both grow as \(e^R\).

## Why this witness is distinct from the local-density counterexample

Every point of \(W\) is on a single embedded smooth sheet, so the local density is one. On the planes one of the two ideal circles contributes exactly one to the normalized visual volume. On either catenoid, [Nguyen's visual-hull bound, Corollary 4.2](https://arxiv.org/html/2105.12625v5#S4) applies to that individual complete minimal surface with its two regular ideal circles, giving \(\operatorname{Vis}(V,w)\ge1\). The catenoid compactifies individually with one smooth end at each circle (the formula for \(z\) is smooth in \(e^{-r}\) at zero). Hence \(W\) satisfies the p. 109 local inequality; the multiplicity appears only in the leading area of large truncations. This proof checks the p. 110 condition directly and does not infer failure from that earlier scored conjecture.

**Provenance.** The catenoids and their shared-circle phenomenon are classical. The choice of two nested catenoids plus two planes, the exact geodesic-ball boundary comparison, and the uniform factor-three failure were derived by hand in this chat. No independent review, compiler verification, worker, or computational construction search.
