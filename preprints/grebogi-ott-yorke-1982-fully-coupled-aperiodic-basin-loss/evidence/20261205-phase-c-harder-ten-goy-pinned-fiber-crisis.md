# An aperiodic basin collision pinned to a fixed expanding fiber

December 5, 2026 Pacific. New solo hand construction for the [admitted Grebogi–Ott–Yorke conjecture, printed p. 1510](20261205-ten-distinct-papers-goy-1982-admission.md). The aperiodic contact persists for an open set of expanding base maps and smooth potentials **within the triangular class below**. It is no longer imposed by making a smooth function flat on an aperiodic invariant Cantor set. The upper chaotic attractor has a fixed point away from the contact, so it cannot be a dynamical extension of an irrational external rotation. The result does not establish persistence in an open set of unrestricted smooth families; it is unscored.

## Smooth autonomous family and a moving barrier

Use coordinates \((x,z,\theta)\in\mathbb T\times[-2,2]\times\mathbb T\). Let \(D\) be a smooth expanding orientation-preserving circle covering sufficiently \(C^2\)-close to tripling. It has a fixed point near zero, which we take to zero by a circle translation. Choose \(m>1\) with \(D'>m\), and a small symmetric arc \(U=(-r,r)\) about zero on which the lift of \(D\) fixes zero and takes values in \((-1/2,1/2)\).

Let \(p(z)=(1+z)z^2\), let \(\chi\) be a smooth cutoff equal to 1 on \([-1/4,1/4]\) and zero off \((-1/2,1/2)\), and use

\[
F_\mu(x,z,\theta)=\big(Dx,\ f_{\mu,x}(z),\ H_x(\theta)\big),\qquad
f_{\mu,x}(z)=z-\varepsilon p(z)+\varepsilon[q(x)-\mu]\chi(z).
\]

Here \(q\) varies in a sufficiently small \(C^2\) neighborhood of \(q_*(x)=\eta(1-\cos 2\pi x)\), for instance \(\eta=1/1024\). Choose \(\varepsilon>0\) small so all fiber maps are increasing and take \([-2,2]\) into itself for the parameters used. Let \(\mu_c=q(0)\) and take \(|\mu-\mu_c|\) sufficiently small that \(|q(x)-\mu|<1/100\). The interval \(z\le-1/4\) is forward invariant and its orbits converge in distance to \(z=-1\): on \([-1/2,-1/4]\) the drift is strictly negative because \(p(z)\ge1/32\), and outside the cutoff the drift has the sign of \(-1-z\), with monotonicity preventing overshoot of \(-1\). Similarly all points with \(z>1/4\) enter \(z\le1/4\) in a bounded number of steps by uniformly negative drift; that half-interval is invariant by the bound at \(z=1/4\).

The coordinates \((x,z)\) do not receive any forcing from \(\theta\). Each \(H_x\) is an orientation-preserving smooth circle diffeomorphism, with smooth dependence on \(x\). Require that \(H_0\) be smoothly conjugate to an irrational rotation \(R_\alpha\). Conjugate the whole angular coordinate by that fixed conjugacy so that \(H_0=R_\alpha\). No \(H_x\) for \(x\ne0\) need be a rotation. Let \(x_1\ne0\) be the fixed point of \(D\) near \(1/2\), and require \(H_{x_1}\) to have a fixed point, for example by a strict sign change of displacement in a lift. These constraints are realized for every irrational \(\alpha\in(.005,.01)\) by \(H_x(\theta)=\theta+\alpha+\gamma(x)\sin(2\pi\theta)\), with a smooth \(\gamma\) satisfying \(0\le\gamma\le.04,\ \gamma(0)=0,\ \gamma(x_1)=.04\). Perturbations for which the angular conditions remain true are allowed. The scalar argument below does not use any other features of \(H_x\).

The key point is that a perturbation of \(q\) need **not** have its minimum at the fixed point. Let \(\psi\) be smooth, supported in \(U\), and equal to the local coordinate \(x\) near zero. Set

\[
b(x)=\frac{\varepsilon q'(0)}{D'(0)-1}\,\psi(x),\qquad
R(x)=b(x)-b(Dx)-\varepsilon p(b(x))+\varepsilon[q(x)-q(0)].
\]

Then \(R(0)=R'(0)=0\). At \(q=q_*\) we have \(b=0\) and \(R=\varepsilon q_*\); thus for \(q\) sufficiently close there is a uniform constant \(c>0\) with \(R(x)\ge c\,\operatorname{dist}(x,0)^2\) for all \(x\). For example, \(q_*\ge8\eta\operatorname{dist}(x,0)^2\); the difference \(R-\varepsilon q_*\) vanishes to first order at zero and its \(C^2\) norm can be made small relative to \(\varepsilon\eta\). In particular \(R\) vanishes only at zero, nondegenerately. This uses no flat zero set, and it holds on an open \(C^2\) neighborhood of \(q_*\), allowing arbitrary small \(q'(0)\).

Use the shifted coordinate \(w=z-b(x)\) and \(u=1/8\). For \(0\le w\le u\), the cutoff is one, and the new fiber map is

\[
w'=w+R(x)+\varepsilon(\mu_c-\mu)
-\varepsilon[p(b(x)+w)-p(b(x))].
\tag{1}
\]

For \(\mu\le\mu_c\) close to \(\mu_c\), this increasing map takes \([0,u]\) into itself and sends \(u\) strictly below \(u\). To verify the top inequality, at the reference potential \(R\le2\varepsilon\eta<\varepsilon p(u)/8\); by shrinking the neighborhood and parameter interval, use \(R<\varepsilon p(u)/4\), \(\mu_c-\mu<p(u)/8\), and \(p(b+u)-p(b)>p(u)/2\). For \(\mu<\mu_c\), the lower edge is sent strictly inward as well.

## The upper attractor is chaotic without a global rotational drive

The fiber widths shrink uniformly under any backward base history, including at \(\mu=\mu_c\). Here is a bound that allows the thin coordinate shift \(b\) to have either sign. For a forward interval with lower endpoint \(w_k\) and width \(\ell_k\), integration of \(p'(b+w)\ge2w-2|b|\) in (1) gives

\[
\ell_{k+1}\le (1+2\varepsilon |b(x_k)|-2\varepsilon w_k)\ell_k-\varepsilon\ell_k^2 .
\]

Let \(\rho=\inf_{x\notin U}R(x)>0\). If \(x_{k-1}\notin U\), then \(w_k\ge\rho\) by monotonicity and the value at zero. For any consecutive run inside \(U\), expansion gives \(\sum |x_k|\le r/(1-1/m)\) in local coordinates, so its sum of \(|b(x_k)|\) is at most \(B=r\|b'\|_\infty/(1-1/m)\). Shrink the \(q\) neighborhood so \(B<\rho/2\). With

\[
\alpha_k=1+2\varepsilon|b(x_k)|-2\varepsilon\rho\,\mathbf1_{\{x_{k-1}\notin U\}},
\]

omit the negative term for the first step of an interval if no predecessor is available. Products of any consecutive \(\alpha_k\)'s are then bounded by \(\exp(2\varepsilon B)\): each inside run costs at most \(2\varepsilon B\) in the logarithm of the product, each preceding outside step supplies a penalty \(2\varepsilon\rho\), and at most one inside run lacks that penalty. All \(\alpha_k\) are positive and bounded by a fixed constant. For a nonzero width, taking reciprocals in \(\ell_{k+1}\le\alpha_k\ell_k-\varepsilon\ell_k^2\) gives

\[
\ell_{k+1}^{-1}\ge\alpha_k^{-1}\ell_k^{-1}+\varepsilon\alpha_k^{-2}.
\]

Iteration and the product bound give \(\ell_n^{-1}\ge c_1 n\) for a uniform \(c_1>0\). This proves the required width bound, with zero widths harmless.

Consequently the intersection of nested images of the upper strip times the circle is the image of a continuous surjection from \(\widehat D\times\mathbb T\), where \(\widehat D\) is the space of past histories of \(D\). For each history, the nested fiber intervals determine one height; its dependence on history is continuous by the uniform width bound and the finite-iterate maps. Every point of the intersection has a compatible history by compactness. The angular coordinate can be arbitrary because each \(H_x\) is onto. The induced dynamics before projection is the natural extension shift on \(\widehat D\), with \(\theta'=H_x(\theta)\), so the surjection respects dynamics. Strict trapping gives an open basin for \(\mu<\mu_c\), and the uniform width bound gives Hausdorff convergence of the upper sets as \(\mu\uparrow\mu_c\).

For transitivity, the needed fact about the angular extension is elementary. Use a local inverse branch \(J\) of \(D\) fixing zero. For a point \(x_*\) close to zero, the transport

\[
C_N=H_{Jx_*}\circ H_{J^2x_*}\circ\cdots\circ H_{J^Nx_*}
\]

satisfies \(C_N R_{-N\alpha}\to C\) uniformly for some orientation-preserving circle homeomorphism \(C\). Indeed \(H_{J^jx_*}\) is \(O(m^{-j})\)-close to \(R_\alpha\) in \(C^1\). The products of these maps have a uniform upper and lower derivative bound from the summable deviations; the difference of successive \(C_N R_{-N\alpha}\)'s is bounded by a constant times \(m^{-N}\) by applying the uniform Lipschitz bound to the one additional factor. Uniform inverse Lipschitz bounds pass to the limit.

Choose any two open history-and-angle cylinders. At the starting cylinder choose a base interval whose finite itinerary lies inside its prescribed windows. Some iterate of that interval contains a neighborhood of zero, because an expanding circle covering is topologically exact; restrict to an inverse branch into the chosen interval there. Likewise an open arc about zero eventually covers the base circle, so one can choose \(x_*\) there and a fixed finite exit leading through the ending history windows. Use the starting inverse branch to reach \(J^Nx_*\), follow the \(N\) iterates to \(x_*\), then take the fixed exit. The angular map on the finite entry converges uniformly as \(N\to\infty\), by continuity and \(J^Nx_*\to0\). The exit map is fixed and invertible. Thus for a fixed starting angle in the first cylinder the possible ending angles are, up to \(o(1)\), the images under a fixed circle homeomorphism of a sequence of the form \(\theta_0+N\alpha\). Since \(\alpha\) is irrational, some arbitrarily long choice lands in the ending angular interval. This proves transitivity, and the compact factor has a dense orbit. It has positive entropy because it projects onto the degree-three expanding circle map.

There is also a genuine fixed point of the upper set above \(x=x_1\), for all parameters under discussion on the upper side: \(b(x_1)=0\), and \(p(z)=q(x_1)-\mu>0\) has a solution \(z\in(0,u)\) by the strict top inequality and \(R(x_1)>0\). Pair it with a fixed angle for \(H_{x_1}\). This fixed point rules out a continuous factor from the **whole** upper attractor onto any irrational rotation. Even the angular skew map on \((x,\theta)\) has no nontrivial commuting fiber-preserving homeomorphism: such a map is \(R_\delta\) at \(x=0\) by density of the irrational orbit, and along the inverse branch its fiber map at \(x_*\) is conjugate to this rotation by the limiting transport just established. Take \(x_*=x_1\) (the inverse orbit becomes local after finitely many steps). The fiber commuter there must send the finite nonempty fixed-point set of \(H_{x_1}\) to itself in our explicit sine-model family with two fixed points. One can impose that one fixed point is attracting and the other repelling, as in the example; both are then fixed individually by any commuter. A conjugate of \(R_\delta\) with a fixed point has \(\delta=0\); the same transport from zero to any \(x_*\) yields identity on all fibers. This last assertion concerns common phase symmetry of the angular extension, not all ambient centralizers.

## Contact and loss

At \(\mu=\mu_c\), the only way a point of the closed upper strip can be sent to \(w=0\) is from \(w=0,x=0\) by (1), monotonicity, and strict positivity of \(R\) away from zero. Thus the upper set meets the lower graph in exactly the circle \(x=0,z=0\). At every other upper point \(0<w<u\), so it is in the open high basin. On the contact circle, pushing \(z\) slightly upwards reaches the high basin; a negative push over \(x=0\) iterates monotonically to the lower attracting band since \(z'=z-\varepsilon p(z)\) near zero. This identifies the contact circle as precisely the intersection with the basin boundary. For \(\mu<\mu_c\), the scalar map over \(x=0\) has a small negative unstable fixed height determined by \(p(z)=\mu_c-\mu\); heights just below it fall to the lower band and those just above it reach the upper strip. These boundary circles approach the contact circle. The latter carries \(H_0\) and has no periodic points; no orbit on it can be asymptotic to a periodic orbit in the ambient map either, since that orbit would have to project to \(x=0\).

For any \(\mu>\mu_c\) sufficiently close, choose an open arc about zero on which \(q(x)-\mu<-(\mu-\mu_c)/2\). There is a smaller open arc whose first \(N\) iterates stay there, for any specified finite \(N\). During these steps every still-upper radial trajectory in \([-1/4,1/4]\) decreases at least \(\varepsilon(\mu-\mu_c)/2\) each time. For \(N\) large, the entire upper interval is sent below \(-1/4\). The set of base points eventually hitting that smaller arc is open and dense by topological exactness; the hits at arbitrarily late times are also dense (the nested intersections of these open dense eventual-hit sets suffice). Every radial orbit has a uniform entry time into \(z\le1/4\). Thus points reaching the low band are dense in the full space, so no surviving high set has an open basin. The upper branch of chaotic attractors, separated from the low band, has disappeared.

## Allow the internal angle to feed back into the radial equation

The radial potential can in fact depend on \(\theta\) without imposing any angular symmetry away from the contact fiber. Let \(q(x,\theta)\) be smooth and sufficiently \(C^3\)-close to \(q_*(x)\), subject only to \(q(0,\theta)=q_0\) constant on that fiber. Keep \(H_x\) independent of \(z\), so \(x,\theta\) together determine the input to the radial map. Now use \(b(x,\theta)=\psi(x)k(\theta)\), \(\Lambda=D'(0)\), and, in the angular coordinate with \(H_0=R_\alpha\), set

\[
k(\theta)=\varepsilon\sum_{j=1}^\infty \Lambda^{-j}
\,\partial_xq(0,H_0^{-j}\theta).
\]

The sum converges smoothly; in particular its \(C^2\) norm is as small as needed by the \(C^3\) bound on the perturbation. It solves \(k(\theta)-\Lambda k(H_0\theta)+\varepsilon\partial_x q(0,\theta)=0\). At \(\mu_c=q_0\) define

\[
R(x,\theta)=b(x,\theta)-b(Dx,H_x\theta)-\varepsilon p(b(x,\theta))
+\varepsilon(q(x,\theta)-q_0).
\]

Both \(R(0,\theta)\) and \(\partial_xR(0,\theta)\) vanish identically. In the derivative, the term from differentiating \(H_x\theta\) is zero at \(x=0\) because \(\psi(D0)=0\). Uniform Taylor bounds in the \(x\) coordinate give \(R(x,\theta)\ge c\,\operatorname{dist}(x,0)^2\) just as before. Equation (1) and the top bound hold uniformly with \(b,R\) now depending on \(\theta\). The run estimate uses \(|b(x,\theta)|\le\|\partial_x b\|_\infty |x|\) on \(U\) and \(b=0\) outside \(U\); hence the same interval-width proof applies to every history of \(x,\theta\). A past \(x\)-history and current \(\theta\) uniquely determine the past angles by the invertibility of the \(H_x\)'s, so the same transitive angular extension of \(\widehat D\) still maps onto the upper attractor via the unique limiting height.

The exact contact remains \(x=0,z=0\) for all angles: on that fiber the radial map is independent of \(\theta\). The above fixed point at \(x_1\) uses \(q(x_1,\theta_1)\), with \(\theta_1\) a fixed point of \(H_{x_1}\); positivity and the top bound at that angle give the same fixed height. For each supercritical \(\mu\), the escape arc can be chosen to satisfy \(\sup_\theta q(x,\theta)<(\mu+q_0)/2\) by continuity on the compact contact circle. Thus the escape proof is unchanged despite feedback from the angle. In particular nontrivial couplings such as a small \(x\)-dependent sine term in the radial potential are allowed, and so are perturbations of the first radial derivative profile \(\partial_xq(0,\theta)\); its compensation is solved rather than imposed.

**Meaning and limits.** The critical value and barrier persist under an open \(C^2\) range of \(q(x)\)'s and expanding \(D\)'s, and under an open \(C^3\) range of \(q(x,\theta)\)'s relative to the constant-contact-fiber condition. The base can be recentered at its persistent fixed point, and the construction works for all irrational angles in the displayed finite parameter interval. Aperiodicity is not obtained by imposing a flat minimum on a prescribed invariant Cantor set or by driving the full attractor with an irrational phase. [Osinga–Feudel](https://doi.org/10.1016/S0167-2789(00)00031-2) already found a nonperiodic boundary partner for an externally quasiperiodically forced system; this proof supplies a different internal mechanism with exact escape and persistence in the specified family. The triangular dependence and the dynamics on the distinguished fiber remain restrictions. This does not establish nonexceptionality in the space of unrestricted smooth families, and the 1982 article does not specify a topology or measure for that phrase. Keep the source admitted and this construction unscored. Reopen on persistence with angle-dependent radial dynamics **on** the critical fiber or feedback into the base, or on contemporaneous evidence fixing an intended scope that this construction satisfies. Hand checked; no independent verification or priority claim.
