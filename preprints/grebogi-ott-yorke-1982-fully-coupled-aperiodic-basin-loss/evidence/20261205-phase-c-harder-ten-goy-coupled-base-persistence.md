# Aperiodic crisis with feedback between the phase and the expanding base

December 5, 2026 Pacific. Solo hand proof for the [admitted Grebogi–Ott–Yorke conjecture](20261205-ten-distinct-papers-goy-1982-admission.md). This extends the [analytic fold construction](20261205-phase-c-harder-ten-goy-analytic-fold-persistence.md) from an independently evolving one-dimensional base to a genuinely coupled map on the two-torus. Both phase-to-expanding-coordinate and expanding-coordinate-to-phase feedback are allowed, including near the critical circle. An angular parameter restores a prescribed irrational rotation on a persistent repelling circle. A direct transitivity proof and the width and escape estimates give the global chaotic basin change. Height does not feed back into the two-torus map, so this is still a relative persistence result, not an unrestricted disproof.

## Base perturbations and restoration of the repelling circle

Start with a smooth two-torus map close to \((x,\theta)\mapsto(3x,H_x(\theta))\), where \(H_0\) is rotation by the angular parameter \(\nu\), and, near the other fixed base point \(x_1=1/2\), \(H_{x_1}\) has a nondegenerate fixed point. An example is \(H_x(\theta)=\theta+\nu+\omega(x)\sin(2\pi\theta)\) with \(\omega(0)=0\), \(\nu\) close to a small irrational \(\alpha\), and \(\omega(x_1)>|\nu|\). Choose the constants small enough that on the whole torus \(|H_x|_{\rm derivative}\), \(|H_\theta-1|\), and the announced perturbations of the derivatives are all small. Near \(x=0\), take the reference family and perturbation analytic in \(x,\theta,\nu\). Allow arbitrary sufficiently small analytic feedback between \(x,\theta\) in that germ and sufficiently small smooth feedback in the whole torus map \(\Phi_\nu\). It is independent of the height \(z\) and of the basin parameter \(\mu\). The nondegenerate fixed point away from the circle persists by the ordinary implicit function theorem, since both \(3-1\) and \(H_\theta-1\) are nonzero there at reference.

For fixed Diophantine \(\alpha\), the invariant circle can be found **analytically**, rather than assuming that a merely smooth persistent circle has analytic dynamics. Seek

\[
K(\theta)=(v(\theta),\theta+w(\theta)),\qquad
\Phi_\nu(K(\theta))=K(\theta+\alpha),
\]

near \(K_0=(0,\mathrm{id}),\nu=\alpha\), with periodic \(v,w\). Use the following small-divisor step, with \(+\) denoting shift by \(\alpha\). For a residual \(E=\Phi_\nu(K)-K^+\), put \(M=[K',e_x]\), using the constant horizontal vector \(e_x\). This frame and its inverse are bounded near the reference embedding. The first column of \((M^+)^{-1}D\Phi_\nu(K)M\) is \((1,0)^\mathsf{T}+(M^+)^{-1}E'\), by differentiation; write \((S,\Lambda)^\mathsf{T}\) for its second column and \(B=(M^+)^{-1}\partial_\nu\Phi_\nu(K)\). On a fixed small complex neighborhood, \(S\) is small, \(\Lambda\) is close to 3 with modulus \(>2\), and \(B\) is close to \((1,0)^\mathsf{T}\).

For a correction \(M\xi\) to \(K\) and \(m_\nu\) to \(\nu\), drop the residual derivative in the first column, and solve, with \(e=(M^+)^{-1}E\),

\[
\Lambda\xi_n-\xi_n^++B_n m_\nu=-e_n,\qquad
\xi_t-\xi_t^++S\xi_n+B_t m_\nu=-e_t.
\]

The first equation has a unique bounded analytic solution \(\xi_n=u_0+u_1m_\nu\) on the same strip, by summing the forward iteration with successive inverses of \(\Lambda\). Its norms are \(O(\|E\|)\) for \(u_0\) and \(O(\|B_n\|)\) for \(u_1\). The second equation has parameter coefficient \(B_t+S u_1\) of mean near 1. Choose \(m_\nu\) to make the tangential datum mean zero and solve by Fourier division for \(1-T_\alpha\). With a strip loss \(\sigma\) the correction is bounded by \(C\sigma^{-p}\|E\|\) for a fixed \(p\). Taylor and Cauchy on a further reduced strip give a new residual bounded by \(C\sigma^{-P}\|E\|^2\): the omitted term is a multiple of \(E'\xi_t\), and all remaining terms are quadratic. Taking summable geometrically shrinking strip losses and sufficiently small initial residual yields the same double-exponential convergence as in the analytic height-fold proof. Cauchy bounds keep \(K'\) in the frame neighborhood throughout. The limit is real analytic and near the reference; its second component has positive derivative and its first component is small. This also checks the parameter required to restore the internal irrational frequency after arbitrary small feedback in the base germ.

Straighten the circle globally by the smooth diffeomorphism \((x,\theta)\mapsto(x+v(\theta),\,\theta+w(\theta))\). We may now write \(\Phi(x,\theta)=(X(x,\theta),H(x,\theta))\) with **lifts** satisfying \(X(0,\theta)=0\), \(H(0,\theta)=\theta+\alpha\). The coordinate change is close to identity in the required real norms and preserves the lift degrees \((3,1)\) in \(x,\theta\). The coupled derivatives still satisfy \(X_x\ge m>2\), small \(|X_\theta|,|\partial_xH|\), and \(H_\theta\) close to 1. In particular the lift has a forward invariant horizontal cone, with horizontal expansion by a factor \(>1\), and is a local diffeomorphism.

**Positive measure in the physical angular parameter.** Fix an interval of target frequencies around the chosen reference and a closed Diophantine subset with uniform constants \(\gamma,\tau\) and positive measure there (the excluded rational intervals have total length at most \(2\gamma\sum_{k\ge1}k^{-\tau}\), for \(\tau>1\)). The same iteration works in the norm given by the supremum on the strip plus the Lipschitz seminorm in \(\alpha\) on this subset. In detail, the difference of the two Fourier divisors' inverses is bounded by

\[
\left|\frac1{1-e^{2\pi i k\alpha}}-\frac1{1-e^{2\pi i k\alpha'}}\right|
\le 2\pi\gamma^{-2}|k|^{2\tau+1}|\alpha-\alpha'|,
\]

so the tangential Fourier step has only a larger finite strip loss. For the normal step use the resolvent identity for \(\Lambda-T_\alpha\): each inverse remains bounded on the strip by the geometric series, and variation of \(T_\alpha\) is bounded after one Cauchy loss. Multiplication, inversion of the bounded denominators, and analytic composition satisfy the corresponding product and quadratic remainder estimates in the supremum-plus-Lipschitz norm; varying a shift costs one Cauchy loss on the reduced strip. Thus the residual still satisfies \(e_{j+1}\le C\sigma_j^{-P'}e_j^2\) for a fixed larger \(P'\). At \(K_0=(0,\mathrm{id}),\nu=\alpha\), the initial residual is small also in this Lipschitz norm, by the analytic smallness in \(\nu\). Summing the corrections shows that \(\nu(\alpha)-\alpha\) has arbitrarily small Lipschitz constant. In particular \(\alpha\mapsto\nu(\alpha)\) is bi-Lipschitz on that subset for sufficiently small perturbations. It gives positive measure of **actual \(\nu\)**, rather than merely positive measure of frequencies that have not been related to physical parameters. The height parameter is then tuned individually at the collision as below.

## Why the coupled base is transitive

The global lift has an inverse \(I\). Indeed for any prescribed \(X_0\) and each input \(\theta\) there is a unique input \(x\) with \(X(x,\theta)=X_0\), since \(X_x\ge m\) and the lift has degree three in \(x\). Along these solutions the remaining map \(\theta\mapsto H(x(\theta),\theta)\) has derivative \(H_\theta-H_x X_\theta/X_x>0\) and degree one; hence it is bijective on the real lift. The inverse satisfies

\[
|I_x(x',\theta')|\le |x'|/m
\]

by \(X(0,\theta)=0\). Near \(x'=0\), the inverse also has bounds

\[
|\partial_{x'}I_x|\le a<1,\qquad
|\partial_{\theta'}I_x|\le C|x'|,\qquad
|\partial_{x'}I_\theta|\le C,\qquad
|\partial_{\theta'}I_\theta-1|\le C|x'|.
\tag{1}
\]

These follow from inverting the Jacobian and using \(X_\theta(0,\theta)=0,\ H_\theta(0,\theta)=1\). Also \(I_\theta(x',\theta')=\theta'-\alpha+O(|x'|)\) with the indicated lift choice.

Take a short vertical segment \(J=\{x_*\}\times J_\theta\) with \(|x_*|\le r\) small. On its \(N\)-fold inverse image write coordinates \((x_N,\theta_N)\) and regard them as functions of the initial phase \(t\in J_\theta\). The functions \(\theta_N(t)+N\alpha\) converge uniformly to \(g(t)\), since the phase errors are summable by \(|x_N|\le r m^{-N}\). Moreover \(g\) is strictly increasing with a uniform lower Lipschitz bound. Indeed for \(u_j=\partial_t x_j\) and \(v_j=\partial_t\theta_j\), (1) gives \(u_0=0,v_0=1\) and

\[
|u_{j+1}|\le a|u_j|+C r m^{-j}|v_j|,\qquad
|v_{j+1}-v_j|\le C|u_j|+C r m^{-j}|v_j|.
\]

On each finite range, sum the first inequality as a geometric bound for \(\sum|u_j|\), and then sum the second. This gives \(\max|v_j-1|\le C' r\max|v_j|\), uniformly in the range. Taking \(C'r<1/4\) bounds the derivatives above and below away from zero; the same bounds on differences pass to the uniform limit.

Now take any two open sets. The target has an open inverse image patch in the thin cylinder by iterating \(I\) on a real lift for finitely many steps; choose a vertical segment \(J\) there of positive angular length. The source contains a horizontal cone arc. Its iterated lift stretches horizontally with positive orientation until it contains a subarc crossing a line \(x\in\mathbb Z\). Translate the lift so this subarc is the graph \(\theta=s(x)\) near \(x=0\). For an unbounded sequence of \(N\), the phase \(s(0)\) modulo one lies strictly inside \(g(J_\theta)-N\alpha\) with room to spare, by irrationality and the positive interval length. Since \(x_N\to0\) and \(\theta_N+N\alpha\to g\) uniformly, the two endpoints of the lifted inverse segment lie on opposite sides of the graph for a consistent choice of phase lifts. The intermediate value theorem gives an intersection. Forward iteration of this intersection reaches the target. This proves transitivity in the coupled map and does not assume a skew angular extension of the tripling map.

There is also positive entropy: write \(X(x,\theta)=3x+\varphi(x,\theta)\) with periodic \(\varphi\). The continuous map

\[
\pi(x,\theta)=x+\sum_{j\ge0}3^{-j-1}\varphi(\Phi^j(x,\theta))\pmod1
\]

is onto by degree one on a horizontal loop, and satisfies \(\pi\circ\Phi=3\pi\pmod1\). This semiconjugacy is for entropy only; the preceding transitivity argument did not need it to be a differentiable coordinate. The surviving fixed point away from \(x=0\) excludes a factor from the whole base onto an irrational rotation.

## Height fold, moving barrier and basin loss

Over the straightened invariant circle use the [analytic height fold](20261205-phase-c-harder-ten-goy-analytic-fold-persistence.md) with parameter \(\mu\). Its critical graph is \(z=g(\theta)\), scale \(S(\theta)>0\), and at \(\mu_c\)

\[
f_{\mu_c,0,\theta}(g(\theta))=g(\theta+\alpha),\qquad
f_z(\mu_c,0,\theta,g(\theta))\,S(\theta)=S(\theta+\alpha).
\]

The smooth full radial family is close to the same reference with drift \(q_*(x)=\eta(1-\cos2\pi x)\), low trapping band near \(-1\), downward parameter monotonicity and negative height curvature in the upper band. The change of base coordinates above is small and analytic near the circle, so it preserves these local and global hypotheses. The critical lift has the same neutral concave scalar form in \(w=(z-g(\theta))/S(\theta)\) on the circle as in the earlier analytic proof.

Let \(U=(-r,r)\) be a small horizontal strip with no wrap during a consecutive run in \(U\), \(\psi\) supported there and equal to \(x\) near zero. Use \(B(x,\theta)=g(\theta)+S(\theta)\psi(x)l(\theta)\). The lower-edge residual

\[
R(x,\theta)=f_{\mu_c,x,\theta}(B(x,\theta))-B(\Phi(x,\theta))
\]

vanishes on the circle. Its \(x\)-derivative, divided by \(S(\theta+\alpha)\), is \(l(\theta)-\Lambda(\theta)l(\theta+\alpha)+J(\theta)\), where

\[
\Lambda(\theta)=X_x(0,\theta),\qquad
J(\theta)=\frac{\partial_x f_{\mu_c,0,\theta}(g(\theta))
-g'(\theta+\alpha)\partial_x H(0,\theta)}
{S(\theta+\alpha)} .
\]

The bounded solution is

\[
l(\theta)=\sum_{j\ge1}
\frac{J(\theta-j\alpha)}
{\prod_{i=1}^j\Lambda(\theta-i\alpha)}.
\]

The derivative bounds on the denominators and \(\Lambda>m\) give \(C^2\) convergence and small \(l\) (differentiation adds at most polynomial factors in \(j\)). This makes the first derivative of \(R\) vanish without requiring constant expansion along the circle. Since \(R\) is \(C^2\)-close to \(\varepsilon q_*\) and both vanish to first order along \(x=0\), we have \(R(x,\theta)\ge c\,\operatorname{dist}(x,0)^2\) for \(c>0\). For \(\mu\le\mu_c\) close enough the normalized upper strip \(0\le(z-B)/S\le u\) maps inward strictly at its top, and at its bottom strictly before the critical value. These inequalities use the same parameter monotonicity and margin at \(u\) as the previous case.

The width estimate also carries over. Along any consecutive run in \(U\), \(|X(x,\theta)|\ge m|x|\) in the local lift, so the sum of \(|x|\) on that run is uniformly bounded. Near the distinguished circle the normalized height derivative differs from 1 by at most \(\eta|x|+O(\mu_c-\mu)\), with small coefficients as in the prior proof. A step outside \(U\) gives a uniform positive lower height at the next step and hence strict contraction there. Everywhere the negative curvature yields the quadratic width decrease. The parameter error is absorbed by the lower height of order \(\mu_c-\mu\) after one step, since the mixed parameter–height derivative is small. Counting runs and preceding outside steps now gives bounded consecutive linear products and the same \(O(1/n)\) width estimate by reciprocals. There is no use of \(X\) being independent of \(\theta\) in any of these estimates.

The upper limit set is consequently a continuous factor of the natural extension of the **coupled** \(\Phi\): a past history uniquely determines the limiting height by nested fibers. The extension of an onto transitive map is transitive, as is seen by putting the source and target finite cylinders at the same past coordinate and applying transitivity to the two open sets at that coordinate. Therefore the upper set has a dense orbit, positive entropy from the base, and an open basin before the crisis. The widths give Hausdorff convergence to the critical set. The fixed point of \(\Phi\) away from the circle supports a fixed height by the inward inequalities, so the upper set itself retains a fixed point and cannot factor onto an irrational rotation.

At criticality the only upper boundary contact has \(x=0,z=g(\theta)\), by the strict residual away from zero. Just above it lies the high basin, and on \(x=0\) below it the critical normalized radial drift goes to the low band. The precritical negative repelling graphs over the base circle, from the same square-root barriers in the analytic fold proof, are basin boundaries approaching the contact circle. The circle has no periodic point. No orbit on it is asymptotic to an ambient periodic orbit, since the projection of such an orbit to the two-torus would have to lie on that invariant circle.

After criticality the normalized height update on the circle is uniformly below the identity on the local physical band. By continuity this persists in a small tube about the circle, in the coordinate \((z-g(\theta))/S(\theta)\). A sufficiently long stay in that tube forces every previously entered upper-band height into the low band. The two-dimensional inverse branch gives an open set of coupled base points with a stay of any required finite length. Its eventual-hitting set is dense by transitivity, with hits available after any fixed delay because \(\Phi\) is open. Thus the low basin is dense and the separated upper attractor loses its open basin.

**Scope and decision.** This proves persistence under genuine mutual feedback of the two base coordinates, not merely a rewrite of an independently expanding base in tilted coordinates. The input base perturbation may have arbitrary small feedback prior to finding and straightening its invariant circle, and the critical circles occur for positive measure of the angular parameter after this perturbation. It may also have arbitrary analytic height and angular changes of the types stated, but the two-torus map is still independent of height. Nearby general endomorphisms need not satisfy that constraint. The result is therefore unscored against the unrestricted “exceptional and depend on special symmetries” wording of the 1982 paper. [Berger's normal-expansion theory](https://www.numdam.org/item/MSMF_2013_2_134__1_0/) and [the independent robust-transitivity work on endomorphisms](https://arxiv.org/abs/1201.4806) are relevant context, not substitutes for the base transitivity or the basin-loss argument here. Reopen on controlling genuinely height-dependent base dynamics, or a verified source clarifying the intended exceptional set. Hand checked; no independent verification or priority claim.
