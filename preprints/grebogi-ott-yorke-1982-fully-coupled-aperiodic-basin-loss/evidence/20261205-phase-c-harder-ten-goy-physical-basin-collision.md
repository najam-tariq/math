# A physical chaotic component reaches the fully coupled aperiodic collision

December 5, 2026 Pacific. Solo hand proof for the [admitted Grebogi–Ott–Yorke conjecture](20261205-ten-distinct-papers-goy-1982-admission.md), completing the physical-measure test left open by the [fully coupled basin-loss proof](20261205-phase-c-harder-ten-goy-full-feedback-entropy-loss.md). On the precritical side there is an ergodic physical SRB measure of positive entropy with a positive-volume set of initial conditions asymptotic to its support, wandering densely there in the statistical sense. Its support reaches the contact circle in the critical limit. This proof does not assert transitivity of the *entire* maximal trapping set. Qualifying status is handled separately in the [scope and priority audit](20261205-phase-c-harder-ten-goy-physical-basin-audit.md).

## A reference with uniform negative center averages

Use the full-feedback construction, replacing the degree three by a sufficiently large integer \(m\equiv1\pmod4\). Give the reference map the following coordinate lifts near the physical height band:

\[
\begin{aligned}
X_0&=m x,\\
\Theta_0&=\theta+\nu+\frac{\delta}{2\pi}
 \big[a(x)\sin(2\pi\theta)+b(x)\cos(2\pi\theta)\big],\\
Z_0&=z-\varepsilon p(z)+\varepsilon(q_*(x)-\mu),\\
a(x)&=\sin(2\pi x),\qquad b(x)=\sin(4\pi x),\qquad q_*(x)=\eta(1-\cos(2\pi x)).
\end{aligned}
\]

Here \(0<\delta<1/8\) and \(\varepsilon,\eta>0\) are small. One can use the globally analytic \(2\pi\)-periodic height function

\[
p(z)=\frac{2(1-\cos z)\sin(z+1)}{\sin 1}.
\]

On the physical band \([-2,2]\), \(p\) has the sign of \(z+1\) away from its quadratic zero at 0, \(p'(-1)>0\), and \(p(z)=z^2+O(z^3)\) near zero. Thus this reference has the strict endpoint bounds, the low trapping band and the local fold used in the full-feedback proof, taking the upper and middle bands sufficiently small and \(\eta,\mu\) small compared with the radial drift off them. The previous proof requires these inequalities and the quadratic jet, not an exactly quadratic or piecewise defined reference. At \(x=0\) the phase map is rotation; at the fixed base point \(x_1=1/4\), \(a=1,b=0\), so it has two nondegenerate fixed points when \(0<\nu<\delta/(2\pi)\). After reference parameters are fixed, take the full coupled perturbations small in the analytic local tube and smooth global norms as in that proof. All coordinates can be perturbed. The analytic periodic choice above also gives an ordinary open neighborhood of reference families in finite Fourier-coefficient spaces with arbitrary small perturbations of all three map outputs; no invariance or symmetry equation is imposed on the coefficients.

The first useful estimate is independent of any randomization. At a constant phase \(\theta_0\), the function \(A(x)=a(x)\cos(2\pi\theta_0)-b(x)\sin(2\pi\theta_0)\) has mean zero, mean square \(1/2\), and \(|A|\le2\). For \(|t|\le1/4\), \(\log(1+t)\le t-t^2/4\). Thus

\[
\int_0^1\log D_\theta\Theta_0(x,\theta_0)\,dx\le-\delta^2/8.
\]

This persists on an entire tilted unstable plaque of unit horizontal width, with **uniform \(x\)-density**. For graphs obtained from a horizontal interval under the reference map, the angular slope updates by
\[
s_\theta'=(\partial_x\Theta_0+\partial_\theta\Theta_0\,s_\theta)/m.
\]
Since \(|\partial_x\Theta_0|\le3\delta\) and \(\partial_\theta\Theta_0\le1+2\delta\), slopes on the graphs are at most \(4\delta/(m-2)\). The same bound holds in the limiting reference plaques constructed below: for sufficiently close perturbations the angular-to-height derivative is small, the total slope is uniformly small by the cone estimate, and the displayed angular-slope recurrence with these small additional terms preserves \(4\delta/(m-2)\). Also \(\|\partial_\theta\log D_\theta\Theta_0\|_\infty\le 20\delta\). Replacing \(\theta_0\) by the graph phase costs at most \(80\delta^2/(m-2)\). Take \(m\) large enough that every such full reference plaque has angular log average at most \(-\delta^2/16\).

For the other center direction, at the reference critical or nearby precritical parameters the upper trapping band has \(0\le z\le u\), where \(p'(z)\ge z\) and \(z-\varepsilon p(z)\ge0\). For an invariant measure supported there with Lebesgue \(x\)-projection, invariance gives

\[
\int z\,d\mu_0=\int Z_0\,d\mu_0\ge\varepsilon\int_0^1q_*(x)\,dx=\varepsilon\eta .
\]

Consequently \(\int\log D_z Z_0\,d\mu_0\le-\varepsilon^2\eta\). At reference the invariant center plane really is the \((\theta,z)\) plane, with diagonal derivative, so for an ergodic reference plaque measure both center exponents are bounded above by the negative of \(c=\min(\delta^2/16,\varepsilon^2\eta)>0\).

## Invariant full-plaque measures without assuming a product law

For a small full perturbation on the precritical side, take a horizontal unit interval in the strict upper trapping band. Push forward its normalized horizontal length, keeping its past \(n\) steps at time \(n\), and cut the image at integer values of the expanding lift coordinate. The two incomplete end pieces have initial length \(O(\lambda^{-n})\), for some common cone expansion \(\lambda>1\). A full piece is a graph over one unit of \(x\). As in the [full-feedback proof](20261205-phase-c-harder-ten-goy-full-feedback-entropy-loss.md#global-geometry-with-height-feeding-back-into-the-base), its past graphs contract in horizontal width by at least \(\lambda^{-j}\) after \(j\) backward steps; graph slopes and curvatures are bounded uniformly.

Here the pushed-forward normalized density on each full piece is within \(e^{\pm C\kappa}\) of uniform \(x\)-density, where \(\kappa\) bounds the \(C^2\) departure of the expanding coordinate from the exact lift \(m x\). To see the small constant, the derivative along a forward graph of the logarithm of the one-step horizontal Jacobian is \(O(\kappa)\): all derivatives of \(X-mx\) up to order two are small, the graph slopes and curvatures are bounded, and the horizontal Jacobian stays bounded away from zero. Sum this bound over past subarcs of horizontal lengths at most \(\lambda^{-j}\), and normalize the total mass on the final horizontal interval of length one. In particular the bounds tend to equality at the reference map. This calculation is why the negative angular estimate is not an independence assumption about \(x\) and \(\theta\).

To pass to an invariant lift measure, record past positions as points of the compact one-sided history space, filling entries older than the initial time by the repeated starting point. The shift which appends the next position sends one record to the next. Any weak limit of the Cesàro averages is invariant and supported on consistent full histories with each coordinate in the forward-image intersection of the trapping band. It is a mixture of full graph plaques with the same density bounds. For detail, the complete image pieces are probability mixtures of pairs consisting of a graph of histories over \([0,1]\) and its one-dimensional probability law. Those pairs form a precompact family by coordinatewise Arzelà–Ascoli and compactness of probability laws. Each fixed past coordinate of a limiting plaque is consistent with the next, and along that plaque past distances decrease geometrically by the inverse width bound. The density bounds pass to the limit, and the end pieces have vanishing Cesàro mass. Local subplaques lie on the one-dimensional strong unstable manifolds of the natural extension (backward exponential approach in the uniform expanding cone). Disintegrating in local plaque boxes therefore gives absolute continuity along these unstable manifolds. At reference their horizontal densities are exactly uniform.

Ergodic components still have such full plaques. Backward Birkhoff averages of each continuous function on the history space are constant along almost every such plaque, because the past histories approach each other. A countable dense family of test functions determines the ergodic component, so the component is constant along almost every plaque in the mixture. Disintegrate the mixture by this component; the full plaques and their horizontal density bounds are unchanged. This also applies when taking limits with the maps varying and \(\kappa\to0\): the consistent-history condition is closed under uniform convergence of the maps, and the plaque slope and backward-width estimates are uniform.

## Robustness of center contraction and a physical measure

For all sufficiently small perturbations and parameters on the nearby precritical side, every ergodic component of a full-plaque measure just constructed has negative top center exponent. Otherwise take a sequence of maps tending to reference (with a subsequence of parameters converging in the small parameter box), and components with top center exponent at least \(-c/2\). The dominated center plane for small perturbations exists by the inverse graph transform on planes over the reference center, and is continuous in the map and point. For each fixed \(N\), subadditivity gives

\[
\frac1N\int\log\|DF^N|_{E^c}\|\,d\mu\ \ge\ -c/2
\]

for each of these components. Pass to a weak limit in the full-plaque class. It is an invariant reference measure in the reference trapping band, with uniform full-plaque densities. Every ergodic component of this limit has the reference estimates above, since the same full-plaque disintegration applies to its ergodic decomposition. Hence by the subadditive ergodic theorem the infimum of the displayed averages for the limit is at most \(-c\), a contradiction. The argument allows the sequence to tend to the critical parameter; the reference estimates were uniform up to criticality.

Pick one ergodic lifted component. Its projection has one positive and two negative exponents, and its conditional measures along unstable plaques are equivalent to length. The usual Pesin argument for a local diffeomorphism now gives a physical measure: select a positive-length set of typical points on one projected unstable plaque in a Pesin block with local stable disks of common positive size. Absolute continuity of stable holonomy makes the saturation by those disks a positive-volume set, and points in that saturation shadow the typical orbits asymptotically. This is the stable-manifold/absolute-continuity argument for nonsingular endomorphisms, as developed in [Qian–Xie–Zhu, *Smooth Ergodic Theory for Endomorphisms*, Ch. V](https://doi.org/10.1007/978-3-642-01954-8), and used in the physicality argument of [Cruz–Varandas §4](https://arxiv.org/pdf/1810.02743). It is not an application of their uniformly stable-bundle existence hypotheses: the measure and the negative exponents here were obtained above. Its entropy is positive by the [Qian–Zhu SRB entropy formula for endomorphisms](https://doi.org/10.1090/S0002-9947-01-02792-1). Ergodicity makes almost every measure-orbit dense in its support, by Birkhoff on a countable basis of relatively open support sets. The stable saturation supplies positive-volume initial data genuinely asymptotic to the support, not merely a positive exponent hidden on a repeller.

## The physical support reaches the contact

The support contains the projection of a whole unit-width plaque: disintegration has a positive density on each of almost every full plaque, and the support is closed. The invariant center surface in the physical coordinates is a graph \(x=h(\theta,z)\) close to zero. Under positive iteration the plaque's lift stretches horizontally until it crosses that surface (use a subarc crossing from an integer minus \(1/4\) to that integer plus \(1/4\)). Its images remain in the support. Thus the support meets the center surface even for genuine height-to-base feedback.

Let \(d=\mu_c-\mu>0\). On the center surface the normalized fold drift forces any point in the upper strip into \(0\le w\le B\sqrt d\) for a fixed sufficiently large \(B\): above that range the drift is uniformly negative for the fixed \(d\), and the range is invariant by the uniform inward inequalities. The angular motion need not be independent of height. The forward-invariant physical support therefore contains a point of the center surface in this shrinking band. For any sequence \(d\downarrow0\), the Hausdorff cluster sets of its compact nonempty forward-invariant intersections with that band lie on the critical circle and are forward invariant under its irrational rotation. Minimality makes each such cluster set the whole circle. Thus actual physical chaotic supports accumulate on the aperiodic basin contact, irrespective of which of the above ergodic components is used at each parameter. Limit points of the rest of these supports stay in the critical upper maximal set by trapping. That set has no other basin-boundary contact, by the exact barrier inequality of the full-feedback proof.

After the crisis, the almost-sure escape proved there applies to the entire physical band under the same fully coupled perturbations, so no upper component has a physical basin surviving the transition. The positive-entropy physical component condition has been established for the precritical side. This closes the earlier distinction between positive entropy of a trapping set alone and observable chaotic wandering in a component which actually meets the contact. No independent verification; the mathematical witness is separate from the published source and earlier-resolution audit.
