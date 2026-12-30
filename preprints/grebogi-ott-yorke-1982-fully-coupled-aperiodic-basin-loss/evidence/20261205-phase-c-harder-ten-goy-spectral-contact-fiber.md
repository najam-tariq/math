# An aperiodic crisis with angle-dependent forcing on the contact fiber

December 5, 2026 Pacific. Solo construction for the [admitted Grebogi–Ott–Yorke claim](20261205-ten-distinct-papers-goy-1982-admission.md), extending the [pinned-fiber example](20261205-phase-c-harder-ten-goy-pinned-fiber-crisis.md). In the new model the height on the distinguished fiber is genuinely driven by the internal angle: there is **no** requirement that \(q(0,\theta)\) be constant or a prescribed coboundary. The upper chaotic attractor still has a fixed point elsewhere, so no irrational rotation drives the whole attractor. Small angle-dependent forcing moves the contact to a nonconstant invariant curve found from a spectral endpoint. This is a persistence theorem in a specified family; it is unscored against the unrestricted reading of the original conjecture.

## A spectral graph at the distinguished fiber

Keep \(x\in\mathbb T\) with an expanding degree-three covering \(D\) close to tripling and recentered at its nearby fixed point \(x=0\). Let \(H_x\) be smooth orientation-preserving circle diffeomorphisms with \(H_x(\theta)=\theta+\alpha\) in a neighborhood of \(x=0\), where \(\alpha\) is Diophantine. At the other fixed base point \(x_1\) near \(1/2\), take \(H_{x_1}\) to have a fixed point, as in the earlier proof. The height \(y\in[-2,2]\) evolves by the same cutoff structure,

\[
F_\mu(x,y,\theta)=(Dx,f_{\mu,x,\theta}(y),H_x(\theta)),\qquad
f_{\mu,x,\theta}(y)=y-\varepsilon p(y)+\varepsilon(q(x,\theta)-\mu)\chi(y).
\]

Here \(p(y)=y^2/(1+\varepsilon y)\) for \(|y|\le1/4\), and equals \((1+y)y^2\) for \(|y|\ge1/2\), with a smooth interpolation in between, \(0<\varepsilon\) fixed small. The cutoff \(\chi\) is 1 in the first region and 0 in the second. Interpolate \(p\) by a convex combination where both formulas are positive, so the lower and upper global drift estimates of the prior proof continue to hold for sufficiently small \(|q-\mu|\). In particular all maps are increasing, all orbits enter \(y\le1/4\) in a uniformly bounded time, and \(y\le-1/4\) is trapped and converges in distance to \(y=-1\). The smooth potential \(q(x,\theta)\) ranges over a small \(C^s\) neighborhood of \(q_*(x)=\eta(1-\cos 2\pi x)\), with \(\eta>0\) small and \(s>6\tau+2\) for the Diophantine exponent \(\tau>1\). No restriction is placed on the angular profile at \(x=0\).

For the spectral input use [Liang–Wang–Zhou–Zhou, Theorem 5.1 and its proof, pp. 1227–1228](https://ems.press/content/serial-article-files/48277#page=49). For fixed Diophantine constants and real sufficiently small \(V\in C^s(\mathbb T)\), their theorem provides a positive quasiperiodic solution at the **top** spectral endpoint \(E_*\) of the discrete operator \(\Delta+V\), with \(\Delta u(n)=u(n+1)+u(n-1)-2u(n)\). The proof uses a continuous conjugacy tending uniformly to identity as \(\|V\|_{C^s}\to0\), reducing the cocycle to a constant parabolic matrix. The transfer matrix \(\left(\begin{smallmatrix}2+E_*-V(\theta)&-1\\1&0\end{smallmatrix}\right)\) tends to \(\left(\begin{smallmatrix}2&-1\\1&0\end{smallmatrix}\right)\); indeed \(\inf V\le E_*\le\sup V\), by the quadratic form and a long almost-constant test vector. The parabolic fixed eigendirection therefore tends to \((1,1)\), and applying the close conjugacy gives a positive continuous profile \(P(\theta)\) normalized to converge uniformly to 1. The transfer relation, or density of the irrational orbit, gives

\[
P(\theta+\alpha)+P(\theta-\alpha)=(2+E_*-V(\theta))P(\theta).
\tag{1}
\]

Use \(V(\theta)=-\varepsilon^2 q(0,\theta)\) and set \(\mu_c=-E_*/\varepsilon^2\). Define

\[
a(\theta)=P(\theta)/P(\theta-\alpha),\qquad
g(\theta)=\frac{a(\theta)-1}{\varepsilon},\qquad
s(\theta)=P(\theta-\alpha)^{-2},\qquad
k(\theta)=\frac{\varepsilon s(\theta)}{a(\theta)}.
\]

Then \(g\to0,\ s\to1\) uniformly as the potential perturbation shrinks, and \(k\) is bounded above and away from zero. In the coordinate \(Z=1+\varepsilon y\) the local fiber map at \(x=0,\mu=\mu_c\) is \(Z'=2+E_*-V(\theta)-1/Z\). By (1) its invariant graph is \(Z=a(\theta)\). The change \(y=g(\theta)+s(\theta)w\) gives the **exact** local critical map on that fiber

\[
w'=\frac{w}{1+k(\theta)w}.
\tag{2}
\]

Indeed the change in the reciprocal \(1/Z\) from \(Z=a\) to \(Z=a+\varepsilon s w\) is \(\varepsilon s w/[a(a+\varepsilon s w)]\), and \(s(\theta)/a(\theta)^2=s(\theta+\alpha)\). Thus no smoothness of \(P\) in \(\theta\) is needed to normalize the neutral direction. The graph is used in the proof, not inserted as a coefficient of the smooth physical map. If \(q(0,\theta)\) is nonconstant, the contact graph \(g\) is not constant: a constant ratio \(a\) in (1) would give \(2+E_*-V(\theta)=a+a^{-1}\) for every \(\theta\).

## Pin the global lower barrier to the spectral graph

Let \(U=(-r,r)\) be a small arc in the region of \(H_x=R_\alpha\), chosen so the lift of \(D\) does not wrap over it. Write \(\Lambda=D'(0)>1\) and choose a smooth cutoff coordinate \(\psi\) supported in \(U\) and equal to \(x\) locally. Define

\[
b(x,\theta)=s(\theta)\psi(x)l(\theta),\qquad
l(\theta)=\varepsilon\sum_{j\ge1}\Lambda^{-j}
\frac{\partial_x q(0,\theta-j\alpha)}{s(\theta-(j-1)\alpha)},\qquad
B(x,\theta)=g(\theta)+b(x,\theta).
\]

The series solves \(l(\theta)-\Lambda l(\theta+\alpha)+\varepsilon q_x(0,\theta)/s(\theta+\alpha)=0\). The barrier residual is

\[
R(x,\theta)=f_{\mu_c,x,\theta}(B(x,\theta))-B(Dx,H_x\theta).
\]

At \(x=0\) it vanishes by (2); its \(x\)-derivative vanishes by the equation for \(l\) and the identity \(f_y(\mu_c,0,\theta,g)=s(\theta+\alpha)/s(\theta)\). The terms involving \(g\) and \(s\) do **not** need an angular derivative: \(H_x\) is exactly \(R_\alpha\) near the distinguished fiber. Relative to the reference residual \(\varepsilon q_*(x)\), the new residual tends uniformly to it everywhere and in \(C^2\) in \(x\) near zero, uniformly in \(\theta\). Here \(g\to0\), \(l\to0\), \(\mu_c\to0\), and the derivatives involving the second argument \(H_x\theta\) are absent on \(U\). Thus Taylor at zero and the positive lower bound away from zero give \(R(x,\theta)\ge c\,\operatorname{dist}(x,0)^2\), for some \(c>0\). It vanishes only on the fixed base fiber. This is open in \(q\) in the stated norm, including at the critical angular profile.

Use \(w=(y-B(x,\theta))/s(\theta)\) globally. For \(\mu\le\mu_c\) close enough, \(0\le w\le u\) (one may use \(u=1/8\)) is forward invariant and strictly inward at \(u\); the lower edge is strictly inward when \(\mu<\mu_c\). Indeed its next value is \([R+\varepsilon(\mu_c-\mu)]/s(H_x\theta)\ge0\), and the upper-edge strict estimate of the reference model persists uniformly. At reference take \(\eta\) sufficiently small that \(2\eta< u^2/[4(1+\varepsilon u)]\). All height evaluations in the strip lie in the cutoff-flat region.

For completeness, the width bound needed for the upper attractor survives the rescaling. On the normalized strip the second fiber derivative is uniformly at most \(-2c_0<0\), by the formula for the Möbius map and the positive bounded scale factors. At \(w=0\), the first derivative is at most \(1+C|b(x,\theta)|\) inside \(U\), because \(H_x=R_\alpha\) and the zero-offset derivative would be exactly 1; outside \(U\) it is at most \(1+\xi\), with \(\xi\to0\) since \(s\to1\) and \(b=0\) there. Each preceding step outside \(U\) gives a lower endpoint bounded below by \(r_0>0\), uniformly for the perturbed strip, from the strictly positive residual there. Thus a width \(\ell_j\) obeys

\[
\ell_{j+1}\le(\beta_j-c_0\ell_j)\ell_j,\qquad
\beta_j=1+C|b(x_j,\theta_j)|+\xi\,\mathbf1_{\{x_j\notin U\}}
-2c_0r_0\mathbf1_{\{x_{j-1}\notin U\}} .
\]

Along each consecutive run inside \(U\), expansion bounds \(\sum |b(x_j,\theta_j)|\) by a constant times \(\|l\|_\infty\): \(|b|\le C'\|l\|_\infty|x_j|\), and the sum of \(|x_j|\) has the geometric bound from the earlier proof. Make this contribution plus \(\xi\) smaller than \(2c_0r_0\). The numbers of outside steps counted by the two indicators differ by at most one on any interval, and the number of inside runs is at most one plus the preceding-outside count. Hence all consecutive products of \(\beta_j\) are uniformly bounded, by taking logarithms and using \(\log(1+t)\le t\). The \(\beta_j\) are positive and uniformly bounded (one can reduce \(r_0\) to ensure positivity). Iterating the reciprocal inequality as in the prior proof gives \(\ell_n=O(1/n)\), uniformly in the history and the subcritical-to-critical parameter interval.

The upper limit set is now again a continuous factor of the angular extension of the natural extension of \(D\): a past history of \(x\) plus current angle determines all past angles by the invertibility of \(H_x\); the forward images of the corresponding height intervals have a unique limit by the width bound. This yields transitivity by the same long visit to the \(x=0\) inverse branch and irrational rotation, and positive entropy since it projects onto \(D\). The upper sets converge in Hausdorff distance to the critical upper set, by uniform width shrinkage and continuity of finite iterates. The upper set contains a fixed point over \(x_1\) and a fixed angle of \(H_{x_1}\): at that fixed base and angle the two strict inward inequalities give a radial fixed point by the intermediate value theorem. Thus the entire upper set has no continuous factor onto an irrational external rotation.

## Contact, approach, and escape

At \(\mu=\mu_c\) the only way a point of the upper strip can reach its lower edge is from that edge at \(x=0\), since \(R\) is strictly positive away from there and fibers are increasing. All angles occur over \(x=0\) on \(y=g(\theta)\), by following that graph backwards on the fixed fiber. Thus the upper set meets the lower barrier in precisely this circle. Every other upper point is in the open high basin, since its height is strictly between the two strip edges. At the circle, nearby upper-side heights converge in distance to the upper invariant set. On the lower side over \(x=0\), (2) strictly decreases negative \(w\), with a decrease bounded away from zero once an initial negative \(w\) is fixed, for as long as the physical orbit is in \([-1/4,1/4]\). The orbit reaches \(y<-1/4\), hence the low band. The circle is consequently a basin boundary contact. Its dynamics are \(R_\alpha\), and none of its trajectories approach a periodic orbit because such an orbit would have to project to the same fixed base point.

The precritical boundary really approaches the circle. Let \(d=\mu_c-\mu>0\). Over \(x=0\) the normalized radial map is

\[
w'\,=\,\frac{w}{1+k(\theta)w}+d\,c(\theta),\qquad
c(\theta)=\varepsilon/s(\theta+\alpha)>0.
\]

There are constants \(0<A_0<B_0\) such that the drift \(d c(\theta)-k(\theta)w^2/(1+k(\theta)w)\) is positive at \(|w|=A_0\sqrt d\) and negative at \(|w|=B_0\sqrt d\), uniformly for small \(d\), by the positive upper and lower bounds on \(k,c\). The negative interval \([-B_0\sqrt d,-A_0\sqrt d]\) is preserved by the backward fiber maps, which strictly contract there uniformly for fixed \(d>0\); this gives a continuous negative invariant graph by interval widths. Its forward basin boundary property follows by comparison: for a point below the graph, the radial difference from the graph strictly expands until the orbit leaves below the local physical band. For a point above the graph and still negative, the mean radial derivative between the point and the graph is bounded below by \(1+c_2\sqrt d\) for some \(c_2>0\): on at least half the interval the coordinate is at most \(-A_0\sqrt d/2\), and the remaining derivative is at least 1. So the gap grows until it reaches positive \(w\), in the upper trapping strip. The negative graphs converge to the contact graph as \(d\downarrow0\). This supplies approach from actual basin boundaries.

Finally let \(\mu-\mu_c=d>0\) and choose an arc at \(x=0\) so small that \(H_x=R_\alpha\) and \(|q(x,\theta)-q(0,\theta)|<d/2\) uniformly in \(\theta\). While \(x\) stays in the arc and \(|y|\le1/4\), use \(w=(y-g(\theta))/s(\theta)\) without the \(b\) shift. Its update is (2) minus at least \(\varepsilon d/(2\sup s)\). Since \(w/(1+k w)-w\le0\) throughout this bounded physical band, a sufficiently long stay in the arc sends every upper orbit that has entered the physical band into \(y<-1/4\). There are points of an open subarc that stay for the required finite time (take a deep inverse branch at the fixed point), and the base points eventually hitting it arbitrarily late are dense by exactness. Thus the low basin is dense and no remaining high attractor has an open basin. This is abrupt basin loss to the separate low band, not a gradual shrinkage of the upper set into the low one.

**Scope and decision.** The construction is open in the small smooth potential \(q(x,\theta)\) with **arbitrary** small \(q(0,\theta)\) forcing, and works for a positive-measure set of angles in the displayed angular parameter interval by fixing sufficiently small Diophantine constants. It removes the constant-height and constant-profile restrictions on the contact fiber; the spectral graph is selected from the equation rather than imposed. The angular update still equals the rotation near that fiber, the base is triangular, and the local radial map has the Möbius form. We did not prove an open set of unrestricted maps with a persistent nonperiodic crisis or interpret “exceptional” beyond the source. [Osinga–Feudel](https://doi.org/10.1016/S0167-2789(00)00031-2) already studied externally forced Hénon crises, and [Nguyen–Doan–Jäger–Siegmund](https://doi.org/10.1142/S0218127411029124) establish local nonautonomous folds, including outcomes with nonsmooth critical graphs. Neither is used as a claim of novelty or to assume the global escaping basin result. Do not score this result; an unrestricted reopening requires robustness to non-Möbius changes of the critical fiber or feedback into the expanding base. Hand checked only.
