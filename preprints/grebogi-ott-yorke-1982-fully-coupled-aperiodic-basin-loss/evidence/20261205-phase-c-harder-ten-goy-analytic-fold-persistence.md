# Aperiodic basin loss persists for analytic, non-Möbius critical fibers

December 5, 2026 Pacific. Solo hand proof for the [admitted Grebogi–Ott–Yorke conjecture](20261205-ten-distinct-papers-goy-1982-admission.md). This removes the Möbius restriction from the [spectral-fiber construction](20261205-phase-c-harder-ten-goy-spectral-contact-fiber.md). At the distinguished fiber, both the analytic height germ and the phase diffeomorphism can be perturbed, with a height parameter and an angular parameter available. The proof below obtains the neutral invariant curve by solving two coupled cohomology equations, then checks the upper chaotic set and loss of its open basin. The expanding base remains independent of phase and height, and the phase map remains independent of height. Thus the result is a persistence theorem inside a triangular class, not a scored disproof in the space of unrestricted families.

## Local analytic fold at a prescribed rotation

Fix an irrational \(\alpha\) with \(|e^{2\pi i k\alpha}-1|\ge\gamma |k|^{-\tau}\) for \(k\ne0\), and put \(T\theta=\theta+\alpha\). Write \(u^+=u\circ T\). Let \(F(\theta,z,\mu)\) be a real analytic periodic height germ sufficiently close to \(z-\varepsilon z^2-\varepsilon\mu\) on a fixed complex strip in \(\theta\) times disks in \(z,\mu\) around zero, with fixed \(\varepsilon>0\). There are a real \(\mu_c\) and real analytic functions \(g,h\), small on a smaller strip, satisfying

\[
F(\theta,g(\theta),\mu_c)=g^+,\qquad
F_z(\theta,g(\theta),\mu_c)\,e^{h(\theta)}=e^{h^+},\qquad
\langle h\rangle=0.
\tag{1}
\]

Here the strip width in the conclusion may be chosen fixed and positive as the perturbation tends to zero. This is the fixed-internal-frequency form of a local quasiperiodic fold. The [Broer–Huitema–Takens–Braaksma unfolding theory](https://doi.org/10.1090/memo/0421) supplies wider background; the following proof is for the exact equations used here.

**Hand Newton step.** At an approximate solution write \(S=e^h\), \(r=F(\theta,g,\mu)-g^+\), and \(d=\log F_z(\theta,g,\mu)+h-h^+\). All logarithms are analytic near 1 on the reduced coordinate disks. In the following coefficients the derivatives are evaluated at \((\theta,g(\theta),\mu)\):

\[
A=F_\mu/S^+,\qquad B=SF_{zz}/F_z,\qquad C=F_{z\mu}/F_z .
\]

For corrections \((\Delta g,\Delta h,\Delta\mu)=(S\xi,\eta,M)\), solve

\[
\xi-\xi^++AM=-r/S^+,\qquad
\eta-\eta^++B\xi+CM=-d .
\tag{2}
\]

The first equation omits just the term \((e^d-1)\xi\). Choose \(M=-\langle r/S^+\rangle/\langle A\rangle\), and solve the first equation with zero-mean part \(\xi_0\). Next choose the additive constant in \(\xi=\xi_0+c\) to make the second right-hand side after moving \(B\xi+CM\) mean-zero; this is possible because \(\langle B\rangle\ne0\). Solve for mean-zero \(\eta\). The denominators \(\langle A\rangle,\langle B\rangle\) stay bounded away from zero near the reference values \(-\varepsilon,-2\varepsilon\).

For a mean-zero analytic datum on a strip of width \(r_0\), Fourier division for \(I-T\) loses at most \(C\sigma^{-(\tau+1)}\) in supremum norm on width \(r_0-\sigma\). Indeed the coefficient of \(k\) is divided by \(1-e^{2\pi i k\alpha}\) and the bound follows by summing \(|k|^\tau e^{-2\pi|k|\sigma}\). If the two residuals have norms at most \(e\), equations (2) use two such losses; the full correction on width \(r_0-2\sigma\) is bounded by \(C\sigma^{-2(\tau+1)}e\). The new first residual consists of \(S^+(e^d-1)\xi\) and a quadratic Taylor remainder. The second residual is quadratic because its derivative in (2) is exact. Both are bounded by \(C\sigma^{-4(\tau+1)}e^2\) on the reduced strip using uniform holomorphic derivative bounds in \(z,\mu\). Keeping slightly smaller coordinate disks leaves those bounds uniform through the iteration. No \(\theta\)-derivative of a correction is needed in this step.

**Convergence.** Use \(\sigma_j\) proportional to \(2^{-j}\) with \(2\sum_j\sigma_j\) smaller than half the available strip. The estimates have the form \(e_{j+1}\le K2^{pj}e_j^2\) for fixed \(K,p\). If \(e_0\) is small enough, induction gives \(e_j\le c\,2^{-pj}\rho^{2^j}\) with \(0<\rho<1\), by choosing \(Kc\le 2^{-p}\). The corrections are summable and arbitrarily small when the initial germ is close to reference. Starting at \(g=h=\mu=0\) supplies the small initial residual. All corrections are real on the real circle by Fourier conjugation symmetry, and \(\langle h\rangle=0\) is preserved. Taking limits proves (1). Cauchy estimates on a slightly smaller strip give small \(C^3\) norms of \(g,h\), used below.

## Normalization and local escape do not need a Möbius map

Use \(w=(z-g(\theta))/S(\theta)\) on the fixed base fiber, \(S=e^h\). At the critical value its height update \(L_{0,\theta}\) has \(L_{0,\theta}(0)=0\), \(L_{0,\theta}'(0)=1\), and \(L_{0,\theta}''(w)\) uniformly negative in the local height band. These are (1) and strict concavity, not an exact rational formula. Write \(d=\mu_c-\mu\), increasing toward the precritical branch. Uniformly there, for \(d\ge0\) small, one has

\[
m d-K w^2\le L_{d,\theta}(w)-w\le M_1 d-k w^2
\]

for constants \(m,M_1,k,K>0\). This follows from the bounds on \(-F_\mu\) and on the critical curvature. Thus for small \(d>0\) there are constants \(0<A_0<B_0\) such that the drift is positive at \(w=\pm A_0\sqrt d\) and negative at \(w=\pm B_0\sqrt d\). The negative band \([-B_0\sqrt d,-A_0\sqrt d]\) is inward for the inverse maps, which contract there, so it carries a continuous repelling invariant graph.

For points just below that graph, the forward gap grows until the lower physical band is reached. For a point above the graph and still negative, at least half the segment from the graph to the point lies below \(-A_0\sqrt d/2\), where the derivative exceeds \(1+c\sqrt d\) for small \(d\). On the rest it is at least \(1-O(d)\), so the gap still grows by a fixed factor \(>1\) for that parameter until the point reaches nonnegative \(w\). These bounds follow from negative curvature and the \(O(d)\) change of the derivative at zero. Hence the negative invariant graph is a genuine basin boundary in the embedded model below, and it approaches the neutral curve as \(d\downarrow0\).

For \(\mu>\mu_c\), the normalized height map on the distinguished fiber decreases \(w\) by at least \(m(\mu-\mu_c)\) throughout the local physical band: the critical map is at most its tangent \(w\), and the parameter derivative is negative. This uniform inequality is what is needed for escape even when neither the original map nor its normalized form is Möbius.

## Embed the local fold into the chaotic basin loss

Keep the geometry of the [previous pinned-fiber construction](20261205-phase-c-harder-ten-goy-pinned-fiber-crisis.md) but now allow a small smooth perturbation of the height map itself:

\[
(x,z,\theta)\longmapsto (Dx,\ f_{\mu,x,\theta}(z),\ H_x(\theta)).
\]

Here \(D\) is a smooth expanding covering close to tripling, recentered at its fixed point \(0\), with \(D'>m_D>1\). The angular maps \(H_x\) are smooth orientation-preserving diffeomorphisms with \(H_0=T\), and are **not** required to be constant in \(x\) anywhere near zero. At the other fixed base point \(x_1\) near \(1/2\), require the same robust angular fixed-point condition as before. On the compact real domain the reference height family is \(z-\varepsilon p_0(z)+\varepsilon[q_*(x)-\mu]\chi(z)\), with \(p_0(z)=z^2\) in \(|z|\le1/4\), \(p_0(z)=(1+z)z^2\) outside \(|z|\ge1/2\), a smooth sign-preserving interpolation, and small \(q_*(x)=\eta(1-\cos2\pi x)\). Actual height families are sufficiently \(C^3\)-close there and have the above small analytic germ at \(x=0\). These are open smallness conditions in the indicated class. The original compact trapping and drift inequalities persist: trajectories entering \(z\le-1/4\) eventually reach a strict low trapping band near \(-1\); all trajectories enter \(z\le1/4\) in uniformly bounded time. Neither assertion requires the perturbed map to fix \(-1\) exactly.

**The moving barrier.** Let \(U=(-r,r)\) be a small base arc around zero with no wrap in the local lift of \(D\), and choose \(\psi\) supported there and equal to \(x\) near zero. Put \(\Lambda=D'(0)\) and

\[
\begin{aligned}
B(x,\theta)&=g(\theta)+b(x,\theta),&
b(x,\theta)&=S(\theta)\psi(x)l(\theta),\\
J(\theta)&=\frac{\partial_x f_{\mu_c,0,\theta}(g(\theta))-
          g'(\theta+\alpha)\,\partial_x H_x(\theta)|_{x=0}}{S(\theta+\alpha)},&
l(\theta)&=\sum_{j\ge1}\Lambda^{-j}J(\theta-j\alpha).
\end{aligned}
\]

The derivative term involving \(H_x\) is needed when it is not constant near zero. In the \(C^3\)-small regime \(l\) is small in \(C^2\), and \(l-\Lambda l^++J=0\). For the residual

\[
R(x,\theta)=f_{\mu_c,x,\theta}(B(x,\theta))-B(Dx,H_x(\theta)),
\]

both \(R(0,\theta)\) and \(\partial_xR(0,\theta)\) vanish, by (1) and the equation for \(l\). The residual is close in \(C^2\) in \(x\), uniformly in \(\theta\), to \(\varepsilon q_*(x)\). Taylor at the fixed base point therefore gives \(R(x,\theta)\ge c\,\operatorname{dist}(x,0)^2\), with \(c>0\), and it vanishes only at zero. In \(w=(z-B(x,\theta))/S(\theta)\), the upper strip \([0,u]\), say \(u=1/8\), is forward invariant for \(\mu\le\mu_c\) close enough. Its top inequality is strict by comparison with the reference, taking \(2\eta\) small relative to \(u^2\); the lower inequality is strict for \(\mu<\mu_c\) by monotonicity in the parameter.

**Widths remain uniformly small even near the fold.** Denote the normalized height update by \(L_{x,\theta,\mu}(w)\). Its second derivative is at most \(-2c_0<0\) throughout the upper strip. With \(d=\mu_c-\mu\ge0\) in the precritical range, its derivative at zero is at most \(1+\eta_0\operatorname{dist}(x,0)+C_\mu d\) inside \(U\), and at most \(1+\eta_1+C_\mu d\) outside \(U\). Here \(\eta_0,\eta_1,C_\mu\) can all be made arbitrarily small by taking the original perturbation small: at reference the derivative at zero is 1 independent of \(x,\theta,\mu\), at the actual critical fixed fiber it is exactly 1 by (1), and the normalized mixed height–parameter derivative is small. The lower endpoint of an image interval is at least \(c_d d\) for a uniform \(c_d>0\), and at least \(c_d d+c_U\) with \(c_U>0\) if its preceding base point was outside \(U\), since the drift at \(w=0\) is bounded below by the parameter increment plus \(R/S(H_x\theta)\). Choose \(C_\mu<c_0c_d\) to absorb the parameter term after the first step.

For a width \(\ell_j\), concavity thus gives \(\ell_{j+1}\le(\beta_j-c_0\ell_j)\ell_j\), with \(\beta_j\) of the form \(1+\eta_0\operatorname{dist}(x_j,0)\) inside \(U\) or \(1+\eta_1\) outside \(U\), minus \(2c_0 c_U\) if the previous step was outside \(U\) (take a smaller \(c_U\) if needed for positivity). The first step can contribute one uniform factor. During a consecutive run in \(U\), the sum of the distances to zero is bounded by \(r/(1-1/m_D)\), by expansion while the lift stays in the arc. Make the gain of one run plus one outside step less than the decrement \(2c_0c_U\). As in the prior proof, counting runs and outside steps bounds every consecutive product of \(\beta_j\)'s by a uniform constant. The reciprocal inequality for \(\ell_{j+1}\) now gives a width bound \(O(1/n)\), uniform up to the critical parameter. This check matters: a naive upper derivative \(1+O(d)\) at every near-fixed step is insufficient for long histories.

As before, each past base history and current angle determines a unique limiting height in the strip: reconstruct past angles by inverse circle diffeomorphisms and use the uniform width bound. This gives the upper compact set as a continuous factor of the angular extension of the natural extension of \(D\), and gives Hausdorff convergence of the subcritical upper attractors. The angular extension is transitive by the long visits along the inverse branch of zero: \(H_x\) is \(O(|x|)\)-close in \(C^1\) to the irrational rotation along that branch, so the compositions differ from an iterated rotation by uniformly convergent exit changes, as shown in the pinned-fiber proof. The factor has a dense orbit and positive entropy from \(D\), and strict trapping gives an open basin before the transition. For \(x=x_1\) and a fixed angle of \(H_{x_1}\), the inward interval map has a fixed height. This gives a fixed point in the upper set, again excluding any global irrational-rotation forcing factor.

**Actual contact and loss.** At \(\mu=\mu_c\), exactly \(x=0\) can map the lower edge of the upper strip to itself, since \(R\) vanishes only there; its points \(z=g(\theta)\) constitute the contact circle. Just above it lies the high basin, and on \(x=0\) just below it the normalized concave map \(L_{0,\theta}(w)\le w-kw^2\) moves away downward until it reaches the low band. Every other point of the upper limit set is inside the basin, because it is strictly inside the strip. The repelling negative graphs described above supply converging precritical basin boundaries over \(x=0\). The contact circle itself has irrational dynamics and cannot contain or approach a periodic orbit: the base of such an orbit would have to be \(0\).

After the critical parameter the fixed-fiber normalized height decreases by a uniform positive amount throughout the local physical band. By continuity, the same strict decrease with half the bound holds uniformly on a small arc of \(x\)'s around zero, in the coordinate \((z-g(\theta))/S(\theta)\). A sufficiently long stay in that arc moves every height that has reached \(z\le1/4\) into the low band. Such stays occur in an open inverse subarc of any prescribed finite length, and base points eventually reaching it are dense by exactness of the expanding covering. They can enter after the uniform upper-band entry time. Hence the low basin is dense and no separated high attractor retains an open basin.

## Optional angular parameter instead of assuming the rotation on the fixed fiber

One can also start with \(H_{0,\nu}\) analytic and close to \(\theta\mapsto\theta+\nu\), independently of the height parameter, without requiring it to be exactly a rotation. With angular parameter \(\nu\), the same small-divisor step fixes the prescribed Diophantine frequency. Seek a lift \(\Theta=\mathrm{id}+v\) and \(\nu\) such that \(H_{0,\nu}\circ\Theta=\Theta^+\). If the residual is \(r_\theta\), use corrections \(\Delta\Theta=\Theta'\xi\) and \(M_\theta=\Delta\nu\), and solve

\[
\xi-\xi^++\frac{\partial_\nu H_{0,\nu}(\Theta)}{(\Theta')^+}\,M_\theta
=-\frac{r_\theta}{(\Theta')^+}.
\]

The coefficient of \(M_\theta\) has mean near 1, so the same mean and Fourier solution applies. The omitted linear term is \(r_\theta'\xi\), by differentiating the defining residual. Cauchy on a reduced strip bounds it quadratically with one extra strip loss; the other Taylor remainders are quadratic. The preceding convergence argument applies with a larger fixed loss exponent and one additional Cauchy loss for controlling \(\Theta'\). Starting at \((\Theta,\nu)=(\mathrm{id},\alpha)\) gives a real analytic circle conjugacy close to identity. Conjugate the common angular coordinate by it, then apply (1) and the global barrier proof. This adds robustness to the critical fiber's phase map under an adjustable frequency parameter; it does not assert that an irrational frequency persists when that parameter is held fixed.

**Scope and decision.** This permits arbitrary small analytic perturbations of the critical height germ, including angular forcing and nonlinear terms not of Möbius type. It permits nonconstant \(H_x\) arbitrarily close to the distinguished base point and an angular parameter to restore the desired internal rotation. The globally independent expanding base and absence of height-to-phase feedback are still structural assumptions. Earlier [externally forced boundary-crisis work](https://doi.org/10.1016/S0167-2789(00)00031-2) and [local nonautonomous folds](https://doi.org/10.1142/S0218127411029124) are independent context, not claims of priority for the local fold or the assembled global construction. The overall goal is still unscored on this paper. Reopen on a way to remove the triangular assumptions, or a sourced interpretation of “exceptional” that the proven persistence already tests. Hand checked; no formal or independent verification.
