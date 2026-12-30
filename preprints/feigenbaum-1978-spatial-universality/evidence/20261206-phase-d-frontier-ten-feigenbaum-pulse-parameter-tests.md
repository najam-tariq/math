# Parameter-order tests for the regular-tip Feigenbaum construction

December 6 Pacific. Solo hand tests toward the [earliest-infinite-kneading criterion](20261206-phase-d-frontier-ten-feigenbaum-earliest-kneading-and-finite-slopes.md) for the [pulse construction](20261206-phase-d-frontier-ten-feigenbaum-anchored-multiplicative-cascade.md). Bounding a perturbed map between two quadratic maps does not bound its kneading between theirs: a one-sided perturbation near the critical value advances the corresponding superstable root at **every** harmonic period. A signed phase calculation determines when a pulse advances or delays a root and shows why a common pulse direction does not by itself exclude earlier crossings. A separate quantitative height choice leaves all original-parameter dynamics below the quadratic root of order \(1.02m\) unchanged by a new depth-\(m\) block. It does not control the remaining transition intervals.

## A quadratic envelope can give the wrong kneading bound at every order

Let \(q_\lambda(y)=4\lambda y(1-y)\), \(c=1/2\). Fix \(n\ge1\), \(M=2^n\), and let \(t\) be its quadratic-family superstable parameter. Write \(x_j=q_t^j(c)\). The \(M\) cycle points are distinct, and \(x_1=t>c\). Take a nonnegative smooth bump \(\chi\) supported in a small interval around \(x_1\) which misses all the other points of this finite cycle, with \(\chi(x_1)>0\). Consider the actual multiplicative family
\[
 g_{\lambda,\tau}(y)=\lambda(4y(1-y)-\tau\chi(y)).
\]
Near the critical point it is the exact quadratic. For all sufficiently small \(\tau\ge0\) it has the same monotone branches, is strictly concave, and has negative Schwarzian off the critical point: these properties persist by \(C^3\) smallness on the fixed compact support, and elsewhere it is the quadratic.

Let \(A=\partial_\lambda q_\lambda^M(c)|_t\) and \(D=(q_t^{M-1})'(x_1)\); \(D\ne0\). Quadratic positive transversality gives \(A/D>0\), see [Levin–Shen–van Strien, introduction and quadratic case](https://arxiv.org/pdf/1902.06732#page=2). To transfer their \(z^2+\gamma\) normalization, if \(r=4\lambda\) use \(z=r(1/2-y)\) and \(\gamma=r(2-r)/4\); both the coordinate factor in the differentiated critical relation and \(\gamma'(\lambda)\) are negative at \(t>1/2\). The normal denominator is unchanged by affine conjugacy.

At \((\lambda,\tau)=(t,0)\) only the insertion at \(x_1\) contributes to \(\partial_\tau g_{\lambda,\tau}^M(c)\) because the bump misses every other input in the orbit. Its derivative divided by \(D\) equals \(-t\chi(x_1)/q_t'(x_1)>0\). Thus the implicit superstable root \(t(\tau)\) has \(t'(0)<0\). All the signs before the critical return persist by continuity; the root moves **earlier** with the same harmonic word.

For \(\lambda\) strictly between \(t(\tau)\) and \(t\), close enough to both, the two maps \(g_{\lambda,\tau}\) and \(q_\lambda\) have the same first \(M-1\) itinerary letters, and the period-\(M\) sign is on the later side of the harmonic word for \(g_{\lambda,\tau}\) and on the earlier side for \(q_\lambda\). This follows from the two simple crossings with positive normalized derivative. Hence \(K(g_{\lambda,\tau})\succ K(q_\lambda)\). Nevertheless if \(C_\chi=\sup_{0<y<1}\chi(y)/(4y(1-y))\), then
\[
 q_{\lambda-\lambda\tau C_\chi}\le g_{\lambda,\tau}\le q_\lambda
\]
pointwise. This supplies the failed kneading bound for arbitrarily small downward changes, at arbitrary harmonic period, with supports approaching the eventual critical value as \(n\to\infty\). It does not itself put an infinite harmonic parameter below the intended one.

## Sign of a transported pulse at a harmonic cycle

More generally, let \(f_\tau\) be a differentiable path of shapes and \(g_{\lambda,\tau}=\lambda f_\tau\). At a simple harmonic root of period \(M\) with orbit \(x_j=g_{\lambda,\tau}^j(c)\) write \(D=(g_{\lambda,\tau}^{M-1})'(x_1)\). Differentiating the orbit with fixed \(\lambda\) and dividing by \(D\) gives
\[
 \frac{\partial_\tau g_{\lambda,\tau}^M(c)}{D}
 =\lambda\sum_{k=0}^{M-1}
  \frac{\partial_\tau f_\tau(x_k)}{(g_{\lambda,\tau}^k)'(x_1)}.
 \tag{1}
\]
This identity uses the derivative product on the suffix of the orbit for each insertion and cancels the common total product; the \(k=0\) denominator is one. If the normalized parameter derivative \(\partial_\lambda g_{\lambda,\tau}^M(c)/D\) is positive, a negative sum delays that simple root and a positive sum advances it.

Define \(\epsilon_k=-1\) for even \(v_2(k)\) and \(+1\) for odd \(v_2(k)\), and \(\Pi_k=\prod_{r=1}^k\epsilon_r\), \(\Pi_0=1\). On the finite harmonic orbit, \(\Pi_k\) is the sign of the denominator in (1) for \(k<M\). In a chosen gap \(J_{m,j}=P_{m,j}(J_m)\) of the quadratic seed, \(P_{m,j}(u)=Q^j(d_m u)\), the pulse has \(G=Q\circ P_{m,j}\psi_tP_{m,j}^{-1}\) in old coordinates. Take the flow generator nonnegative, nonzero inside a compact part of the gap. At any affected point the sign of its time derivative is \(-\Pi_j\): the derivative of the transported flow contributes \(P_{m,j}'\), whose first factor \(d_m Q'(d_m u)\) is negative for \(u>0\). The other derivative signs, including \(Q'\) applied after the transported flow, are exactly those of the seed's first \(j\) phases; each band is on its prescribed side of zero. Physical affine normalization does not change this sign.

Consequently if a harmonic periodic orbit hits this gap at time \(k=j+\ell\,2^m<M\), the sign of its contribution in (1) is
\[
 -\Pi_j\,\Pi_k=-\Pi_\ell . \tag{2}
\]
The identity \(\Pi_{j+\ell 2^m}=\Pi_j\Pi_\ell\), \(j<2^m\), follows by collapsing each whole block of length \(2^m\): the nonmultiples of \(2^m\) contribute \((-1)^m\) per block, and the final multiple \(r2^m\) contributes \((-1)^{1_{\{m+v_2(r)\ {\rm even}\}}}\). Their product is \(\epsilon_r\). This is also \(\Pi_\ell=(-1)^{s_2(\ell)}\) by the binary-digit recurrence, where \(s_2\) counts ones. For example, the first pass \(\ell=0\) delays, \(\ell=1\) advances, and \(\ell=3\) delays, under positive normalized parameter derivative.

Equation (2) is conditional on the specified phase match. It does not assume that an orbit of the deformed family actually matches its seed phase labels. Even if it does match, a common positive pulse direction may yield both signs on different revisits; there is no sign conclusion about their weighted sum. In particular a proof controlling only the first visit to each gap is insufficient.

## Protect a larger finite parameter prefix by height alone

In old coordinates the quadratic seed is \(Q(x)=1-\mu_*x^2\); with \(d_e=Q^{2^e}(0)\) the band \(I_{e,1}=Q(I_{e,0})\) has lower end \(1-\mu_*d_e^2\) for large \(e\) (the other central endpoint is smaller in absolute value). Under the physical affine coordinate of the [cascade proof](20261206-phase-d-frontier-ten-feigenbaum-anchored-multiplicative-cascade.md), all supports in that band are above \(\lambda_*-c\mu_*d_e^2\), with \(c=\lambda_*-1/2\). A new block there is therefore invisible to all forward trajectories starting from the critical point at \(\lambda\le\lambda_*-c\mu_*d_e^2\), even if earlier blocks already changed the orbit. The only premise is the unchanged maximum of the shape.

By analytic renormalization convergence \(d_e=O(a^e)\), \(a<2/5\). The quadratic parameter-scaling theorem gives \(\lambda_*-\lambda^{\rm q}_N\asymp\delta^{-N}\), with \(\delta<5\). For bounds see [Dudko–Sutherland, Corollary 6.1](https://link.springer.com/article/10.1007/s00222-020-00949-8) for \(a\), and [Lanford's block estimates](https://people.math.harvard.edu/~knill/history/lanford/papers/LanfordFeigenbaum.pdf#page=4) for \(\delta\). In the latter, if the expanding eigenvalue were \(\ge5\), the block equation would bound it by \(4.669+.148+.560\cdot.756/(5-.719)<5\). The geometric bound on \(d_e\) follows by writing it as the product of scale ratios exponentially converging to \(-a\). Use [Lyubich's universality theorem](https://annals.math.princeton.edu/articles/12509) for the nonzero parameter-scale asymptotic.

Taking \(e=\lceil 9m/10\rceil\) and \(N=\lfloor51m/50\rfloor\) gives \(a^{2e}\delta^N\to0\): the rational comparison reducing \((2/5)^{9/5}5^{51/50}<1\) is \(2^{30}<5^{13}\). Thus for large \(m\) this block makes **no change for any parameter up through** \(\lambda^{\rm q}_{\lfloor51m/50\rfloor}\). At the same time, for a targeted return of length \(2^{m-\ell}\) with fixed \(\ell\), there are still \(2^{m-\ell-e}\to\infty\) phase positions in the block, so the normalized flow-time certificate can remain unchanged. If choosing blocks recursively, increase \(m\) further to respect the earlier pinned cutoff as well. This protects an entire initial parameter interval per new block, not just a finite list of cycle points. It leaves the closer-to-\(\lambda_*\) annulus where different visits and their signs must be controlled.

**Disposition.** The earliest-root lemma is not settled by a quadratic envelope or by a common pulse orientation. The stronger height cutoff gives an exact test range and moves the outstanding comparison to higher orders. A successful next step must give weighted sign or phase avoidance estimates in the remaining near-limit annulus, or another argument excluding earlier infinite harmonic parameters. No priority claim, independent verification, computational search or disproof credit.
