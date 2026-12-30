# Equal-height pairings in a chain of affine-normalized returns

December 6, 2026 Pacific. Hand test for the [provisional Feigenbaum result](20261206-phase-d-frontier-ten-feigenbaum-admission.md). The attempted repair was to change the two branches separately away from the maximum, or to alternate two normalized shapes rather than use a single fixed shape. Exact affine returns force equal-height pairings to become symmetric. Every finite cycle with the original equal-coefficient tip is already symmetric throughout its smaller branch interval. Moreover a finite cycle using the archived full parabolic cores still has zero inverse slopes; the exact return mechanism needs a genuinely nonparabolic transition. This does not settle universality.

## Pairings at successive returns

Let \(I_j=[-a_j,1]\), where \(0<a_j<1\). Assume \(F_j:I_j\to I_j\) has maximum \(F_j(0)=1\), is strictly increasing on the left and strictly decreasing on the right, is continuous, and has \(F_j(1)=-a_j\). Put \(s_j=-a_j\). The affine normalized return assumption is
\[
F_j^2(s_j x)=s_j F_{j+1}(x)\quad (x\in I_{j+1}),
\qquad F_j(s_j I_{j+1})\subseteq[0,1].
\tag{1}
\]
The second condition places the intermediate image on the decreasing branch; it holds for the archived constrictions. For \(0\le t\le a_j\), let \(R_j(t)\in[0,1]\) be the unique point with \(F_j(R_j(t))=F_j(-t)\). Existence follows because the entire left range is contained in the right range. These pairings are increasing and \(R_j(0)=0\). If the two sides of the tip of \(F_j\) have the same leading coefficient and power, then \(R_j(t)/t\to1\) as \(t\downarrow0\): the equal deficits from 1 are \((c+o(1))t^z\) and \((c+o(1))R_j(t)^z\).

Apply (1) at \(-t\) and \(R_{j+1}(t)\) for \(t\in[0,a_{j+1}]\). The two outputs agree. The intermediate inputs to the outer \(F_j\) lie on a single strictly monotone branch, so they too agree. Since the inner original inputs are \(a_jt\) and \(-a_j R_{j+1}(t)\), this says precisely
\[
R_j(a_j R_{j+1}(t))=a_j t.
\tag{2}
\]
All arguments are in the indicated intervals: \(a_jR_{j+1}(t)\le a_j\) and \(a_jt\le 1\). This step uses equality of levels, so no derivatives of the inverse branches are needed.

Put \(A_{j,k}=a_j a_{j+1}\cdots a_{j+k-1}\). For \(t\in[0,a_{j+k}]\), iterating (2) gives
\[
\begin{cases}
 R_j(A_{j,k}t)=A_{j,k}R_{j+k}(t),&k\text{ even},\\
 R_j(A_{j,k}R_{j+k}(t))=A_{j,k}t,&k\text{ odd}.
\end{cases}
\tag{3}
\]
For the first parity transition, insert \(a_{j+k}R_{j+k+1}(t)\) for \(t\) on the even line; it is at most \(a_{j+k}\), and (2) reduces the right side. For the other transition insert \(a_{j+k}R_{j+k+1}(t)\) on the odd line; (2) reduces the inner pairing there. As a direct two-level check, applying (2) for \(j\) at \(a_{j+1}R_{j+2}(t)\) produces \(R_j(a_ja_{j+1}t)=a_ja_{j+1}R_{j+2}(t)\), which also checks the argument order.

Write \(A=A_{0,k}\) and \(\epsilon(A)=\sup_{0<u\le A}|R_0(u)/u-1|\) for \(k\ge1\). The even line of (3) gives \(|R_k(t)-t|\le t\epsilon(A)\); the odd line gives \(|R_k(t)-t|\le R_k(t)\epsilon(A)\). As \(t,R_k(t)\le1\), the uniform pairing difference is at most \(\epsilon(A)\). Thus as the affine scale products tend to zero, the normalized level pairs become symmetric using only the original equal leading coefficient. No uniform smoothness of the normalized maps is assumed.

In a finite cycle take a positive even multiple \(k\) of its period. Then \(F_{j+k}=F_j\) and the even line of (3) gives \(R_j(At)=A R_j(t)\) with \(0<A<1\). Repeat it at \(A^nt\) and use the tip asymptotic to get \(R_j(t)=t\) for all \(0\le t\le a_j\). So a finite-cycle repair cannot use an asymmetric shaping of the central two branches while preserving their exact affine returns. More generally, if the tip has one-sided expansions with positive coefficients and possibly different powers, the same dilation equation forces the powers to agree, since \(R_j(t)\sim C_jt^{z_{j,-}/z_{j,+}}\) at zero. It then forces \(R_j(t)=C_jt\). Equation (2) gives \(C_j C_{j+1}=1\); an odd cycle forces every \(C_j=1\). This agrees with [Mestel–Osbaldestin’s period-two analysis](https://doi.org/10.1007/s002200050448) for genuinely different leading coefficients. Their asymmetric tip does not give a witness at the original common leading coefficient. The pairing argument here does not assert that the affine factors \(a_j\) themselves coincide.

## Why alternating full parabolic cores does not repair the slope

Suppose a finite cycle in (1) retains a full parabolic left core at each step, so \(T_j(x)=F_j(s_j x)=1-\beta_jx^2\) for **every** \(x\in[0,1]\), with \(0<\beta_j<1/2\). This includes arbitrary alternation of the archived coefficients \(\beta_j=a_j\in[249/1000,1/4]\). Write \(q_j\) for the unique right preimage of zero. On \([0,1]\), (1) says \(F_j(T_j x)=-a_jF_{j+1}(x)\), so \(q_j=T_j(q_{j+1})\). For any even multiple \(k\) of the period, the polynomial contraction \(U=T_j\circ\cdots\circ T_{j+k-1}\) fixes \(q_j\) and obeys \(F_j(U x)=A_{j,k}F_j(x)\). In the archived range \(q_{i+1}\ge 1-a_{i+1}>1/2\), so each factor \(|T_i'(q_{i+1})|=2a_i q_{i+1}>a_i\). Thus \(U'(q_j)>A_{j,k}\) and the derivative identity forces \(F_j'(q_j)=0\) directly.

Even tuning \(\beta_j\) to arrange equality cannot give a cycle with regular inverse images at every phase. Suppose all \(F_j'(q_j)\ne0\). Then at each phase \(U'(q_j)=A_{j,k}\). Write \(A=A_{j,k}\). Near \(q=q_j\) use the real-analytic linearizer \(h(x)=\lim_{n\to\infty}(U^n(x)-q)/A^n\). To check convergence, choose \(A<b<\sqrt A\) and a small complex disk centered at \(q\) on which \(|U(z)-q|\le b|z-q|\). Successive differences in the defining sequence are at most a constant times \((b^2/A)^n|z-q|^2\), by the local quadratic error after subtracting the linear term. Thus \(h\) is analytic there with \(h'(q)=1\), and \(h(U x)=Ah(x)\). The contraction on \([0,1]\) extends \(h\) analytically there by iterating into that disk and dividing by the matching power of \(A\). For real \(x\ne q\), injectivity of \(U\) implies no iterate is exactly \(q\), so \(h(x)\ne0\). The ratio \(F_j/h\) is invariant under \(U\) and tends to \(F_j'(q)\). It is therefore constant on \([0,1]\setminus\{q\}\). Each \(F_j\) is analytic on the whole right interval.

The symmetry conclusion then gives a quadratic formula for \(F_j\) on \([0,a_j]\) from the left core and hence everywhere on \([0,1]\) by analyticity. But \(F_j(T_j x)=-a_jF_{j+1}(x)\) would equate a polynomial of degree four with one of degree two. The quartic coefficient is explicitly \(-\beta_j^3/a_j^2\ne0\). This is a contradiction. At least one inverse slope must vanish if a differentiable finite cycle retains these globally parabolic transition branches. The argument extends the [single-return tuned check](20261206-phase-d-frontier-ten-feigenbaum-first-zero-and-scope.md) to cycles, with a separate strict product check for the actual archived coefficients.

**Disposition.** The [published argument, p. 31](https://sites.math.rutgers.edu/~zeilberg/Bio21/MF78.pdf#page=8) still leaves the stationary inverse outside the clearly verified intended regime. Neither branch asymmetry away from a true quadratic tip nor alternating the old cores repairs it under (1). A remaining route needs a nonparabolic transition on part of the central branch, or a construction that does not impose exact affine periodicity. It still needs nonzero limiting precritical slopes and a proof for its own multiplicative family. Hand argument only; no independent review, priority claim, or tally credit.
