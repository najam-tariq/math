# Three-body Bell dephasing disproves the unrestricted scrambling-time bound

December 8 UTC. Solo hand disproof of the [original Sekino–Susskind bound, printed p. 5, Eq. (2.4)](https://inspirehep.net/files/2c148b2ea9056c297097a2eb4fd7a85a#page=6), in the explicitly described experiment of adding a qubit to an already scrambled reservoir. This supersedes the provisional two-pulse construction for this paper. It accepts **every** state of the added qubit, even when entangled with a reference. In a growing time window starting at \(o(\log N)\), every fixed-fraction sub-half subsystem approaches its thermal marginal and decouples from the input reference. The reservoir can be one pure thermal representative, chosen independently of the input. All couplings are bounded, the reservoir may have a fixed nonzero onsite energy scale, and the Hamiltonian is autonomous after the addition.

The admission record gives the original peer-reviewed DOI \(10.1088/1126\text{-}6708/2008/10/065\), 1,611 checked citations to OpenAlex W3037318174, and independent bounds by [Lashkari et al.](https://doi.org/10.1007/JHEP04(2013)022) and [Vikram–Shou–Galitski](https://arxiv.org/html/2404.15403v2) under their respective hypotheses. The original conjectures a lower bound \(t_*/\beta\ge C(\beta)\log N\). The construction below does not dispute those conditional bounds or treat an operator-growth diagnostic as state scrambling.

## Fixed Hamiltonian and genuine thermal preparation

Let \(A\) be the added qubit, \(C\) a reservoir qubit, and \(B_1,\ldots,B_n\) an even number of reservoir bath spins. Write \(N=n+2\). Fix \(\beta>0\), a finite onsite field \(h\), and signs \(\epsilon_j=\pm1\) with \(\sum_j\epsilon_j=0\). Define
\[
K=X_AX_C+2Z_AZ_C,\qquad F=\sum_{j=1}^n\epsilon_j Z_j,\qquad
H=h\sum_j Z_j+g_n K F,\qquad
g_n=\frac{\gamma_n}{\sqrt n},\quad\gamma_n=(\log n)^{-1/4}.
\]
\(X_AX_C\) and \(Z_AZ_C\) commute; their simultaneous projectors \(P_\ell\) are the rank-one Bell projectors, with \(K\) eigenvalues \(\ell\in\{-3,-1,1,3\}\). The interaction has only three-spin terms of strengths \(g_n\) and \(2g_n\); the conditional Bell frequency **decreases** in root-mean-square size with \(n\), not an overall speedup by energy rescaling. Taking any fixed \(h\ne0\) provides an extensive reservoir energy with a nonzero microscopic field at this same inverse temperature.

Removing \(A\) removes all Bell interactions. The actual Gibbs state of the reservoir Hamiltonian is \(I_C/2\otimes\sigma_B\), where \(\sigma_B\) is the product Gibbs state of the bath field \(h\sum Z_j\). Write \(b=\operatorname{Tr}(\sigma_B Z_j)=-\tanh(\beta h)\). The signs of \(F\) are balanced, so \(F\) has mean zero in the reservoir even when \(b\ne0\). If \(\omega=I_{AC}/4\otimes\sigma_B\), the full Gibbs state is the commuting reweighting \(\rho_\beta=\omega e^{-\beta g_n K F}/Z'\). Jensen gives \(Z'\ge1\). For any real \(s\), independence, balanced coefficients and the bounded-variable moment inequality give \(\mathbb E_{\sigma_B}e^{sF}\le e^{ns^2/2}\). The chi-square bound therefore gives
\[
\|\rho_\beta-\omega\|_1
\le\left(\frac{\mathbb E_\omega e^{-2\beta g_n K F}}{(Z')^2}-1\right)^{1/2}
\le \sqrt{e^{18\beta^2\gamma_n^2}-1}=o(1).
\tag{1}
\]
Thus the reference output below is near the actual thermal state at fixed \(\beta\), not just a decorrelated state chosen after the fact. At any specified fixed accuracy one can instead use a fixed positive \(\gamma\) chosen small enough in (1), and attain that accuracy without an \(N\)-dependent effective scale. The diminishing choice above gives an error tending to zero while slowing, rather than accelerating, the dynamics.

## Bell coherences disappear on the cuts, for every quantum input

Let the added state be an arbitrary \(\xi_{RA}\), with \(R\) a reference. For the mixed thermal reservoir, condition on the spectator signs \(s\). The hub evolves by \(e^{-it g_n K F(s)}\); the bath field commutes and does not change its sign law. Define \(B=\xi_{RA}\otimes I_C/2\). A mixed \(C\) and a Bell projector have the exact identity
\[
\sum_\ell (I_R\otimes P_\ell) B (I_R\otimes P_\ell)
=\xi_R\otimes I_{AC}/4.
\tag{2}
\]
Indeed each diagonal block is \(\xi_R\otimes P_\ell/4\), because a Bell projector has \(A\)-marginal \(I_A/2\). This is precisely why both basis components, and reference correlations, vanish instead of one conjugate basis remaining visible.

Let \(J\) be the spectators in a retained cut. One can keep both hubs and then trace out any not wanted, so it suffices to bound the off-diagonal Bell blocks with both hubs present. For fixed observed signs their block \(\ell,\ell'\) is multiplied by an observed phase and by
\[
\prod_{j\notin J}\left(\cos\theta-i b\epsilon_j\sin\theta\right),
\qquad \theta=t g_n(\ell-\ell').
\]
Its modulus is at most \(\exp[-c_h(n-|J|)\theta^2]\) for \(|\theta|\le1\), with \(c_h>0\) because \(|b|<1\). Every cut of less than half the full system leaves at least \(n/2-O(1)\) spectators unobserved. On the entire time window
\[
T_n=\sqrt{\log n},\qquad T_n\le t\le2T_n ,
\]
all angles tend uniformly to zero and \(n g_n^2 T_n^2=\sqrt{\log n}\to\infty\). Each off-diagonal block's original trace norm is at most one, by multiplication by projections on each side of a density matrix. Summing the twelve blocks and averaging the orthogonal observed sign records therefore yields a uniform trace-norm error \(O(e^{-c_h\sqrt{\log n}})\) from the decoupled marginal of \(\xi_R\otimes\omega\). Equation (1) replaces \(\omega\) by the true Gibbs state. No random sign or Hamiltonian averaging is used: the product arises from tracing out actual reservoir spins in a fixed model.

For any fixed precision \(\varepsilon>0\), there is also a constant lower and upper end of the scrambling window independent of \(n\) with a fixed root-mean-square field scale. Choose a fixed positive \(\gamma\) in (1) so the thermal error is below \(\varepsilon/3\), and then a fixed \(T\) so the factor \(12e^{-c_h\gamma^2T^2}\) is below \(\varepsilon/3\). The same calculation holds on \([T,2T]\) for large \(n\). Thus the \(n\)-dependent \(\gamma_n\) is only for taking the approximation error to zero, not for obtaining speed at fixed accuracy.

## One pure scrambled reservoir, independent of the input

The same statement holds with a pure thermal representative of the reservoir, simultaneously for every injected qubit, every cut of any fixed fraction \(\alpha<1/2\), and the entire displayed time window. Here are the details needed for the pure-state step.

Let \(p\) be the finite-temperature minus-spin probability and \(s=-p\log p-(1-p)\log(1-p)>0\). Smooth the mixed reservoir by restricting the bath's minus count to \(|k-np|\le n^{2/3}\) and renormalizing; call the result \(\sigma\). The discarded weight is exponentially small in \(n^{1/3}\), and \(\|\sigma\|_\infty\le e^{-ns+O(n^{2/3})}\). Take a complex standard Gaussian vector \(g\) in the reservoir and normalize \(\sqrt{\sigma}g\). For any fixed Hermitian test of norm at most one after any fixed injection and evolution, the unnormalized expectation is \(g^\dagger B g\), with \(B\) sandwiched by \(\sqrt{\sigma}\). It has mean equal to the mixed-reservoir answer for \(\sigma\); \(\|B\|\le\|\sigma\|_\infty\) and \(\operatorname{Tr}B^2\le\|\sigma\|_\infty\). Diagonalizing \(B\) and using the exponential moment of independent squared Gaussian magnitudes gives a tail at deviation \(\eta\le1\) bounded by \(2\exp(-c\eta^2/\|\sigma\|_\infty)\). Take the identity test as well to control normalization.

For a cut with \(j\) spectators, restrict their test operators to the local typical projection \(|k_J-jp|\le n^{2/3}\). Its rank is at most \(e^{js+o(n)}\), uniformly in \(J\), by binomial counting. The outside weight in the mixed state is exponentially small in \(n^{1/3}\); the Gaussian scalar bound controls it for the pure reservoir on all cuts. These weights are unchanged by time and input, since the counted bath signs commute with \(H\). Projecting the output onto this subspace costs \(O(\sqrt{\text{outside weight}})\) in trace norm. A fixed-radius operator-norm net for tests on this subspace, the retained hubs and reference, has log-size \(O(e^{2js+o(n)})\) by the finite-dimensional volume bound. For \(j\le\alpha N\), this is negligible compared with the tail exponent at \(\eta=n^{-3}\). A union bound therefore covers the \(2^N\) possible cuts, a polynomial-size net of pure inputs on \(RA\), both normalization and initial thermal tests, and a polynomial time grid. Continuity extends to all inputs and times: the input space has fixed dimension (a two-dimensional reference suffices for pure inputs), and \(\|H\|=O(n)\). Mixed inputs follow by convexity. A diagonal choice of fractions tending to one half yields a **single** sequence of reservoirs valid for every fixed \(\alpha<1/2\). All these operations select the initial state only; the evolution thereafter is the same explicit time-independent Hamiltonian.

For \(h=0\) this pure-reservoir construction already has near-maximal subsystem entropy on the allowed initial reservoir cuts. The mixed output approximation has bath marginal exactly maximally mixed, and only a hub factor of dimension at most four needs a conditional entropy bound, so its entropy deficit from maximum tends to zero even though the cut grows. For the pure output the extra trace error from the Gaussian step is \(O(n^{-3/2})\); ordinary entropy continuity on an \(O(n)\)-qubit cut adds \(o(1)\). Thus in this version the final Page-entropy criterion itself holds, besides trace decoupling and the thermal comparison. The pure reservoir is typical, not tailored to the input. Global distinguishability is preserved by the unitary, while a single local input was fully distinguishable at time zero.

## Strict negation, prior art and verification

For fixed \(\beta\), the window starts at \(T_n/\beta=o(\log N)\), and its physical duration \(T_n\) grows. For any fixed positive precision the bound \(\tau\ge C(\beta)\log N\) with \(C(\beta)>0\) fails. The original pp. 3–5 definition starts with an already scrambled reservoir and adds one pure degree of freedom; §2 limits the number of degrees of freedom per interaction and then allows arbitrary such interactions. The complex-chaotic discussion motivates thermal behavior, but Eq. (2.4) is asserted after the unrestricted few-body assumption. Here the reservoir is already thermal and scrambled in the specified sense, the added state is arbitrary, and one autonomous few-body Hamiltonian gives the result. This disproves that original unrestricted conjecture. It does **not** disprove a strengthened claim requiring a chaotic Hamiltonian, scrambling from every product start, every site as the injected input, or decoupling cuts of size \(N-O(1)\).

The closest screened [star-graph counterexample](https://arxiv.org/html/1903.01468v2) explicitly concerns its OTOC definition, not the state-scrambling criterion. [Lashkari et al., §§2 and 6](https://arxiv.org/html/1111.6580) separate the original temperature-based bound from other variants; their commuting Ising example scrambles one basis only, whereas (2) decouples every input and its reference. Their normalized two-body and structured-interaction lower bounds do not apply to the present three-spin terms at the displayed coupling scale. The [spectral speed-limit paper](https://arxiv.org/html/2404.15403v2) establishes logarithmic behavior under extra hypotheses and in particular input-size regimes, not this fixed one-qubit problem under Eq. (2.4)'s bare locality assumption. No earlier state-scrambling construction with this precise claim was located; that is not a determination of priority.

The fixed exact arithmetic check independently verifies the Bell dephasing identity on the maximally entangled input (Choi test) and the conditional bath factors. See run receipt. The asymptotic and typicality arguments are hand proofs, not independent reviewer validation or a compiled theorem.
