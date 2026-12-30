# Bell dephasing at the largest cut strictly below half

December 8 UTC. Scope repair for [Sekino–Susskind's original few-body scrambling-time conjecture, pp. 3–5, Eq. (2.4)](https://inspirehep.net/files/2c148b2ea9056c297097a2eb4fd7a85a#page=5). The [earlier qubit proof](20261208-phase-d-frontier-ten-sekino-susskind-bell-injection-disproof.md) only controlled a pure reservoir on cuts of each **fixed fraction** below one half. That does not imply a bound on the largest strictly sub-half cut. This repair uses physical \(d\)-level sites and the purity of the **complementary mixed-reservoir output** to obtain the required pure-state estimate. There are two regimes: any specified precision with a fixed finite local dimension chosen once, and vanishing absolute error with a slowly growing local dimension. Neither treats a constant Page entropy deficit as \(o(1)\).

## Hamiltonian and the mixed-reservoir estimates

Take even \(n\) spectator sites \(B_j\) and two hubs \(A,C\), each one actual \(d\)-level site, with \(d\) even. The number of physical sites is \(N=n+2\). Add the single input site \(A\) to the \(n+1\)-site reservoir \(C,B_1,\ldots,B_n\). Let \(\{P_u:0\le u<d^2\}\) be the rank-one generalized Bell projectors on \(AC\), obtained by applying the \(d^2\) shift/phase Weyl operators to one side of \(d^{-1/2}\sum_x|xx\rangle\). Put
\[
K_d=\sum_{u=0}^{d^2-1}\frac{2u-d^2+1}{d^2}\,P_u,\qquad
H=g K_d\sum_{j=1}^n Z_j,\qquad g=\frac{\gamma}{\sqrt n},
\]
where \(Z_j\) has \(d/2\) eigenvalues of each sign. Every summand is supported on just three sites and has operator norm less than \(g\); the collective local frequency on typical reservoir configurations is of order \(\gamma\), rather than growing with \(N\). The reservoir Hamiltonian before adding \(A\) is zero. Its Gibbs state is exactly maximally mixed and a representative pure state will be chosen below. At fixed positive \(\beta\), the full Gibbs state is also within \(\sqrt{e^{2\beta^2\gamma^2}-1}\) in trace norm of maximally mixed: under normalized trace, the Bell eigenvalue is bounded by one and the bath signs are independent fair coins, so the commuting chi-square bound follows from \(\cosh u\le e^{u^2/2}\) and Jensen for the denominator.

Start with the mixed reservoir for this calculation and any pure \(\psi_{RA}\), with \(R\) of dimension \(d\) sufficient. Bell pinching on \(AC\) sends \(\psi_{RA}\otimes I_C/d\) exactly to \(\psi_R\otimes I_{AC}/d^2\): each Bell projector is rank one with \(A\)-marginal \(I/d\). For any physical subsystem \(Q\) of size at most \(n/2+2\), condition on its observed spectator coordinates, include both hubs if needed for the calculation, and trace the unseen bath. An off-diagonal Bell block with eigenvalue gap \(\Delta\) receives the factor \(\cos(g t\Delta)^{n-\#B(Q)}\) up to the observed phase. Since \(|\Delta|\ge2/d^2\), define
\[
\eta_n=d^4 \exp(-c n g^2 T^2/d^4)
\]
with an absolute \(c>0\) for large \(n\), assuming \(t\in[T,2T]\) and \(4gT\le1\). The sum of the off-diagonal blocks has conditional trace norm at most \(\eta_n\), uniformly in the input and the observed bath index. The prefactor counts blocks and their individual trace norms are at most one. This calculation works both with \(R\) kept and with \(R\) traced.

Let \(\Omega\) denote the entire output with the mixed reservoir and a fixed pure input. For either choice to include or omit \(R\), the reduced state on physical \(Q\) obeys
\[
\|\Omega_{(R)Q}\|_\infty\le d^{-|Q|}(1+d^2\eta_n).
\tag{1}
\]
In fact each observed bath basis string has probability \(d^{-\#B(Q)}\). Its retained hub marginal differs in trace norm from the pinched one by at most \(\eta_n\), even after removing unwanted hubs or \(R\). The pinched block has norm at most \(d^{-\#\mathrm{hubs}(Q)}\) because \(\|\psi_R\|_\infty\le1\). Multiplying by the probability of the string and taking the maximum over these mutually orthogonal blocks proves (1). A mere global trace-norm approximation to \(\Omega_{(R)Q}\) would not give this bound at exponentially large subsystem dimension.

## Complement purity fixes the near-half gap

For a fixed pure input \(\psi_{RA}\) and time \(t\), the map from a pure reservoir vector \(\chi\) to the joint output is an isometry \(V\) of a space of dimension \(D=d^{n+1}\). It has \(\Omega=VV^\dagger/D\). If \(\Psi=V\chi\) with \(\chi\) Haar uniform, then for any bipartition \(U,\bar U\) of its output (including \(R\)),
\[
\mathbb E\,\mathrm{Tr}\,\Psi_U^2
=\frac{D}{D+1}\left(\mathrm{Tr}\,\Omega_U^2+\mathrm{Tr}\,\Omega_{\bar U}^2\right),\qquad
\mathbb E\|\Psi_U-\Omega_U\|_2^2\le\mathrm{Tr}\,\Omega_{\bar U}^2 .
\tag{2}
\]
The Haar second moment \((I+F)/(D(D+1))\) on the reservoir lifts through the isometry; applying the partial-swap trace on \(U\) gives (2). Here \(F\) is interchange of the two copies. Unlike an operator-net proof on the full large subsystem, this only requires control of the complementary **purity**.

The largest physical subsystem strictly smaller than half is \(|S|=n/2\), whose physical complement has \(n/2+2\) sites. For \(U=R S\), that complement is physical only, so (1) and (2), followed by the output dimension bound in the Hilbert–Schmidt to trace-norm comparison, give
\[
\mathbb E\|\Psi_{R S}-\Omega_{R S}\|_1
\le \sqrt{d^{n/2+1}\,\mathrm{Tr}\Omega_{\bar S}^2}
\le \sqrt{\frac{1+d^2\eta_n}{d}} .
\tag{3}
\]
For the entropy of \(S\) itself use \(U=S\), \(\bar U=R\bar S\). Equation (1) applies to both, so
\[
 d^{|S|}\,\mathbb E\,\mathrm{Tr}\Psi_S^2
 \le (1+d^2\eta_n)(1+d^{-2}).
\]
Jensen and \(S_{\mathrm{vN}}\ge-\log\mathrm{Tr}\Psi_S^2\) give an absolute expected entropy deficit from \(|S|\log d\) at most \(\log[(1+d^2\eta_n)(1+d^{-2})]\). This estimate is not obtained by multiplying the trace error in (3) by the large cut dimension's logarithm. For the initial pure reservoir alone, the same two Haar calculations have the dimension ratio \(d^{n/2}/d^{n/2+1}=1/d\); the trace error is at most \(d^{-1/2}\) in expectation and the absolute entropy deficit at most \(\log(1+d^{-1})\).

It remains to choose one reservoir uniformly. The map \(\chi\mapsto\|\Psi_{RS}-\Omega_{RS}\|_1\) is 2-Lipschitz on the unit sphere. Entropy of the reduced state is \(O(1+\log d^{|S|})\)-Lipschitz on the same sphere, as in [Hayden–Leung–Winter, Lemma III.2](https://arxiv.org/abs/quant-ph/0407049), and applying an isometry preserves that bound. Equivalently the entropy gradient is bounded by twice the square root of \(\operatorname{Tr}\Psi_S(\log\Psi_S+I)^2\), which is \(O(1+\log d^{|S|})\) using \(\sum_{\lambda_j<e^{-x}}\lambda_j\le d^{|S|}e^{-x}\). Sphere concentration at deviation \(n^{-2}\) has exponent at least \(cD n^{-4}/(1+n\log d)^2\). Union bound over all \(2^{n+2}\) cuts, a mesh of the complex \(d^2\)-dimensional pure input space, and a polynomial time grid. The input net has log-size \(O(d^2\log n)\) for mesh \(n^{-5}\); time interpolation uses \(\|H\|=O(n)\). Both are negligible in the concentration bound for either dimension regime below. Continuity of trace and entropy fills the meshes. For entropy, the interpolation errors in trace norm can be taken \(O(n^{-4})\), so entropy continuity gives \(o(1)\). Smaller cuts inherit trace bounds by data processing and entropy-deficit bounds by monotonicity of relative entropy to the maximally mixed state. Convexity extends the uniform trace result to mixed inputs, with arbitrary references by purifying and restricting to a Schmidt rank at most \(d\). This produces one already scrambled pure reservoir, independently of the appended state, including at the largest cut allowed in the wording.

## Precision, dimensions, and what the repair claims

**Fixed local dimension within a family, and any specified precision.** Given absolute tolerance \(\varepsilon>0\), first choose a sufficiently large even integer \(d\) once so \(d^{-1/2}\) and \(\log(1+d^{-1})\) are much smaller than \(\varepsilon\). Choose a fixed \(\gamma>0\) small enough for the stated Gibbs comparison, and a fixed \(T\) large enough that \(d^2\eta_n\) is also as small as needed. For this family all site dimensions and the collective microscopic field scale are fixed as \(N\) changes. The initial and all final strictly sub-half cuts meet that tolerance, in both absolute entropy deficit and trace distance (also with the input's reference), throughout \([T,2T]\). Thus even a prescribed accuracy independent of \(N\) needs only bounded time; no interpretation of a constant-sized Page deficit as a vanishing error is used.

**One family with vanishing error.** If the requested errors must tend to zero rather than merely meet any prescribed fixed accuracy, take the actual physical local dimension \(d_n=2\lceil(\log n)^{1/32}\rceil\), \(\gamma_n=(\log n)^{-1/8}\) and \(T_n=\sqrt{\log n}\). Then \(\eta_n\le d_n^4e^{-c'(\log n)^{5/8}}\), all fixed-half bounds above tend to zero and the window grows while \(T_n/\beta=o(\log N)\). Each site is one actual \(d_n\)-level degree of freedom and the appended site supports an arbitrary \(d_n\)-level input, including a qubit as a subspace. This is not a padding of a cut by counting ancillary qubits as unseen; the cut proof treats all the physical sites uniformly. The shrinking collective scale does not accelerate the dynamics. The journal's §2 states the uniform bound on the number \(m_0\) of degrees per term and discusses arbitrary interactions and bosonic or anticommuting degrees; it does not impose a fixed finite local dimension. If one additionally imposed both fixed qubits and vanishing error at the closest balanced cut, neither version here would prove that strengthened requirement.

**Source reconciliation.** [Printed p. 4, around the end of the definition](https://inspirehep.net/files/2c148b2ea9056c297097a2eb4fd7a85a#page=5) uses “any subsystem smaller than half” and explicitly says the precision of entropy closeness is unspecified. We use its full subset quantifier, not the old fixed-fraction quantifier. Page's average entropy, including the constant deficit when the smaller and larger Hilbert dimensions are proportional, is distinct from the maximum; see [Page's formula](https://arxiv.org/abs/gr-qc/9305007). The proof above instead bounds the **absolute** deficit by a term going to zero with the complement-to-cut dimension ratio. The fixed-\(d\) result supplies arbitrary chosen precision without needing varying local dimensions. The earlier [scope and prior-art checks](20261208-phase-d-frontier-ten-sekino-susskind-bell-scope-audit.md) distinguish the one-basis Ising example, OTOC bounds and product-start versions. This repair uses the same appended-state scenario and is not a second paper or a second count.

The [fixed audit](20261208-phase-d-frontier-ten-sekino-susskind-largest-cut-qudits-check.py) verifies the generalized Bell pinching identity through the reference, proper near-half dimension ratios, and the complementary purity inequality ingredients by exact calculation at a prescribed local dimension. See [run receipt](20261208-phase-d-frontier-ten-sekino-susskind-largest-cut-qudits-check-receipt.json). The asymptotic proof is hand-argued, and neither independent review nor world priority is asserted.
