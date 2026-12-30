# A gapped square-lattice Hamiltonian that is not an exact sum of local squares

December 5, 2026. Solo hand construction for [Kitaev's stronger conjecture, Appendix D.1.2, printed p. 60](20261205-phase-c-harder-ten-kitaev-exact-squares-admission.md). A single nearest-neighbor qubit Hamiltonian on the full infinite square lattice has a unique product ground state and spectral gap one. After shifting its ground energy to zero it cannot equal a sum of positive operators that annihilate that ground state and have the uniform rapidly decaying locality that Kitaev allows. In particular it cannot equal the proposed \(\sum_jY_j^\dagger Y_j\).

## One fixed planar Hamiltonian and its gap

At site \(x\in\mathbb Z^2\) put a qubit with Pauli \(Z_x\), and write \(P_x=(I-Z_x)/2\). Choose disjoint square perimeters \(C_m\) of side lengths \(R_m=300m\), separated by at least two lattice spacings; e.g. place their lower edges along the horizontal axis, one after the other. These are actual contractible square cycles in the full lattice. Each has \(N_m=4R_m\) edges, a distinguished cheap edge \(e_*\), and a distinguished pin vertex \(p_m\). For an edge \(e=xy\) of \(C_m\), let
\[
 D_e=(I-\sigma_e Z_x Z_y)/2,\qquad
 \sigma_e=+1\text{ except }\sigma_{e_*}=-1 .
\]
The perimeter energy is \(h_m=D_{e_*}+2\sum_{e\ne e_*}D_e+P_{p_m}\). On a spin configuration the number of violated preferences is odd: the product of the preferred edge signs is \(-1\), whereas the product of actual spin products around the perimeter is \(+1\). Thus \(h_m\ge I\). Its sole configuration of energy one is all spins with \(Z=+1\): the only violation must be on the cheap edge, and the pin fixes the orientation. All other perimeter energies are at least two. Subtract one per perimeter by including \(-I\) in the cheap-edge term.

Add \(P_x\) at sites outside all perimeters. Also add the fixed nearest-neighbor coupling \(P_xP_y\) on every lattice edge that is not a perimeter edge, so the interaction graph is connected. All interactions are diagonal, uniformly bounded and range one. Under the normalized Hamiltonian, all perimeter block energies \(h_m-I\), off-perimeter site terms, and added couplings are nonnegative. The all-up product vector is their common zero state. Any configuration differing from it at finitely many sites has energy at least one, since it violates an entire perimeter block or an off-perimeter pin. Flipping a single off-perimeter site costs exactly one.

In the product-state GNS Hilbert space the finite spin flips form a computational basis. The normalized generator is diagonal on that basis with these finite energies; its self-adjoint diagonal closure has simple zero eigenvalue and spectrum above zero bounded below by one. The infinite-volume ground state is also unique in the local-energy sense: resetting any finite perimeter or off-perimeter site to all-up strictly lowers its block energy unless its marginal is already all-up. All couplings leaving the reset block can only decrease under that reset, since the \(P_x\)'s on it become zero. The reset channel on a finite block has local Kraus operators, so any ground state satisfies the nondecrease inequality for it (sum the ground-state inequality over the Kraus operators). Every block marginal is thus pure all-up, which forces the full product state. There is no boundary condition at infinity, no winding around a torus, and no ground-state degeneracy in this construction.

## A signed local energy test

Fix one large perimeter \(C\) with side \(R\) and length \(N=4R\). On \(C\), let \(\rho_1\) be uniform over the position of one violated bond and over the two choices of overall spin orientation. Let \(\rho_3\) use three equidistant violated bonds (the rotation of that set uniform), also with both orientations. These are both honest mixtures of basis configurations: a violation set is compatible with the cycle exactly when it has odd size, and then its spin configuration is unique up to global spin flip. Outside \(C\), set every spin to up in both states. Consider the signed functional
\[
 \ell_C=\tfrac32\rho_1-\tfrac12\rho_3 .
\]
It has global norm at most two. On any arc containing fewer than \(N/3\) bonds, it is the positive local state that satisfies all preferences, mixed equally over its two spin orientations. Indeed at most one violation can lie in the arc in either ensemble. The probability of a violation at any specified bond of the arc is \(1/N\) or \(3/N\), respectively, and cancels exactly in \(\ell_C\). Conditional on a specified violation position, or on no violation, the local spin assignment has the same two equally weighted orientations in either ensemble. Thus \(\ell_C\) is positive on any local algebra whose intersection with the perimeter lies in such an arc, also allowing arbitrary spectator spins in that algebra outside \(C\). This establishes positivity for general quantum operators in the local algebra, not only for diagonal observables.

Each perimeter bond then has \(\ell_C(D_e)=0\), while the pin on \(C\) has expectation \(1/2\) because of the uniform flip. All added couplings which meet \(C\) have the other endpoint outside \(C\), fixed up, hence have zero expectation in both test states. (On these squares there are no nearest-neighbor chords.) Outside terms are unchanged. Relative to the all-up ground state \(\omega\), the exact test energy is therefore
\[
 (\ell_C-\omega)(H)=0+\tfrac12-1=-\tfrac12. \tag{1}
\]
There is no assertion that the global signed functional is a state: precisely its combination of local positivity and this negative exact energy provides the obstruction.

## Fast tails cannot repair the negative test

Suppose the representation by constraints \(Y_j\) exists, and let \(Q_j=Y_j^\dagger Y_j\). There is one anchor per site as in the conjecture; bounded multiplicity would not affect the argument. Kitaev's common fast-decaying commutator bound implies that for each \(b>0\) there are uniform constants and positive \(Q_{j,r}\) supported on the ball \(B_r(j)\) with
\[
 \|Q_j-Q_{j,r}\|\le A_b(1+r)^{-b}. \tag{2}
\]
For clarity, average \(Y_j\) over the on-site Pauli group outside \(B_r(j)\), one site at a time. The sum of the successive changes in norm is bounded by the sum of the commutator bounds over those sites. The tail sum of a uniform faster-than-polynomial bound on \(\mathbb Z^2\) is still faster than every power. The limiting conditional expectation onto the ball is well defined by extending from finite-support operators. Averaging over all sites also bounds the distance of \(Y_j\) from a scalar uniformly in \(j\); \(\omega(Y_j)=0\) bounds that scalar by the same constant. The \(Y_j\)'s therefore have a uniform norm bound. Take \(Q_{j,r}\) to be the square of the truncated \(Y_j\), in the sense \(Y_{j,r}^\dagger Y_{j,r}\), to obtain (2). In particular \(\omega(Q_j)=0\) because \(Y_j\Omega=0\).

Let \(z\) be the center of \(C\). For \(\|j-z\|_\infty\le 2R\), take \(r=\lfloor R/20\rfloor\). The ball cannot meet opposite sides of the square. If it meets two adjacent sides, their intersection with the ball lies in an arc of at most \(4r\) bonds through the corner; if it meets one side, an arc of length \(2r\) suffices. Hence \(\ell_C(Q_{j,r})\ge0\). Since \(\omega(Q_j)=0\), the negative part of \((\ell_C-\omega)(Q_j)\) is at most \(2 A_b(1+r)^{-b}\). There are \(O(R^2)\) such anchors.

For an anchor at distance \(d=\|j-z\|_\infty>2R\), take \(r=\lfloor d/2\rfloor\). Its ball misses \(C\). Here \(\ell_C\) and \(\omega\) agree on \(Q_{j,r}\), so \(|(\ell_C-\omega)(Q_j)|\le3 A_b(1+r)^{-b}\). Since at most \(8d\) sites have distance \(d\), summing both estimates for a fixed \(b>3\) gives
\[
 \sum_j(\ell_C-\omega)(Q_j)\ge -O(R^{2-b}). \tag{3}
\]
The sum is absolutely convergent for each perimeter. Its value under an exact representation must equal (1), which contradicts (3) along the chosen perimeters of unbounded sizes.

This contradiction also applies if exact equality of infinite Hamiltonians is expressed only by equality of the local Heisenberg generators, allowing different conventions for additive constants. Every configuration in the two mixtures is obtained by a unitary spin flip \(U\) on \(C\) from the ground vector. Its relative energy is \(\omega(U^\dagger[H,U])\), and the right side is determined by the generator on that finite-support \(U\). Therefore the same generator must give the same value of (1) and the sum in (3). The argument is insensitive to adding identity terms to either Hamiltonian.

**Scope.** The simpler Hamiltonian \(\sum_x P_x\) is a gapped local sum of squares with the same ground state. The witness thus negates exact equality for the original Hamiltonian, as stated in the stronger passage. It does not negate the weaker existence claim. See the [source and independent follow-up receipt](20261205-phase-c-harder-ten-kitaev-exact-squares-admission.md) and [provenance and separate hand audit](20261205-phase-c-harder-ten-kitaev-exact-squares-audit.md).
