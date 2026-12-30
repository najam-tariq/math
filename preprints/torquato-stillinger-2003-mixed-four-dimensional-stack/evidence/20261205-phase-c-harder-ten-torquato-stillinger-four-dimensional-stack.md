# A randomly spaced, saturated stack of four-dimensional balls

December 5, 2026 Pacific. Solo pen-and-paper counterexample to the [Torquato–Stillinger postulate on printed p. 041113-17](https://fhstillinger.github.io/FrankStillingerWebsite/fhspapers/fhspaper276.pdf#page=17), with a separate [source and prior-art audit](20261205-phase-c-harder-ten-torquato-stillinger-stack-audit.md) and [boundary check](20261205-phase-c-harder-ten-torquato-stillinger-boundary-check.md). The construction uses two different interlocks between the same three-dimensional layers. It gives strict saturation, no finite collective movement, and an exact positive ball-count variance bound. It rules out uniform compressive and shear deformations, even with finite non-affine relaxation, and every periodic word of interlocks is strictly jammed at every finite-index period. No independent reviewer has checked the proof.

## The centers and their contacts

Use balls of diameter \(\sqrt2\) in \(\mathbb R^3\times\mathbb R\). Write \(D_3=\{z\in\mathbb Z^3:z_1+z_2+z_3\text{ is even}\}\). At height \(y_i\) place every point of \(D_3+s_i\). At each adjacent pair independently choose either of the following increments in horizontal shift and height:

| Type | \(s_{i+1}-s_i\) | \(y_{i+1}-y_i\) |
|---|---|---|
| O | \(e_1=(1,0,0)\) | \(1\) |
| T | \((1/2,1/2,1/2)\) | \(H=\sqrt5/2\) |

Within a layer the minimum distance is \(\sqrt2\). Across an O gap the possible horizontal differences are odd-sum integer vectors, with minimum length 1 and precisely the six minimizers \(\{\pm e_j\}\). Across a T gap the differences have half-integer coordinates. The four of minimum squared length \(3/4\) are the triples \((\pm1/2,\pm1/2,\pm1/2)\) with an even number of minuses. Adding the squared height \(1\) or \(5/4\) gives \(2\) in either case. Across two or more gaps the height alone is at least 2. This proves nonoverlap and identifies all contacts.

Each gap's horizontal contact offsets have sum zero, span by their pairwise differences, and have average outer product \((a_i/3)I_3\), where \(a_i=1\) or \(3/4\) is their common squared norm. Their pairwise differences generate \(D_3\): for O they include \(e_j\pm e_\ell\) with \(j\ne\ell\); for T the differences from the all-plus offset to the other three, up to signs, are \((1,1,0),(1,0,1),(0,1,1)\), which are a basis of \(D_3\). These facts will also prevent motions normal to an individual layer.

For saturation, any horizontal point is within distance 1 of \(D_3+s_i\), for any \(i\). Indeed round each coordinate to the nearest integer after subtracting \(s_i\). If parity is wrong, move the rounded integer by one toward the point in a coordinate with largest rounding error \(a\le1/2\). The squared distance is then at most \((1-a)^2+2a^2\le1\); if parity is right it was at most \(3/4\). The closest layer has vertical distance at most \(H/2=\sqrt5/4\). The full covering radius is thus at most \(\sqrt{21}/4<\sqrt2\). One cannot add a ball, even allowing exact tangency; saturation is strict.

## Collective rigidity and uniform boundary strains

There is a positive equilibrium stress on all contacts. Give every upward contact across gap \(i\) weight \(1/(m_i h_i)\), where \(h_i=y_{i+1}-y_i\) and \(m_i=6\) or 4 is its number of horizontal offsets. The net upward force at each point is \((0,0,0,1)\); its lower gap supplies the opposite unit force. Give all horizontal contacts in a layer the same fixed positive weight; opposite horizontal contacts cancel. A weight here is the multiplier on the full contact vector, not on its normalized direction.

Suppose a velocity is supported on finitely many centers and all contact lengths are nondecreasing to first order. The weighted sum of first-order contact inequalities is zero by vertex equilibrium (only finitely many terms are nonzero). Positivity forces equality at every contact. On each chain of horizontal contacts in root direction \(e_j\pm e_\ell\), the projection of the horizontal velocity along that root is constant and eventually zero. The roots span \(\mathbb R^3\), so every horizontal velocity vanishes. Adjacent-layer contacts now force equality of the vertical velocities at their endpoints. The cross-gap graph is connected: taking two successive contacts, one upward and one downward, generates the horizontal lattice by the offset differences just computed, and there are links between every two successive layers. Therefore the vertical velocity is constant, and is zero by finite support. This angular rigidity check also rules out rattlers. For any finite moving set, absence of a nonzero infinitesimal motion implies isolation under the actual nonoverlap constraints: otherwise normalize a sequence of feasible displacements tending to zero and take a subsequential limit to obtain such a motion. Thus every finite subset is trapped by its neighbors.

For an affine boundary deformation write \(F\) for its linear part after removing translation. Almost surely there are infinitely many O gaps in both vertical directions; outside any finite set, the packing presents all contact vectors \(e_i\pm e_j\), \(1\le i<j\le4\), up to sign. A feasible affine deformation, even with arbitrary finite internal relaxation, therefore obeys

\[
 w^{\mathsf T}(F^{\mathsf T}F-I)w\ge0
 \quad\text{for all these }w.
\]

For a symmetric matrix \(C\) with those inequalities, summing shows \(\operatorname{tr}C\ge0\). If the trace is zero every individual quadratic value is zero, so considering the two signs forces all off-diagonal entries zero, and then each pair of diagonal entries sums to zero. Thus \(C=0\). Compactness on the unit sphere of this closed cone strengthens the trace inequality to \(\operatorname{tr}C\ge c\|C\|\) for an absolute \(c>0\). For small nonzero \(C=F^{\mathsf T}F-I\), \(\log\det(I+C)=\operatorname{tr}C+O(\|C\|^2)>0\), contradicting \(|\det F|\le1\). Consequently no globally uniform volume-nonincreasing deformation is possible near the starting configuration except an isometry; after removing it the finite-relaxation case is the trapped-set argument above. The contact inequalities for \(F\) also follow whenever the internal relaxation tends to zero at infinity by taking limits on distant copies of every contact.

## Strict rigidity on every periodic repeat and cover

The finite-period test allows **all** particles of the cell to relax under strain, rather than only affine particle motions. It is useful here because of the distinction between a strict periodic rigidity proof and one at a selected fundamental cell.

Repeat any finite word of O and T gaps. Its period in the fourth direction includes the net horizontal shift of the word. The argument applies both to this period lattice and to any finite-index sublattice. In a finite-index cell there are the same number \(Q\) of sites in each layer, the horizontal periods are a finite-index sublattice of \(D_3\), and the vertical period spans a whole number of repetitions of the word. For the equilibrium stress above, choose the weight of each horizontal contact in layer \(i\) to be

\[
 \lambda_i=\frac14\left(h_i-\frac{a_i}{3h_i}\right)>0.
\]

Per site, the stress moment of the *upward* gap is the block diagonal matrix with horizontal block \(a_i/(3h_i) I_3\) and vertical entry \(h_i\). The horizontal contribution, counting undirected edges once, is \(4\lambda_i I_3\). Thus the full cell's moment is \(Q(\sum_i h_i) I_4\). For a purported first-order unjamming \(v(p)=Ap+u_p\), with \(u_p\) periodic and \(\operatorname{tr}A\le0\), the weighted contact sum is \(Q(\sum_i h_i)\operatorname{tr}A\le0\); the periodic term cancels by equilibrium. Hence all contacts preserve length to first order.

Denote horizontal and vertical coordinates of velocities by subscripts \(h,4\). Horizontal root equations imply \(A_{hh}\) is skew: sum along a finite horizontal period in each root direction to obtain \(w^{\mathsf T}A_{hh}w=0\) at every \(D_3\) root. They also imply that the horizontal periodic correction is constant, say \(t_i\), on each layer. Here is a direct check of the latter fact. In the finite horizontal quotient of \(D_3\), a nonconstant character is nontrivial on at least one of the basis directions \(p_1=(1,1,0),p_2=(1,0,1),p_3=(0,1,1)\). For each direction on which it is nontrivial, the horizontal Fourier coefficient of the velocity is perpendicular to that direction by the corresponding bar equation. For a basis direction on which it is trivial, subtract that direction from a nontrivial one; the difference is again a root, and the character is nontrivial there. The coefficient is perpendicular to the difference and to the nontrivial direction, hence to the omitted basis direction as well. It must vanish. This argument allows any horizontal finite-index period.

Let \(m_i'\) be the mean of the vertical periodic correction on layer \(i\). For a contact with offset \((w,h_i)\) between layers \(i,i+1\), take the mean of its bar equation over the horizontal quotient. The offset induces a bijection of the two layer site sets, so the result is

\[
 w\cdot \left[h_i(A_{h4}+A_{4h}^{\mathsf T})+t_{i+1}-t_i\right]
 +h_i\left(h_i A_{44}+m_{i+1}'-m_i'\right)=0 .
\]

For one gap, the differences of the contact offsets span three-dimensional horizontal space. Both terms must therefore vanish separately. Sum the resulting equations for the differences of \(t_i\) and \(m_i'\) over one vertical period. It follows that \(A_{h4}+A_{4h}^{\mathsf T}=0\), \(A_{44}=0\), and the horizontal correction is constant across all layers. Now the individual cross-gap equations force equality of the vertical corrections along every cross contact. That graph is connected as above, so the vertical correction is constant as well. This proves that every such velocity is a rigid motion. The volume-nonincreasing feasible configurations are locally isolated modulo rigid motions by the finite-dimensional normalization argument (take a polar gauge for the affine deformation and remove translations before taking a limit). This establishes strict jamming of every periodic word for every finite-index period, not only when one particle per layer is permitted to move.

## A stationary ergodic ensemble with large ball-count variance

Use the equilibrium two-sided renewal process with gaps \(1,H\) drawn independently with probabilities \(1/2,1/2\). Equivalently the gap containing zero is length-biased and the origin is uniform inside it; all subsequent and preceding gaps are ordinary independent draws. Independently choose a uniform initial horizontal translation in \(\mathbb R^3/D_3\). Successive horizontal origins are shifted by the rule of the marked gaps. This is stationary: recentering vertically changes the index and adds a translation determined by the vertical marks to the independent Haar horizontal origin. It is ergodic under translations: a horizontally invariant event is independent of the torus origin, and vertical invariance then reduces to the marked iid renewal suspension, which is ergodic because the underlying iid shift is. Thus the construction does not use a mixture of crystals of different global densities.

Let \(N(R)\) count centers in a four-ball of radius \(R\). Conditional on the vertical renewal process, Haar averaging gives

\[
 Y_R:=\mathbb E[N(R)\mid (y_i)]
 =\frac{v_3}{2}\sum_i (R^2-y_i^2)_+^{3/2},
\]

where \(v_3\) is the volume of the unit three-ball, and \(1/2\) is the density of \(D_3\). For example, this follows by summing the three-dimensional cross-section indicator over lattice points and integrating over a fundamental cell. Horizontal registry has no effect on this conditional expectation.

Index the first positive renewal by \(y_1\in[0,H]\). The gaps to its right are independent ordinary draws, independent of \(y_1\) and everything before it. For any of the first \(\lfloor R/(8H)\rfloor\) gaps to its right, hold the other gaps fixed and switch this gap from \(1\) to \(H\). All subsequent heights translate positively by the fixed \(H-1\) and all earlier heights stay unchanged. The summand is decreasing for positive height. There are at least \(c_1R\) subsequent points originally in \([R/4,R/2]\) because the gaps are bounded by \(H\). Throughout their translations the derivative magnitude of \((R^2-y^2)^{3/2}\) is at least \(c_2 R^2\). Thus the switch decreases \(Y_R\) by at least \(c_3R^3\), uniformly in the other gaps and for all sufficiently large \(R\).

For each such independent fair gap \(G\), this yields \(\operatorname{Var}(\mathbb E[Y_R\mid G])\ge c_4 R^6\). The centered functions of distinct independent gaps are mutually orthogonal in \(L^2\); their variances therefore sum to at most \(\operatorname{Var}(Y_R)\). Finally the law of total variance gives

\[
 \operatorname{Var}(N(R))\ \ge\ \operatorname{Var}(Y_R)\ \ge\ c_5 R^7.
\]

In dimension four, hyperuniformity would require \(o(R^4)\) for spherical windows. This is a strict failure of hyperuniformity in the paper's number-variance test. The source audit records the exact independent mathematical follow-up and the limits of the prior-art screen. The construction and proof here were produced by hand in this chat, with neither computational witness search nor independent verification.
