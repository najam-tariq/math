# A smooth strongly convex objective with infinitely many Nelder–Mead reflections

December 6, 2026 Pacific (December 7 UTC). Solo hand construction for the [admitted Gao–Han conjecture](20261207-phase-d-frontier-ten-gao-han-admission.md), §2 after Example 2.3, DOI [10.1007/s10589-010-9329-3](https://doi.org/10.1007/s10589-010-9329-3). The ordinary three-dimensional method, starting at a regular tetrahedron, makes a reflection at every iteration on the objective constructed here. All decision inequalities are strict. Every simplex remains congruent to the initial tetrahedron.

## Encode the geometrically allowed moves

Take vertices \(v_0=0\) and \(v_1,v_2,v_3\) with
\[
\langle v_i,v_i\rangle=1,\qquad
\langle v_i,v_j\rangle=\tfrac12\quad(1\le i\ne j\le3).
\]
These are linearly independent by their positive definite Gram matrix, and all edges including those from \(0\) have length one. Let \(R_i\) be reflection in the face opposite \(v_i\), \(i=1,2,3\). It fixes \(0\) and both \(v_j\) for \(j\ne i\). In a regular simplex the orthogonal foot of a vertex on the opposite face is the centroid of that face, so this operation is exactly the Nelder–Mead reflection with coefficient one. One can also read this directly from the Gram matrix: the vector \(v_i-(v_j+v_k)/3\) is perpendicular to \(v_j,v_k\). Whenever the frame is \(Q\), operation \(i\) changes it to \(QR_i\) and changes only the point in slot \(i\). We never move slot 0.

Put \(A=R_1R_2\), \(B=R_1R_3\). These are rotations about the distinct axes through \(v_3\) and \(v_2\), respectively. Both have irrational angle modulo \(2\pi\). To check this without a geometry convention for the sign of the angle, the two unit face normals have inner product of magnitude \(1/3\), so the cosine of the rotation angle is \(2/9-1=-7/9\). If this angle were a rational multiple of \(2\pi\), then twice its cosine would be a rational algebraic integer, hence an integer; it is \(-14/9\). Consequently arbitrarily late positive powers of \(A\), and likewise of \(B\), are dense in the respective circles of rotations about their axes.

For any nonbacktracking sequence of these face moves (successive labels are different), **every introduced point is new**. Write each vertex as an affine vector in the original basis of four simplex vertices. Let the exact denominator be the least power of 3 which clears all four entries of that vector. The \(k\)-th introduced point has exact denominator \(3^k\): for the first move at least one entry has denominator 3, and at a later move the preceding new point is retained and is the unique point of exact denominator \(3^{k-1}\). The new affine vector is \(-1\) times the old worst vector plus \(2/3\) times each of the other three. The term from the preceding new point has at least one numerator not divisible by 3 at denominator \(3^k\), and no other term can cancel it modulo 3. This also shows that for every finite word all its vertices have rational affine coordinates; the initially supplied sphere vertices have denominator 1.

## Choose an infinite word with isolated visited points

Let \(\mathcal A,\mathcal B\) denote the full circles of rotations about the axes of \(A,B\). Define the closed subset of the sphere
\[
\mathcal C=\mathcal A v_1\ \cup\ \mathcal A v_2\ \cup\ \mathcal B v_1\ \cup\ \mathcal B v_3.
\]
All points introduced by a block \(A^k\) started at frame \(Q\) lie in \(Q(\mathcal A v_1\cup\mathcal A v_2)\). In particular the intermediate first reflection of each pair is covered: \(R_1v_1=Av_1\) since \(R_2v_1=v_1\), while the second reflection introduces \(A v_2\), in that pair's coordinates. The same argument holds for positive powers of \(B\).

Enumerate as \(z_1,z_2,\ldots\) all unit vectors with rational affine coordinates in the original tetrahedron. Set \(E_j=\{Q\in SO(3):z_j\in Q\mathcal C\}\). Each \(E_j\) is closed and nowhere dense: the evaluation \(Q\mapsto Q^{-1}z_j\) is an open map onto the sphere, and \(\mathcal C\), a finite union of circles, has empty interior. This enumeration is of a fixed rational set, not an enumeration of candidate objectives or algorithmic runs.

Construct a nested sequence of closed orientation balls \(D_j\) centered at \(Q_j\), with \(Q_0=I\), by the following rule. At stage \(j\), append the three blocks \(A^{k_j}B^{\ell_j}A^{m_j}\), with all exponents at least \(j\). Require the endpoint frame \(Q_j\) to be in \(\operatorname{int}D_{j-1}\setminus E_j\), and require the *net rotations* of all three blocks individually to be within \(2^{-j}\) of identity. Choose \(D_j\) of positive radius at most \(2^{-j}\) contained in this same open set. These instructions can be met with arbitrarily small tolerances on the net rotations:

* Write \(A(s),B(t)\) for the continuous one-parameter rotations about the two axes. With \((s,t,u)\) all sufficiently small, \(Q_{j-1}A(s)B(t)A(u)\) lies inside \(\operatorname{int}D_{j-1}\). This three-parameter image contains an open set, even with arbitrarily small angle bounds. At \((0,t,0)\), \(t\ne0\) small, the three derivatives under translation back to the identity have generating axis vectors \(a,b,B(t)a\). Their determinant is nonzero: \(a,b\) are independent and the component of \(B(t)a\) normal to their span is a nonzero multiple of \(\sin t\).
* Choose such a product outside \(E_j\), shrinking to angle neighborhoods on which the strict conditions persist. Positive powers of the two irrational rotations in every tail are dense, so choose the exponents in those neighborhoods. These open-interval choices, or the first positive triple satisfying the specified open conditions in order of increasing sum, define the blocks by hand without a numerical search.

The nested balls have one limiting frame \(Q_\infty\) which avoids every \(E_j\). The starting frames of the individual three blocks also tend to \(Q_\infty\), since their net changes from \(Q_{j-1}\) tend to zero. It follows that every accumulation point of the infinite set of introduced vertices belongs to \(Q_\infty\mathcal C\). None of the finitely visited points, including the three initial sphere vertices, belongs to this set: each has rational affine coordinates, and \(Q_\infty\) avoids its corresponding \(E_j\). Thus every point of the visit set has **positive distance from all the other visited points together**. In particular the construction does not assign contradictory costs at repeated points or impose a discontinuous value at any finite visit. As a direct check of the nonperiodic requirement, the word uses label 3 in each \(B\) block and has gaps of unbounded length between such blocks due to the exponents of \(A\) tending to infinity.

## Realize every move with one strongly convex objective

Each movable slot is replaced infinitely often. Index all sphere points, initial and introduced, by their expiration index: \(P_k\) is the particular vertex to be replaced at iteration \(k\), starting at 1. Each point has exactly one expiration, because there are no repeated visits and each position is eventually replaced. The current vertex to be replaced has earlier expiration than the other movable vertices. The newly introduced vertex has expiration strictly **later** than iteration \(k+1\): the very next move is at another slot. That next departing vertex is present already and has the second earliest expiration. This elementary order check is essential; assigning values simply by order of arrival would have forced a periodic round-robin.

For each \(k\), take
\[
r_k=\tfrac15\min\big(1,\inf_{\ell\ne k}\|P_k-P_\ell\|\big)>0 .
\]
The open balls of radii \(r_k\) are disjoint, exclude the anchor \(0\), and no ball contains another visited point. Fix a nonnegative smooth unit-ball bump \(\phi\) with \(\phi(0)=1\). For example choose \(C_j\) at least one plus the largest supremum of its coordinate derivatives through order \(j+2\), and use
\[
a_k=2^{-k-2}\min_{1\le j\le k}\frac{r_j^{\,j+2}}{C_j},\qquad
 f(x)=\|x\|^2+\sum_{k\ge1}a_k\phi\!\left(\frac{x-P_k}{r_k}\right).
\]
The amplitudes are positive and strictly decrease. For each fixed derivative order the tail of the series converges uniformly by the factor \(2^{-k-2}\). In particular the absolute value of each Hessian entry of the added term is at most \(\sum_{k\ge1}2^{-k-2}=1/4\). Its operator norm is at most \(3/4\), so \(D^2f\ge (2-3/4)I\). This confirms smooth strong convexity even at the accumulation set; no differentiability there is assumed from the existence of disjoint balls alone. Finally \(f\ge \|x\|^2\), so every sublevel set is bounded.

At every visited sphere point \(P_k\) the value is exactly \(1+a_k\), and at the permanent anchor it is zero. At step \(k\) the selected slot is thus the unique worst vertex. Its reflection lands at the prescribed new vertex, whose expiration is larger than the expiration \(k+1\) of the current second-worst vertex. Its value is strictly **greater** than the best value zero and strictly **less** than the second-worst value. The ordinary algorithm therefore takes the reflection directly, without even testing an expansion. This verifies the induction from the original tetrahedron. It does not use any tie rule, unusual shrink parameter or restart. The regular volumes and diameters remain constant, giving a strict violation of the finite-reflection assertion even on a \(C^\infty\) strongly convex coercive function.

One can make the permanent best vertex genuinely nonstationary if desired. Pick a smooth cutoff \(\zeta\) equal to one near 0 and zero outside the ball of radius \(1/4\), and add \(\tau x_1\zeta(x)\) for a nonzero \(\tau\) whose magnitude makes its Hessian operator norm less than \(1/4\). All tested values at the anchor and on the unit sphere stay exactly the same. The Hessian is still bounded below by the identity, the perturbation is compactly supported, and now \(\nabla f(0)=\tau(1,0,0)\ne0\). Thus the infinite run does not require supplying the minimizer as a vertex.

**Provenance.** Gao–Han Example 2.3 supplies the neighboring idea of finitely many reflections about two fixed anchors; one fixed anchor, the independent axes, countably avoided limiting circles, the exact denominator certificate and the expiration-order objective are the hand construction here. Irrational two-vertex alternation alone does not give the witness. See the [admission and prior-art comparison](20261207-phase-d-frontier-ten-gao-han-admission.md). No computational witness search, proof compiler, independent verification or assertion of world priority.
