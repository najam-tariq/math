# Counterexample to Serre's weakening of the Čech cover hypothesis

December 5, 2026 UTC. Solo pen-and-paper construction and check. Target: [Serre, *Faisceaux algébriques cohérents*, Ann. Math. 61 (1955), §29 Remark (1), printed p. 222](https://www.college-de-france.fr/media/jean-pierre-serre/UPL5435398796951750634_Serre_FAC.pdf#page=27), DOI 10.2307/1969915. See the [exact source admission](20261204-new-1001-serre-fac-cover-source.md) and the [separate audit and prior-art screen](20261205-ten-distinct-papers-serre-pair-block-audit.md).

**Theorem.** There is a Hausdorff topological space \(X\), a constant sheaf \(F=\underline{\mathbb Z}\), and an open cover \(\mathfrak U\) that satisfies Serre's exact condition
\[
 \varinjlim_{\mathfrak V}H^q(\mathfrak V|U_s,F)=0
 \quad\text{for each nonempty finite original intersection }U_s,\quad q>0
 \tag{b'}
\]
where \(\mathfrak V\) consists of global covers of \(X\). Nevertheless
\[
 H^3(\mathfrak U,F)=0,\qquad \check H^3(X,F)\ne0 .
\]
So the canonical map in the conjecture is not surjective. The construction uses one ordinary Euclidean block for each pair of points in an uncountable set. Two distinguished opens retained in the same block create a class; each enlarged original-cover member sees only redundant versions of that pair of opens, after a permissible refinement.

## The five open regions in a block

Let \(D=\{x\in\mathbb R^2:\|x\|<2\}\), \(Y=D\times(-3,3)\), and
\[
 A=\{1<\|x\|<2\}\times(-3,3),\qquad D(J)=A\cup(D\times J)
\]
for a nonempty open interval \(J\subset(-3,3)\). Put
\[
 B=D((1,3)),\quad C=D((-3,-1)),\quad
 B^+=D((-1/2,3)),\quad C^+=D((-3,1/2)),\quad
 A^+=D((-1/2,1/2)).
\]
Every \(D(J)\) deformation retracts onto the disk at any chosen height in \(J\), by moving only in the height direction. \(Y\) is contractible and \(A\) is homotopy equivalent to a circle. The identities used below are
\[
 B\subset B^+,\quad C\subset C^+,\quad
 B\cap C=B^+\cap C=B\cap C^+=A,\qquad B^+\cap C^+=A^+ .
 \tag{1}
\]

There are arbitrarily fine global covers \(\mathfrak R\) of \(Y\) whose restrictions to \(Y,A\), and every displayed \(D(J)\), are good covers simultaneously. Use products of open vertical intervals with either centered disks of radius less than \(1\), or polar rectangles away from the origin (radial interval and angular arc of length less than \(\pi\)). These sets form a basis. An intersection involving a polar rectangle is a product of radial, angular and vertical intervals if nonempty: for angular intersections, the shorter arc between any two common points lies in every participating arc. Centered disks just impose another radial bound. Cutting such a product by \(D(J)\) imposes the alternative \(\|x\|>1\) or \(z\in J\); in the radial/height coordinates it is a union of two rectangles that intersect whenever both are nonempty. It is then star-shaped, and it is a rectangle if one part is empty. An intersection of centered disks only is wholly at radius less than \(1\), so it meets no \(A\) and \(D(J)\) just restricts its height. This proves the good-cover property for all finite intersections in each restriction. Thus \(H^{>0}(\mathfrak R|D(J),\mathbb Z)=H^{>0}(\mathfrak R,\mathbb Z)=0\), whereas \(H^1(\mathfrak R|A,\mathbb Z)\cong\mathbb Z\) by the good-cover comparison, compatibly with refinements by such boxes.

## The fixed-open calculation on a block

For a cover \(\mathfrak T\) of a space and an extra indexed open member \(E\), forgetting \(E\) gives the surjection of alternating Čech cochain complexes from \(\mathfrak T+E\) to \(\mathfrak T\). The kernel in degree zero is \(\Gamma(E,F)\), and in degree \(j\ge1\) is \(C^{j-1}(\mathfrak T|E,F)\), by keeping the cochain tuples containing the distinguished label for \(E\). Its differential is the augmented Čech differential up to sign. Its cohomology in degrees zero and one is zero by separation and gluing. In degree \(j\ge2\) it is \(H^{j-1}(\mathfrak T|E,F)\). This calculation and the long exact sequence are natural when refining the ordinary members and keeping the distinguished member and its label fixed.

Let \(\mathfrak R\) be a box cover as above. The covers \(\mathfrak R+B\) and \(\mathfrak R+C\) have zero positive cohomology by this calculation. Adding \(B\cap C=A\) to \(\mathfrak R|C\) gives
\[
 H^2((\mathfrak R+B)|C,F)\cong H^1(\mathfrak R|A,F)\cong\mathbb Z .
\]
Adding \(C\) to \(\mathfrak R+B\) now gives
\[
 H^3(\mathfrak R+B+C,F)\cong H^2((\mathfrak R+B)|C,F)
 \cong H^1(\mathfrak R|A,F)\cong\mathbb Z.
 \tag{2}
\]
These are the long-exact-sequence maps, not merely abstract group isomorphisms: if both distinguished members are fixed, a box refinement sends a generator to a generator, by the natural good-cover identification on \(A\). With neither or just one distinguished member kept, the degree-three group is zero.

## The pair-block space and its cofinal global covers

Let \(I=\omega_1\), equipped here just with its well-order, and put a clopen copy \(Y_{ab}\) of \(Y\) at each unordered pair \(\{a,b\}\) with \(a<b\). In addition put a point \(e_a\) for each \(a\in I\). An open neighborhood basis at \(e_a\) consists of sets
\[
 N_{a,F_a}=\{e_a\}\cup
    \bigcup_{\substack{j=\{a,b\}\\ j\notin F_a}} T_{a,j},
 \tag{3}
\]
where \(F_a\) is a **finite** subset of the incident pairs and, inside \(Y_{ab}\) with \(a<b\), \(T_{a,ab}=B,\ T_{b,ab}=C\). All block opens have their usual topology. These prescriptions define a basis: two different exceptional neighborhoods intersect only inside their common block, and the same label's neighborhoods intersect by taking the union of their finite omissions. Every block is also closed, as an exceptional point can omit that one block. Two different exceptional points can be separated by omitting their common block, and the other separation cases use the clopen blocks. Thus \(X\) is Hausdorff.

Use the original cover \(\mathfrak U\) consisting of every whole block and the opens
\[
 U_a=\{e_a\}\cup\bigcup_{j=\{a,b\}}T^+_{a,j},
\]
where \(T^+_{a,ab}=B^+\) and \(T^+_{b,ab}=C^+\) for \(a<b\). They are open because they contain \(N_{a,\varnothing}\) at their exceptional point.

Use as global refinement stages the covers consisting of one chosen \(N_{a,F_a}\) for each \(a\) and of independent box covers \(\mathfrak R_j\) inside all blocks. The stages are directed: union the finite omission sets separately at each \(a\) and take independent common box refinements in each block. Refinement maps send the exceptional label \(a\) to the same label and map ordinary boxes to their ordinary parents. They are cofinal among **all open covers of \(X\)**: choose a basic neighborhood inside a member at each \(e_a\), and refine the given cover on each block by boxes. Serre's refinement maps on cohomology are independent of the parent assignments.

For these covers, any intersection involving two distinct cover labels contains no exceptional point and is contained in at most one block: distinct exceptional labels share only their pair block, and any ordinary member is in one block. Consequently the Čech complexes in degrees at least one are products of the block complexes in those degrees, with the same differentials in that range. For cohomological degree \(q\ge2\) this is enough to split the cohomology as the product of the block groups, by both the cocycle and the incoming coboundary calculation. The same reasoning holds in degrees at least one when the covers are restricted to \(U_a\), using \(U_a\cap Y_j\) as the block domains there, and for the original cover.

## Verification of (b′) on every original intersection

For an intersection contained in a single block, its nonempty possibilities are \(Y,B^+,C^+,A^+\). This includes \(U_a\cap U_b=A^+\) in their shared block; three distinct exceptional labels have empty intersection. In the global stage family, omission of that one block by its two endpoint neighborhoods is cofinal for this test. Only the ordinary box cover then remains on the fixed intersection, and it induces a good cover of a contractible open set, with zero positive cohomology. This argument uses global refinements rather than assuming cofinality of arbitrary intrinsic covers.

It remains to test \(U_a\) itself. Start at any stage. For each block in the finite omission list \(F_a\), shrink its other endpoint's neighborhood to omit that block as well. These are permissible global refinements, and the resulting stages are cofinal for the test on this fixed \(U_a\). Now on an incident block where label \(a\) is absent, both labels are absent and the cover on \(U_a\cap Y_j\) is just the good box restriction. On a block where \(a\) is retained, its extra member on that domain is \(B\) or \(C\), acyclic for the restricted box cover; the other exceptional member, if retained, contributes only \(A\), by (1). This \(A\) is already contained in the retained member for \(a\), so adding that label does not change the cover cohomology: forgetting it leaves a subcover and the reverse refinement sends it to that containing member. Thus all block groups on \(U_a\) vanish in positive degrees after these refinements. The product observation proves the desired vanishing in degrees \(q\ge2\).

For \(q=1\) separately, a cocycle on the restricted cover has a primitive on each block. When an incident block is retained in \(N_{a,F_a}\), the coordinate of its primitive for that label is constant on \(B\) or \(C\), which is connected. Subtract that integer from the primitive on *all* members of that block, using the constant section on the block domain \(B^+\) or \(C^+\). This leaves its differential unchanged and makes its coordinate for label \(a\) zero. There is only one restricted member containing \(e_a\), so the zero sections glue to the zero section on that member, including the point \(e_a\). All other members of the restricted cover lie in one block. The adjusted primitives therefore give one primitive on the restricted cover. This proves degree-one vanishing as well. Repeated original labels do not change the intersection. We have checked (b′) for all the nonempty tuples in Serre's convention.

## Failure of the conclusion

On each block the original restricted cover includes the full block as a member, so its alternating cohomology in positive degrees vanishes. The product calculation in degrees \(q\ge2\) yields \(H^3(\mathfrak U,F)=0\).

In contrast, the cofinal stages with (3) have degree-three group equal to one copy of \(\mathbb Z\) for each pair \(j=\{a,b\}\) retained **by both** endpoint neighborhoods, in a product over these pairs, by (2). Refinements retain the coordinate unchanged (using the common orientation of the circles in the blocks) when both labels remain there, or drop it when one disappears. In particular take the class with coefficient \(1\) in every block at a stage with all \(F_a=\varnothing\). No refinement kills it. To see this, fix distinct \(a_1,a_2,\ldots\), and pick \(b\) outside this countable set and outside the countable union of their finite omitted neighbor lists. Then every \(a_i\) retains \(\{a_i,b\}\), and \(b\) omits at most finitely many of these pairs. At least one copy of the generator survives at that stage. Cofinality rules out death under any other global refinement. This is a nonzero element of ordinary \(\check H^3(X,F)\).

Equivalently the full degree-three group here is the product \(\mathbb Z^{[I]^2}\) modulo the subgroup of families whose support can be covered by assigning each point finitely many of its incident edges. Indeed every later-stage family extends by zero to the initial product and its class is zero exactly when a further stage omits at least one endpoint of each edge in its support. The constant family \(1\) does not belong to this subgroup. This identifies the exact failure: all local limits in (b′) vanish, but the global comparison is not surjective.
