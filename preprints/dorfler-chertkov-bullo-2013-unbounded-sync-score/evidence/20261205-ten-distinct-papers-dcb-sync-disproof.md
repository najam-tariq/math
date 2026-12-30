# A synchronized network can have arbitrarily large linear stress

December 5, 2026. Solo hand counterexample to the bounded exact threshold conjecture of [Dörfler–Chertkov–Bullo, PNAS 2013, p. 2010](20261205-ten-distinct-papers-dcb-sync-admission.md). There are connected simple unweighted graphs of maximum degree three with bounded natural frequencies and locally exponentially stable frequency-synchronized states, all within an arc of length \(\pi/3\), for which \(\|L^\dagger\omega\|_{\mathcal E,\infty}\) grows like the square root of the number of vertices. On each sufficiently large graph of the family, a second frequency vector with the **same** scalar score has no synchronized state at all. Thus even allowing the proposed exact threshold to depend on the graph does not repair it; allowing it to vary by instance still forces it to be unbounded on the stable instances. See [separate scope and prior-art audit](20261205-ten-distinct-papers-dcb-sync-audit.md).

## 1. An explicit strictly cohesive solution

Fix an integer \(k\ge1\), and put \(\ell=3k+2\). Take two complete binary trees, each with \(M=2^h\) leaves, where \(M\) is the least power of two with \(M\ge\ell\). Let their roots be \(u,v\). Connect each left leaf to the right leaf with the same binary address by a path of length \(\ell\); these paths are internally disjoint. Add one edge \(uv\). Every edge has coupling weight 1. Orient the left tree away from its root, the right tree toward its root, all paths left to right, and \(uv\) from \(u\) to \(v\). Write the incidence matrix as \(B\), with \(+1\) at the tail and \(-1\) at the head, and \(L=BB^{\mathsf T}\). The graph is simple, connected and of maximum degree three; it has
\[
 n=2(2M-1)+M(\ell-1)=M(\ell+3)-2
\]
vertices.

Give all tree vertices phase zero. On each connecting path use successive phase drops
\[
 0,\ \underbrace{a,a,-2a,\ \ldots,\ a,a,-2a}_{k\text{ triples}},\ 0,
 \qquad a=\pi/6.
\]
Their sum is zero, so both endpoint phases agree with the tree phases and all phases lie in \([-\pi/3,0]\). Write \(y=B^{\mathsf T}\theta\), \(f=\sin y\) entrywise, and **define** the natural frequency vector \(\omega=Bf\). Its sum is zero. It vanishes at all tree vertices because the first and last path flows are zero and all other incident true flows are zero. At an internal path vertex it is a difference of successive entries from \(\{0,1/2,-\sqrt3/2\}\), so \(\|\omega\|_\infty\le(1+\sqrt3)/2<3/2\), independent of graph size.

In the zero-mean rotating frame the original first-order model is \(\dot\theta=\omega-B\sin(B^{\mathsf T}\theta)\), for which the indicated phases are an equilibrium. Its Jacobian is \(-B\operatorname{diag}(\cos y)B^{\mathsf T}\); every cosine is at least \(1/2\). Connectedness implies strict negative definiteness on the orthogonal complement of common rotations, so the synchronization orbit is locally exponentially stable. This is a strict interior state satisfying the paper's notion of phase cohesion (and even the stronger common-arc condition). Small perturbations of the zero-sum frequency vector or edge weights preserve a strictly cohesive stable equilibrium by the implicit function theorem after fixing the common phase. The explicit family itself needs no perturbation.

## 2. The linear score on that same solution

Let \(x=B^{\mathsf T}L^\dagger\omega\) be the paper's linear edge differences, with exact divergence \(Bx=Bf\). Write \(D=x_{uv}\) and
\[
 S=\sum_{e\text{ on one connecting path}} f_e=k(1-\sqrt3/2)>0.
\]
All permutations of binary addresses induced by simultaneous rooted tree automorphisms preserve the forcing and topology, so they preserve the unique zero-mean linear potential. In particular, all edges at each tree level have the same linear flow and all connecting paths have identical linear flow profiles.

At the root \(u\) the external injection is zero, so the total linear flow into the left tree, read with the chosen orientation, is \(-D\). At each level \(j\), this total splits into \(2^j\) equal flows \(-D/2^j\). The same values occur on the right tree along the path from its leaf towards \(v\). On each connecting path \(x-f\) is constant, since \(Bx=Bf\) at its internal vertices. At each leaf that constant equals \(-D/M\), because the adjacent tree edge has that flow and the adjacent true path flow is zero. Now sum the exact potential drops along a full route through both trees and any one path from \(u\) to \(v\). As it is a gradient its sum equals the direct drop \(D\), giving
\[
 D=S-D\left(2\sum_{j=1}^h2^{-j}+\frac{\ell}{M}\right),
 \qquad D=\frac{S}{1+2(1-1/M)+\ell/M}\ge\frac{k(1-\sqrt3/2)}4.
\]
Thus \(\|L^\dagger\omega\|_{\mathcal E,\infty}\ge D\to\infty\). For large \(k\) it equals \(D\): the other tree drops have magnitude at most \(D/2\), while each path drop has magnitude at most
\[
 \sqrt3/2+D/M \le \sqrt3/2+(1-\sqrt3/2)/3<1.
\]
The first inequality uses \(D\le S\) and \(M\ge3k+2\). With \(\ell\le M<2\ell\), \(n=\Theta(k^2)\), giving a score of order \(\sqrt n\). That growth order is sharp for unweighted graphs of maximum degree three among synchronized states: \(B^{\mathsf T}(BB^{\mathsf T})^\dagger B\) is an orthogonal projection, so \(\|x\|_\infty\le\|x\|_2\le\|f\|_2\le\sqrt{|\mathcal E|}\le\sqrt{3n/2}\). The strict cohesive examples therefore attain the largest universal growth order. For any proposed finite universal upper bound on the constant, a sufficiently large member of the family violates that bound even in an open neighborhood of the constructed frequency vector.

## 3. A same-graph comparison rules out a graph-specific scalar threshold

Use any member for which \(D>1\), for instance \(k=32\), since \(\sqrt3<7/4\). Pick a vertex \(w\), for example a path interior vertex of degree two. Set \(\omega'=L(D e_w)\), where \(e_w\) is the coordinate vector. This new forcing also has sum zero, and \(L^\dagger\omega'\) differs from \(D e_w\) only by a constant. Its scalar score is exactly \(D\), the same as for the synchronized instance above. But at vertex \(w\) its value is \(D\deg(w)>\deg(w)\), whereas a synchronized solution must have common frequency zero and be able to balance that injection by a sum of \(\deg(w)\) sines, each at most 1. No solution exists in any winding class, cohesive or otherwise. Thus no comparison \(\|L^\dagger\omega\|_{\mathcal E,\infty}<c(G)\) can be exact even on these individual graphs. This argument does not require the companion's frequencies to meet the uniform \(3/2\) bound of the synchronized family; the proposed criterion is for arbitrary frequencies.

The two conclusions use the same finite graph construction and count once. The unbounded sequence refutes the affirmative upper-bound clause regardless of whether a putative threshold depends on graph or forcing direction. The same-score comparison rules out exact tests by a fixed threshold after the graph is known. The proof does not make a claim about the nominal random network ensemble or about basins of attraction beyond local stability. Hand checked; no automated witness search, independent verification, or world-priority claim.
