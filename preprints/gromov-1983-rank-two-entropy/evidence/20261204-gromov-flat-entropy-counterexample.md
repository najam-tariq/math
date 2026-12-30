# Fixed-volume product metrics refute Gromov's higher-rank entropy bound

2026-12-04. Pen-and-paper proof. The [exact p. 98 conjecture and dated citation receipt](20261204-gromov-flat-entropy-source.md) require a positive lower bound for \(\mathrm{ent}_k V\,(\mathrm{Vol}\,V)^{k/n}\). The following family has \(n=5\), \(k=2\), unchanged ambient volume, one fixed target \(V_0\), and entropy tending to zero. No powered or numerical witness search was used.

## 1. One manifold, one target, and a volume-preserving metric family

Take a closed oriented hyperbolic surface \((S,g_S)\) of genus two (for example, the standard opposite-side identification of the regular hyperbolic octagon of angle \(\pi/4\)) and a closed oriented hyperbolic three-manifold \((M,g_M)\) (for example, the [Seifert–Weber space](https://academic.oup.com/imrn/article/2022/9/6540/6027896)). Both metrics have curvature \(-1\). Fix \(V_0=(S\times M,g_S\oplus g_M)\). For each positive integer \(j\) set
\[
V_j=(S\times M,g_j),\qquad g_j=j^6g_S\oplus j^{-4}g_M,
\qquad f_j=\mathrm{id}:V_j\longrightarrow V_0.
\]
The map has degree one. The target is compact and nonpositively curved; its universal cover is \(\mathbb H^2\times\mathbb H^3\), a rank-two symmetric space with no isometric Euclidean factor. Indeed a nonzero parallel vector coming from a Euclidean factor would have a nonzero component in one negatively curved factor. The curvature of its plane with a perpendicular vector in that factor contradicts the parallel-vector curvature identity. Length scales are \(j^3\) and \(j^{-2}\); the five-dimensional volume scale is \((j^3)^2(j^{-2})^3=1\). Denote the common volume by \(V_*\).

## 2. Identify all the rank-two representatives and their volumes

Every nontrivial element of either factor lattice has a unique hyperbolic axis. The centralizer is infinite cyclic: a commuting element preserves the axis and its orientation, so restricts to a translation of the axis; the kernel is trivial by freeness, and translation lengths in this subgroup form a discrete subgroup of \(\mathbb R\) by proper discontinuity (use the orbit of an axial point). Thus every maximal abelian subgroup of rank two in the product is \(\langle\gamma\rangle\times\langle\eta\rangle\) for primitive axial elements in the two factors. To see this, project to the factors: each projection is abelian and hence cyclic or trivial; rank two forces both to be cyclic and maximality forces the full product of their primitive cyclic closures.

For \(A=\langle\gamma\rangle\times\langle\eta\rangle\), the pullback cover is the product \(X_A=(\mathbb H^2/\langle\gamma\rangle)\times(\mathbb H^3/\langle\eta\rangle)\) with the prescribed factor scales. It retracts, by perpendicular projection in each factor, onto its closed flat product torus \(T_A\) of the two axes. The retraction is 1-Lipschitz, so the flat torus realizes the generator of \(H_2(X_A;\mathbb Z)\) by a volume minimizer. More explicitly, the descended pullback of the flat torus area form calibrates it, with value its area on any representative of the generator.

No different compact minimal representative can add to the count. On either hyperbolic factor, let \(r\) be distance to the axis in the unscaled metric. The smooth axis-invariant function \(\cosh r\) has positive semidefinite Hessian, positive definite off the axis and with only the axial direction in its kernel on the axis. This follows from the axial polar metric \(dr^2+\cosh^2 r\,dz^2+\sinh^2 r\,d\Omega^2\): for \(r>0\) its Hessian eigenvalues in the radial, axial and normal-angular directions are respectively \(\cosh r\), \(\sinh r\tanh r\), and \(\cosh r\). The on-axis limits follow from the smooth normal expansion; the angular term is absent in dimension two. The function descends to the cyclic cover even when the deck translation has a rotational part, and multiplying the metric by a constant does not change the Hessian's positivity or kernel. Sum the two descended functions. Off \(T_A\) its Hessian has kernel of dimension at most one, so its trace on any two-plane is strictly positive there and nonnegative everywhere. On a compact minimal surface the integral of this trace is zero by the Laplacian identity, so it lies on \(T_A\). The same conclusion holds for a compact stationary rectifiable representative: apply the first variation to the function's gradient with a cutoff equal to one near the support and use the nonnegative tangential trace. Therefore the only generator representative in the count is the flat torus, up to choices that do not change its support. If finite-index rank-two subgroups are included by the wording of the count, the same proof on their covers gives covers of that same torus with the same projected image and no smaller area.

Let \(\ell_S(\gamma)\), \(\ell_M(\eta)\) be translation lengths in the original hyperbolic metrics. The volume in the cover, and the area of the projected minimal subvariety with its natural once-through parametrization, is
\[
\operatorname{Area}_{g_j} T_A=j\,\ell_S(\gamma)\ell_M(\eta).
\]
Even if projected area is interpreted as area of the geometric image, the value is unchanged: distinct laps do not occur for primitive closed geodesics, and their self-intersections have zero arclength (a tangential overlap would force the two local geodesics to agree and, by uniqueness, yield a repeated lap). Thus the product image has full area off the zero-area intersection sets. Possible coincidences between distinct images would only lower the count.

## 3. Uniform upper bound for the entropy

The original metrics have positive systoles \(\sigma_S,\sigma_M\). In each factor a primitive class with length at most \(L\) has a conjugate with axis meeting a fixed compact fundamental set: translate one point of the axis into that set. It then moves a fixed basepoint by at most \(L+2D\), for a constant \(D\) from the diameter of the chosen set relative to the basepoint. Lattice orbit points are uniformly separated and disjoint small balls around them fit in a hyperbolic ball of radius \(L+O(1)\). The volume formula for a hyperbolic ball shows the number of conjugacy classes is at most \(C_i e^{B_i L}\), with fixed constants \(C_i,B_i\) independent of \(j\).

Area at most \(t\) forces \(\ell_S\le t/(j\sigma_M)\) and \(\ell_M\le t/(j\sigma_S)\). Bounding the two primitive counts independently yields, for a constant \(C>0\) independent of \(j\),
\[
N_{V_j}(t)\le C_S C_M\exp\!\left(\frac t j\left[\frac{B_S}{\sigma_M}+\frac{B_M}{\sigma_S}\right]\right),
\qquad \mathrm{ent}_2 V_j\le C/j.
\]
In particular \(\mathrm{ent}_2 V_j\,V_*^{2/5}\to0\). This excludes every positive value of \(\mathrm{const}_5\), even if it is allowed to depend on the one fixed target \(V_0\). The examples refute the uniform lower bound actually conjectured on p. 98, without claiming zero entropy for an individual member of the family.

**Provenance and verification.** The unequal-factor scaling, all-cover representative check, and orbital counting bound were developed by hand in this native chat after locating the exact work. Standard hyperbolic geometry supplied the input manifolds and axis coordinates. No separate worker, numerical construction search, external publication, or formal kernel check. The [separate priority audit](20261204-gromov-flat-entropy-prior-art.md) states what was and was not found.
