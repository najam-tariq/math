# A disconnected local minimum of Olfati-Saber's aggregate flocking energy

December 5, 2026. Solo construction and pen-and-paper proof. This disproves [Conjecture 1, printed p. 408](https://hal.elte.hu/~vicsek/downloads/papers/flocking_tac06-engineering.pdf#page=8), of [Olfati-Saber 2006](https://doi.org/10.1109/TAC.2005.864190). See the [separate source, citation and independent follow-up receipt](20261205-phase-c-harder-ten-olfati-saber-connectivity-admission.md) and the [separate audit](20261205-phase-c-harder-ten-olfati-saber-connectivity-audit.md). The witness is a 30-point triangular-lattice ring around one isolated point in the plane. The ring is rigid before quadratic confinement is added. Small *positive* confinement moves its local minimum inward but cannot close the gap to its center.

## Parameters and the two intended components

Write \(f(s)=\sqrt{1+s^2}-1\), the original scalar sigma norm at \(\epsilon=1\). Set the desired distance \(d=1\), the cutoff \(r=11/10\), and the published pair-force parameters \(a=b=1,\ h=99/100\). With the bump \(\rho_h\) of Eqs. (10), (15)–(16), the contribution of an unordered pair at Euclidean distance \(s\) is
\[
w(s)=\int_{f(1)}^{f(s)}
       \rho_h(t/f(r))\,\frac{t-f(1)}{\sqrt{1+(t-f(1))^2}}\;dt .
\]
Thus \(w(1)=0\), \(w(s)>0\) for \(s\ne1\), and \(w\) is constant for \(s\ge r\). The sign of the integrand on each side of \(f(1)\) establishes the first two assertions, including when the integral is reversed. The exact aggregate potential in (35) is \(U_\lambda=\sum_{i<j}w(\|q_i-q_j\|)+\lambda J(q)\), where \(J(q)=\frac12\sum_i\|q_i\|^2\) in the centered frame.

Take \(e_1=(1,0)\), \(e_2=(1/2,\sqrt3/2)\) and let \(p=(p_i)_{i=1}^{30}\) be all the lattice points \(i e_1+j e_2\) with
\[
2\le \max(|i|,|j|,|i+j|)\le3.
\]
The inner and outer hexagon boundaries have 12 and 18 points, and the entire ring has centroid zero by central symmetry. Each point is at radius at least \(\sqrt3\): it lies outside the interior of the hexagon of circumradius two and apothem \(\sqrt3\). Every distance between distinct lattice points is either 1 or at least \(\sqrt3\), since squared distances are integers of the form \(i^2+ij+j^2\), which cannot equal 2 (they are 0 or 1 modulo three). The designated extra point is at the origin. It is separated from the whole ring by a strict gap to \(r\).

The triangular lattice decomposes into unit equilateral triangles. Both hexagon boundaries are unions of mesh edges, so the closed annulus between them is tiled by these triangles. Their union has the specified 30 vertices and has 30 triangles: the larger and smaller hexagons respectively have 54 and 24 unit triangles. The triangles are connected by edge adjacency. Indeed, a path in the interior of the annulus between any two triangle interiors can be chosen to avoid the finitely many vertices and cross edges one at a time. The triangle edges are among the unit-distance interactions of the ring, so the ring is connected.

## A certified positive feedback

Work first with the *centered* outer configurations \(y\), with \(\sum_i y_i=0\). Let \(\mathcal O=\{(Rp_i)_i:R\in\mathrm{SO}(2)\}\) and take the closed tube \(\operatorname{dist}(y,\mathcal O)\le \delta=1/1000\), in the stacked Euclidean norm. Each point is within \(\delta\) of its reference point under some common rotation. The adjacency stays the same because each distance changes by at most \(2\delta\). The orientation of each mesh triangle stays the same: its signed doubled area, initially \(\pm\sqrt3/2\), changes by at most \(4\delta+4\delta^2\) by expanding the determinant of two unit-edge vectors with perturbations of norm at most \(2\delta\).

Let \(W(y)\) be the sum of \(w\) over the unit-distance edges of the reference ring, omitting all constant nonedge contributions. Put \(\eta=\delta/200000\). On the tube boundary, at least one such edge has length differing from 1 by more than \(\eta\). Here is a quantitative rigidity check:

1. If all lengths differ by at most \(\eta\), the cosine rule gives \(|\cos\theta-1/2|<7\eta\) for every angle of every mesh triangle: in the formula \((x^2+y^2-z^2)/(2xy)\) each squared side and \(xy\) differ from 1 by at most \(3\eta\). The derivative of arccos over these cosine values has magnitude below \(10/7\). Every angle therefore differs from \(60^\circ\) by at most \(10\eta\) in radians.
2. Align one oriented edge by a rotation. Using the fixed triangle orientations and passing across common edges, the direction of any other mesh edge differs from its rotated reference by at most \(300\eta\): use at most 30 triangles, adding at most one angle error within each. Edge displacements then differ by at most \(301\eta\).
3. Match one vertex by a translation. Along simple paths of at most 29 mesh edges, every vertex is within \(9000\eta\) of this rotated and translated reference. Centering the two configurations removes the translation with at most another \(9000\eta\) per vertex. Consequently \(\operatorname{dist}(y,\mathcal O)<10^5\eta=\delta/2\), incompatible with the boundary.

For all active lengths \(s\in[1-2\delta,1+2\delta]\) the bump is identically one throughout the integration between \(f(1)\) and \(f(s)\). Indeed \(f'(s)>1/2\) from \(1-2\delta\) to \(r\), so \(f(r)-f(1+2\delta)>(r-1-2\delta)/2>f(r)/100\), using \(f(r)<1\). Thus \(f(s)<h f(r)\), and
\[
w(s)=\sqrt{1+(f(s)-f(1))^2}-1
\ \ge\ \frac{(s-1)^2}{12}.
\]
For the bound, \(|f(s)-f(1)|\ge |s-1|/2\), its absolute value is below 1, and \(\sqrt{1+v^2}-1=v^2/(1+\sqrt{1+v^2})\ge v^2/3\). The tube boundary therefore has \(W(y)>c:=\eta^2/12\).

Choose the explicit positive rational parameter \(\lambda=c/300\). At \(p\), \(W(p)=0\) and \(J(p)=\frac12\sum_i\|p_i\|^2\le135\), so \(W(p)+\lambda J(p)<c\). On the tube boundary \(W(y)+\lambda J(y)>c\). A minimizer \(y^*\) of \(W+\lambda J\) on this compact centered tube exists and is in its interior. This specifies a witness without requiring a numerical optimizer: take any point attaining that minimum. Its ring positions are distinct, and their graph is exactly the connected unit-neighbor graph of \(p\).

## Full local minimality, not only radial or centered stability

For an arbitrary small perturbation of the 31-point witness \((y^*,0)\), write the outer coordinates as \(y_i+\bar q\) with \(\sum_i y_i=0\) and write the extra coordinate as \(z\). The outer distances are unchanged by \(\bar q\), and all ring–extra distances remain strictly above \(r\) in a neighborhood of the witness. The nonedge terms of the exact \(V\) are therefore locally constant, and the full energy there is
\[
U_\lambda(q)=\mathrm{constant}
   +W(y)+\lambda J(y)
   +\frac{\lambda}{2}\bigl(30\|\bar q\|^2+\|z\|^2\bigr).
\]
The centered shape part is locally minimized at \(y^*\); the last terms are minimized at \(\bar q=z=0\). This proves local minimality against *all* planar perturbations, so also against the centered perturbations actually required by the original structural dynamics. The extra point has no neighbors; each outer point has radius at least \(\sqrt3-\delta>r\). Thus the proximity graph has exactly two components. This is a local minimum at positive feedback in the original potential, with strict distance margins and no reliance on ties, coincident points, or obstacles. The argument works for every \(0<\lambda\le c/300\).

It also yields an open set of initial states that cannot self-assemble: impose a small closed neighborhood of zero for \(\bar q,z\) and keep the centered outer shape in its closed tube. All graph gaps persist there. On its position boundary the potential exceeds its minimum by a positive amount: use the \(c\) bound on the shape boundary and the positive quadratic translation penalties on the other boundary parts. The nonincreasing structural energy \(U_\lambda+\frac12\|\dot q\|^2\) of the original model prevents sufficiently low-energy states in the interior from leaving it. This applies after intersecting with the centered position and velocity space, and shows why the disconnected local minimum matters beyond a single specially initialized trajectory.
