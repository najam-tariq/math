# One fixed smooth datum defeats the Mumford–Shah crack-location prediction

December 5, 2026. Hand proof for the [exact large-fidelity support prediction in §7, printed p. 641](20261205-ten-distinct-papers-mumford-shah-admission.md) of the 1989 Mumford–Shah article. [Separate scope and prior-art audit](20261205-ten-distinct-papers-mumford-shah-support-prior-art.md). No claim about the different regularity conjecture or about the support of a limiting current.

**Theorem.** In the fixed rectangle \(R=(0,1)^2\) there is a fixed \(g\in C^\infty(\overline R)\) and a sequence \(\mu_j\to\infty\) such that, for \(\nu_j=2/\mu_j\), the infimum of
\[
E_g(f,\Gamma)=\int_{R\setminus\Gamma}(\lvert\nabla f\rvert^2+\mu_j^2(f-g)^2)+\nu_j\mathcal H^1(\Gamma)
\]
over the paper's finite-arc pairs with \(\Gamma\subset\{\lvert\nabla g\rvert^2\ge1\}\) is strictly larger than its unrestricted infimum. In particular no minimizing crack set is supported in the predicted region \(R_0=\{\lvert\nabla g\rvert^2>\nu_\infty\}\), since \(\nu_\infty=\mu_j\nu_j/2=1\). Even allowing equality in the support condition does not help. The proof uses ordinary unrestricted two-dimensional competitors; the auxiliary one-dimensional problems are bounds and a construction, never restrictions on the original problem.

## 1. The single datum and its test regions

Choose smooth cutoffs \(b,\chi,\gamma,\psi\), valued in \([0,1]\), with the following constant regions and supports:

- \(b=1\) on \([-1/2,1/2]\) and \(b=0\) outside \((-1,1)\);
- \(\chi=1\) on \([-2,2]\) and \(\chi=0\) outside \((-3,3)\);
- \(\gamma=1\) on \([-13,13]\) and \(\gamma=0\) outside \((-14,14)\);
- \(\psi=1\) on \([-1,1]\) and \(\psi=0\) outside \((-2,2)\).

Put \(c_j=2^{-j}\), \(r_j=2^{-j-10}\), \(\mu_j=r_j^{-2}\), \(h_j=\mu_j^{-6}\) and \(\eta_j=\exp(-\mu_jr_j/4)\). Define \(G\) by \(G(0)=0\) and
\[
 G'(x)=1+\sum_j\left[\eta_j b((x-c_j)/r_j)-\eta_j^3\gamma((x-c_j)/r_j)\right].
\]
The datum for all parameters is
\[
 g(x,y)=G(x)-2\sum_j\eta_j(x-c_j)\chi((x-c_j)/r_j)\psi((y-1/2)/h_j).
\]
All the \(x\) supports are disjoint. They accumulate only at \(x=0\). For every derivative order the summands and their derivatives tend uniformly to zero faster than any power of \(r_j\), since the inverse widths are powers of \(r_j^{-1}\) while \(\eta_j=e^{-1/(4r_j)}\). Extending by zero at the accumulation boundary therefore gives smooth sums (differentiate the extension inductively, using the same estimates after division by \(x\)). Both \(g\) and \(G\) are bounded by an absolute constant, and \(0<G'<2\).

Fix a large \(j\) and omit subscripts. Let \(J=(c-8r,c+8r)\), \(V=J\times(0,1)\). In \(J\), \(G'=1-\eta^3+\eta b((x-c)/r)\). On each buffer \(4r<|x-c|<12r\), \(g=G\) is affine with slope \(1-\eta^3\), strictly below one. On the whole open notch \(U=\{|x-c|<2r,\ |y-1/2|<h\}\), \(g_y=0\) and \(0<g_x=G'-2\eta\le1-\eta-\eta^3<1\). A crack set satisfying even the enlarged support condition therefore avoids both buffers and \(U\). All energy estimates below concern sufficiently large \(j\); constants denoted by \(C,c_0>0\) may change and are independent of \(j\).

## 2. Exact one-dimensional comparisons on the test interval

For this auxiliary problem, identify the ends of \(J\) with an additive shift: functions have twist \(\Delta G=G(c+8r)-G(c-8r)\), i.e. \(f(x+16r)=f(x)+\Delta G\) on a lift. Extend \(G\) by the same rule, so \(G'\) is smooth periodic. The one-dimensional energy is the analogous bulk integral plus \(\nu=2/\mu\) per cut. Denote its minimum for datum \(G\) by \(e_*\). This minimum exists: the number of cuts is bounded by the energy of \(G\) divided by \(\nu\); ordered cut lists on the circle are compact when collisions are allowed; optimized interval bulk energies are continuous in the endpoints, and a degenerate interval contributes zero. Continuity for a positive interval follows by affine rescaling and quadratic coercivity; an interval shrinking to a point has bulk energy at most \(\int G'^2\) on it. Deleting a duplicate cut strictly reduces its penalty. With no cuts the quadratic problem is solved with the twist and periodic derivative. In particular \(e_*\le\int_JG'^2\le4|J|\).

Here are the exact formulas used. If an interval \((a,b_0)\) between two adjacent cuts (on the lift) is optimized with no interior cut, let \(u\) be its Neumann fit and \(v=u'\). Then \(-v''+\mu^2v=\mu^2G'\) and \(v(a)=v(b_0)=0\). Inserting a cut at \(x\in(a,b_0)\) gives a bulk saving \(D\) and an absolute jump \(J_x\) in the new fitted function:
\[
 S_x=\coth(\mu(x-a))+\coth(\mu(b_0-x)),\qquad
 D=\frac{v(x)^2S_x}{\mu},\qquad J_x=\frac{|v(x)|S_x}{\mu}.
\tag{1}
\]
Indeed the two fit corrections satisfy \(w''=\mu^2 w\), derivative \(-v(x)\) at the cut and zero derivative at the other endpoint. Their traces at the cut are \(-v(x)\coth(\mu(x-a))/\mu\) and \(v(x)\coth(\mu(b_0-x))/\mu\). Stationarity of the split fit makes the saving its squared energy difference from the unbroken fit, given by the boundary term from \((ww')'=|w'|^2+\mu^2w^2\). If the circle was uncut before the insertion, \(v=u'\) instead solves the same equation periodically, and (1) holds with the constant \(S_x=2\tanh(8\mu r)\). In this case the correction on a lift of the newly cut interval of length \(16r\) has derivative \(-v(x)\) at both ends, so its endpoint values are opposite with absolute size \(|v(x)|\tanh(8\mu r)/\mu\). In all cases \(0\le v\le2\) by the maximum principle. On every final fitted interval the derivative also lies between zero and two.

All cuts of any optimal one-dimensional partition belong to \(\{|x-c|<r\}\). To see this, delete one optimal cut and call its gain on reinsertion \(D\). It is at least \(\nu\), and the cut location maximizes \(v(x)^2S_x\) between its neighbors. In the periodic uncut case \(S_x<2\) is constant, so at the maximum \(G'(x)\ge v(x)>1\). With two genuine neighboring endpoints after deletion, put \(l=\coth(\mu(x-a))\), \(s=\coth(\mu(b_0-x))\), \(w=s-l\), and differentiate in coordinate \(\mu x\). Then \(S_x'/S_x=w\), \(w'=s^2+l^2-2\). At a maximum of \(v\sqrt{S_x}\), \(v'=-wv/2\), \(v''\le(w^2/4-w'/2)v\). The differential equation gives \(G'\ge (1+w'/2-w^2/4)v=S_x^2v/4\), so \(D\ge2/\mu\) gives \(G'\ge(S_x/2)^{3/2}>1\). This also handles two original cuts by taking two lifts of the remaining cut as the interval ends. By construction \(G'\le1\) outside the bump.

Two quantitative consequences will be used:

1. **Omitting the bump costs energy.** Any slice partition with no cut in \((c-r,c+r)\) has excess at least \(\eta/(2\mu)\) above \(e_*\). First fit optimally for that partition. With no cut in this interval, comparison of its derivative on \([c-r/2,c+r/2]\) with the zero-Dirichlet solution for constant forcing \(G'=1-\eta^3+\eta\) gives
\[
 v(c)\ge(1-\eta^3+\eta)(1-\operatorname{sech}(\mu r/2))\ge1+\eta/2
\]
for large \(j\), since \(e^{-\mu r/2}=\eta^2\). In the previously cut case \(S_c>2\); in the uncut periodic case \(S_c=2\tanh(8\mu r)\). In both cases (1) shows that adding the cut at \(c\), including its price, strictly improves by at least \(\eta/(2\mu)\). Using the actual unfitted slice cannot reduce its energy below the fitted one.

2. **A cut of a nearly optimal slice has a jump.** For a slice of excess \(\xi\le\eta/(20\mu)\), refit its cut list, choose any of its cuts in \((c-r,c+r)\) and delete just this cut. Its gain \(D\) on reinsertion is at least \(\nu-\xi\ge1/\mu\), or the deletion gives a competitor below \(e_*\). Formula (1) implies \(J_x\ge1/\mu\), since \(S_x\ge1\) for large \(j\) also in the one-cut case. Both adjacent intervals of the fitted slice have length at least \(1/(16\mu)\). This is automatic for the single cut, whose one interval has length \(16r\). Otherwise, if the nearer interval has length \(d\le1/\mu\), the unbroken derivative used in (1) has a zero at its end a distance \(d\) away. Comparing with \(2(1-e^{-\mu t})\), with \(t\) distance from that end, gives \(v(x)\le2\mu d\). Since \(S_x\le2\coth(\mu d)\le4/(\mu d)\) for \(0<\mu d\le1\), (1) gives \(D\le16d\). In every case the jump persists between the two bounded-slope pieces, each of which has slope at most two.

## 3. A planar gap when cracks avoid the notch

Consider any fit on the strip \(V\) whose horizontal slices obey the twist and whose planar cracks avoid \(U\). The comparisons below apply to fits bounded by a fixed absolute constant, which is all that is needed for global minimization. Measure its energy for the unperturbed datum \(G(x)\) and write \(\Delta=E_G(f,\Gamma)-e_*\). Slicing in \(y\), and applying coarea along the crack arcs to the projection onto \(y\), gives
\[
 \Delta\ge \int_0^1 \bigl(E_G^{1D}(f(\cdot,y),\Gamma_y)-e_*\bigr)\,dy
 + \int_{V\setminus\Gamma}|f_y|^2
 + \nu\int_{\Gamma\cap V}(1-|\tau_y|)\,d\ell.\tag{2}
\]
Here \(\tau\) is a unit tangent to a crack. Along almost every horizontal slice use all its intersections with the arcs as potential cuts and pay once per intersection. The formula is valid if some are inactive. Every term on the right is nonnegative. If \(\Delta\le\eta/(100\mu)\), the total strip energy is bounded by an absolute constant, so \(\mathcal H^1(\Gamma\cap V)\le C\mu\). The change in the slices of \(f\), in \(L^1(J)\) between any two regular heights (or for almost every pair of heights), is bounded by
\[
 \int_{V\setminus\Gamma}|f_y|+2\|f\|_\infty\int_{\Gamma\cap V}|\tau_x|\,d\ell
 \le C\mu\sqrt\Delta.\tag{3}
\]
The first inequality follows by integrating along vertical lines and allowing a jump at every intersection. Fubini and the arc coarea formula justify it for the finite-arc class. For the second use Cauchy–Schwarz and \(|\tau_x|^2\le2(1-|\tau_y|)\), together with (2) and the length bound. In particular, allowing nonvertical arcs does not evade this estimate.

Pick a regular height of excess \(\xi\le2\Delta\) and refit its cut partition to obtain \(u_*\). The fixed-partition quadratic identity bounds its squared \(L^2\) distance from the actual slice by \(\xi/\mu^2\). By (3), almost every other slice, including inside the notch, is within \(\mathcal E=C\mu\sqrt\Delta\) of \(u_*\) in \(L^1(J)\). By steps 1 and 2, \(u_*\) has a cut at \(x_*\in(c-r,c+r)\) with jump \(J_*\ge1/\mu\), bounded slopes on each side, and no other cut within \(1/(16\mu)\) on either side. The corresponding small interval is contained in \((c-2r,c+2r)\). In the notch the actual slice has no cut there.

For clarity, an uncut slice this close to \(u_*\) must spend large energy. If \(\mathcal E=0\), equality almost everywhere with a jumping profile is impossible. Otherwise set \(w=16\mathcal E/J_*\). For large \(j\), \(\mathcal E\le C\sqrt{\mu\eta}\), so \(w\) is smaller than both the neighboring interval lengths and \(J_*/16\). In each of the two adjacent intervals of length \(w\), there is a point where the absolute fit difference is at most \(J_*/8\), by the \(L^1\) bound. The bounded slope of \(u_*\) makes its values there differ from its respective traces by at most \(2w\le J_*/8\). Thus the uncut slice changes by at least \(J_*/2\) over length at most \(2w\), so its Dirichlet energy is at least \(J_*^3/(128\mathcal E)\). Integrating on the notch heights gives a lower bound \(c_0h\mu^{-4}/\sqrt\Delta\) for the planar bulk energy. Since \(h=\mu^{-6}\), \(\Delta\le\eta/(100\mu)\) and \(\eta=e^{-\sqrt\mu/4}\), this bound tends to infinity along the proposed sequence, contradictory to the absolute energy bound. We conclude for all sufficiently large \(j\) that
\[
 E_G(f,\Gamma)\ge e_*+\eta/(100\mu)\quad\text{for bounded fits obeying the twist and avoiding }U.\tag{4}
\]
In contrast, extruding an optimal one-dimensional cut list and fit vertically gives the exact energy \(e_*\) in the strip with twisted identification and no notch restriction. Its cracks are vertical and its profile is smooth in the buffers.

## 4. Local replacement inside the actual rectangle

Take any finite-arc crack set satisfying the enlarged global support condition and minimize over the bulk fit for this fixed set. The minimizer exists in the natural Sobolev class off the arcs by quadratic coercivity; it solves \((-Δ+\mu^2)f=\mu^2g\) and is smooth off the arcs, with the free (Neumann) condition at physical boundaries touched by the buffer. Its energy is no higher than that of a finite-energy piecewise \(C^1\) fit for this cut set, since the latter is Sobolev on the open complement. Truncation at the range of the datum gives a uniform bound on the minimizing fit without increasing energy. For the purpose of ruling out attainment it suffices throughout to start with a putative minimizing pair; the argument in fact gives a uniform strict improvement for each restricted fixed-set fit.

The difference \(u=f-G\) solves \((-Δ+\mu^2)u=0\) in either crack-free vertical buffer, with zero normal derivative at \(y=0,1\). On a buffer \(a<x<b_0\) the functions \(\pm u\) are bounded by the supersolution \(C(e^{-\mu(x-a)}+e^{-\mu(b_0-x)})\), using the maximum principle and the uniform bound on the fit. This holds up to the vertical sides by using traces, or by first comparing in slightly smaller buffers and taking the limit. In particular, on collars about the two lines \(x=c\pm8r\) of half-width at most \(r\) the size is at most \(C e^{-3\mu r}\). The same estimate holds on the collars for the optimal extruded unperturbed fit \(u_{\mathrm{opt}}\): on the twisted circle it is crack-free across the seam for the two joined buffers, \(u_{\mathrm{opt}}-G\) is periodic and satisfies the homogeneous equation there, and its size at the ends is bounded. This uniform bound follows either by interval Neumann comparison to the maximum and minimum of the lifted datum on one interval (length at most \(16r\)), or in the uncut case by applying the maximum principle to \((-Δ+\mu^2)(u_{\mathrm{opt}}-G)=G''\) with periodic conditions.

Cut off each of these differences to zero near the two lines \(x=c\pm8r\), using cutoffs equal to one away from collars of width \(r/2\) and zero on smaller collars. The bulk energy change is \(o(\eta/\mu)\), uniformly in the original restricted fit. To verify the estimate without pointwise gradient assumptions, on a collar of width \(r/2\) test the homogeneous equation by \(\zeta^2u\), where \(\zeta=1\) there, vanishes outside the collar of width \(r\), and \(|\nabla\zeta|\le C/r\). Integration by parts (the horizontal Neumann terms vanish) gives \(\int(\lvert\nabla u\rvert^2+\mu^2u^2)\le C r^{-2}e^{-6\mu r}\) on the smaller collar. For the cutoff change, expand the square around the affine gradient of \(G\), and bound the linear integral by Cauchy–Schwarz. This gives an energy error at most \(C(1+\mu^2+r^{-2})e^{-2\mu r}\), which is \(o(\eta/\mu)\). No cracks are added or removed in the collars. For the original fit this cutoff can be done on both sides of the two lines. In \(V\) it enforces the twist because both endpoints now agree with \(G\).

Within \(V\), replacing \(G\) by \(g\) perturbs the energy of either bounded fit by at most \(C\mu^2\eta h=o(\eta/\mu)\): the data difference is bounded by \(C\eta r\), is supported in a set of area at most \(24rh\), and the fidelity difference is the product of the data difference with a uniformly bounded factor. The gradient and crack terms are unchanged. Thus the original restricted global fit, after the harmless endpoint cutoff, has strip energy at least \(e_*+\eta/(100\mu)-o(\eta/\mu)\) by (4). The cut-off extruded fit has actual strip energy at most \(e_*+o(\eta/\mu)\). Replace the first by the second in \(V\). The two fits agree with \(G\) on neighborhoods of the seams, so no new seam discontinuity occurs. The only replacement cracks are finitely many vertical segments inside \(V\), ending on the physical top and bottom; the old arcs outside \(V\) do not touch the seams. The result is an admissible original pair and strictly lowers the whole-rectangle energy by at least \(\eta/(200\mu)\) for large \(j\), uniformly over the original restricted fits. This proves the strict infimum gap and the theorem.

**Mechanism and scope.** The notch and buffers are open regions of strictly subcritical gradient, on a fixed ordinary rectangle. Their scales are built into a single smooth datum before choosing any energy parameter. The lower bound uses both the energy across horizontal slices and the cost of changing the fit with height, so turning or splitting a crack does not bypass it. No proof of priority, independent review, or kernel verification is asserted here.
