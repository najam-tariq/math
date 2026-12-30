# A local density counterexample to Gromov §8.3 with the printed spanning definition

2026-12-04. [Exact published claim and admission](../../gromov-1983-visual-density/evidence/20261204-gromov-visual-density-source.md) · [distinct prior-art screen](../../gromov-1983-visual-density/evidence/20261204-gromov-visual-density-prior-art.md).

There is a closed minimal two-variety \(W\subset H^3\) spanning a smooth disjoint union \(V\) of three ideal circles, and points \(w\) at which its local density is \(2\) while \(\operatorname{Vis}(V,w)<2\). The circles are counted once each, exactly as submanifolds of the ideal sphere; \(W\) is not a smooth multiplicity-one filling up to that sphere. The contradiction concerns the expectation under Gromov's printed subset and homology definition.

## Construct and reflect a catenoid

Use the hyperboloid with Lorentz product of signature \((-+++)\) and coordinates
\[
X=(\cosh r\cosh z,\;\sinh r\cos\theta,\;\sinh r\sin\theta,\;\cosh r\sinh z).
\]
The metric is \(dr^2+\cosh^2r\,dz^2+\sinh^2r\,d\theta^2\). A section \(P_s=\{z=s\}\) is totally geodesic: its defining hyperplane \(X_3=\tanh(s)X_0\) is linear in the ambient coordinates. Let \(C_s^\infty=\partial_\infty P_s\).

Fix \(r_0>0\), for example \(r_0=1\), and \(k=\sinh r_0\cosh r_0\). Define
\[
u(r)=\int_{r_0}^{r}\frac{k\,dt}{\cosh t\,\sqrt{\sinh^2t\cosh^2t-k^2}},\qquad
a=u(\infty),\qquad d=2a .
\]
The integral converges: its lower-end singularity has order \((t-r_0)^{-1/2}\), and its tail is \(O(e^{-3t})\). In particular \(0<a<\infty\). The two graphs \(z=-a\pm u(r)\), \(r\ge r_0\), form one smooth rotational catenoid \(C\). Indeed \(u(r)=\sqrt{r-r_0}\) times a smooth analytic factor nonzero at \(r_0\); inverting in the variable \(\sqrt{r-r_0}\) makes \(r\) a smooth even function of \(z+a\) at the waist. The area integrand divided by \(2\pi\) for a rotational graph is \(\sinh r\sqrt{1+\cosh^2r\,(z')^2}\). Its first integral (derivative with respect to \(z'\)) is \(k\) on the upper end and \(-k\) on the lower, which gives the displayed equation. The mean curvature of a surface of revolution is constant on each rotational orbit, so testing normal variations invariant under rotation suffices to make it zero. The smooth waist is minimal by continuity. The surface is properly embedded and closed; its ends tend to infinite \(r\) and stay in \(-d<z<0\). Its two ideal circles are \(V_0=C_0^\infty\) and \(V_1=C_{-d}^\infty\).

Choose \(L>0\) with \(\tanh L>\operatorname{sech}d\). Reflect by \(J\) in the totally geodesic plane fixed by the spacelike unit normal \(E=(\sinh L,\cosh L,0,0)\): \(JX=X-2\langle X,E\rangle E\). Its fixed locus is \(X_1/X_0=\tanh L\). It fixes the plane \(P_0\) as a set and preserves each side of \(P_0\). The ideal circle \(V_1\) lies strictly to one side of the reflection plane: at its unit-time null representative, \(|X_1/X_0|\le \operatorname{sech}d\). Thus \(V_2=JV_1\) lies on the other side, and \(V_0,V_1,V_2\) are pairwise disjoint. Put
\[
W=C\ \cup\ JC\ \cup\ P_0,\qquad V=V_0\sqcup V_1\sqcup V_2 .
\]

The union is a closed stationary minimal variety: each sheet is smooth, complete and minimal, and first variations add. It may be viewed as the image of a proper minimal immersion with several components. Off their intersections these sheets have area multiplicity one. Their ideal closure is precisely the stated \(V\). The two annuli compactify to annuli, and the plane to a disk. The disk spans \(V_0\) in the closure, and the annuli show that \(V_1\) and \(V_2\) are each homologous up to sign to \(V_0\), so all three classes vanish. In fact one can orient the annuli to induce the same orientation on \(V_0\) and orient the disk oppositely, so even the boundary chain has coefficient one there; in the area calculation the contributing sheets do not cancel.

The ends really approach the appropriate cone as sets. The \(O(e^{-3r})\) error in \(z\) gives \(O(e^{-2r})\) hyperbolic distance from an end to the corresponding plane, by moving \(z\) at fixed \(r,\theta\). Every point of sufficiently large \(r\) in the corresponding plane has such a match, and reflection preserves this estimate. For the geodesic cone from any fixed vertex \(x\) over the ideal circle of a plane with unit normal \(N\), write its rays as \(\gamma(t)=x\cosh t+U\sinh t\) in the hyperboloid. The ideal endpoint condition is \(\langle x+U,N\rangle=0\), hence \(\langle\gamma(t),N\rangle=e^{-t}\langle x,N\rangle\). This gives uniform distance \(O(e^{-t})\) to the plane. Conversely the orthogonal projections of these rays run along all geodesic rays in the plane from the projection of \(x\), with the corresponding ideal endpoints. To see this, remove the normal coordinate before normalizing: the resulting vector is a combination of the projected vertex and the endpoint's null vector, and its projection runs continuously from the projected vertex to that endpoint. As the projected point goes to infinity, its distance from the ray's vertex tends to infinity as well. Thus the two-sided distance to the cone tends to zero at infinity.

## At the crossing, the two sheets are distinct

Take \(r\) sufficiently large and on the upper end set \(z=u(r)-a\). Choose \(\theta\in(0,\pi)\) by
\[
\cos\theta=\tanh L\,\frac{\cosh z}{\tanh r}.
\]
This is possible since the right side tends to \(\tanh L<1\). The point \(w=w(r)\) lies in \(C\) and in the fixed plane, hence also in \(JC\). It is not in \(P_0\).

At such a point the tangent plane of \(C\) is not the fixed plane, because differentiating \(X_1-\tanh L X_0\) with respect to \(\theta\) gives \(-\sinh r\sin\theta\ne0\). It also does not contain the normal \(E\). In fact, at a fixed point \(E\) is tangent to \(H^3\); differentiating the displayed coordinates gives
\[
dr(E)=\frac{\sinh L\cosh z}{\sinh r}>0,\qquad
\frac{dz(E)}{dr(E)}=-\tanh z\,\tanh r .
\]
On the upper graph the slope is \(u'(r)>0\). From the integrand, \((\log u')'(r)\to-3\), so for all sufficiently large \(r\), \(a-u(r)\le u'(r)/2\) by integrating the bound \(u'(r+s)\le u'(r)e^{-2s}\). Hence \(-\tanh z\,\tanh r\le |z|\le u'(r)/2\), different from the slope of \(C\). A two-plane invariant under a reflection in three dimensions is either the fixed plane or contains its normal: decompose into the two reflection eigenspaces. Neither possibility holds. The two sheets therefore cross transversely. The local area density is exactly \(2\), since each sheet has density one, their intersection has area zero, and the third sheet stays a positive distance away at this point.

## The visual volume is strictly below two

The visual length of the ideal circle of a totally geodesic plane \(P_s\), normalized by \(2\pi\), is \(\operatorname{sech}\operatorname{dist}(w,P_s)\). To check this, send \(w\) to \((1,0,0,0)\); a spacelike unit normal of a hyperplane at distance \(b\) then has time-coordinate magnitude \(\sinh b\) and spatial norm \(\cosh b\). The null directions of its circle form a latitude of height \(\pm\tanh b\) and radius \(\operatorname{sech}b\) in the observer's round unit sphere. In particular the contribution of \(V_0\) is at most 1.

In the present coordinates
\[
\sinh\operatorname{dist}(w,P_{-d})=\cosh r\,\sinh(z+d)\ \longrightarrow\ \infty ,
\]
by taking the Lorentz product with the unit normal \((-\sinh d,0,0,\cosh d)\). Since \(Jw=w\), the reflected plane is at the same distance. Thus the contributions of \(V_1,V_2\) both tend to zero. For all sufficiently large \(r\), their sum is less than 1, so \(\operatorname{Vis}(V,w)<2=\operatorname{Dens}_w(W)\). This is the strict negation of the **local** inequality (8.1) under the §8.3 spanning condition.

The printed condition does not require \(W\) connected. A connected stationary witness can also be obtained in \(H^4\): fix one crossing point and choose a geodesic in \(H^3\) through it that intersects \(P_0\), with neither endpoint on the three circles. Such directions form a nonempty open set before excluding finitely many circles of directions. Add the totally geodesic two-plane extending this line in the normal direction to \(H^3\). It joins the three pieces. Its ideal circle meets the old ideal two-sphere only at the two chosen endpoints, so is disjoint from \(V\) and bounds a disk in the new closure. Along \(w(r)\) the limiting ideal point is on \(V_0\), hence outside the new ideal circle; the distance to the added plane tends to infinity (points at bounded hyperbolic distance have the same ideal limit). For large \(r\) the extra plane is absent locally and its visual contribution tends to zero, preserving the strict inequality.

**Provenance.** The spherical catenoid is standard and credited in the prior-art note. The reflected crossing, homological spanning by the added disk, and strict observer-dependent density comparison were developed by hand in this native chat. No computational witness search, independent review or proof-assistant verification.
