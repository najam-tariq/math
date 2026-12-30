# Fixed-grid information is not always Gaussian on a smooth chaotic solenoid

December 5, 2026 Pacific. Solo hand test for Farmer–Ott–Yorke, [published Conjecture 4, p. 170](https://yorke.umd.edu/Yorke_papers_most_cited_and_post2000/1983_04_Farmer_Ott_PhsicaD_Dimension.pdf#page=18), DOI [10.1016/0167-2789(83)90125-2](https://doi.org/10.1016/0167-2789(83)90125-2), exact [OpenAlex W2161168724](https://openalex.org/W2161168724) at 1,260 citations on December 5; see the [published-source and qualification check](20261204-new-1001-farmer-ott-yorke-source.md). [Guckenheimer, printed p. 363](https://pi.math.cornell.edu/~gucken/PDF/Guckenheimer_DimensionEstimates_1984.pdf#page=9) directly studies the log-normal prediction with centered balls. [Leplaideur–Saussol](https://arxiv.org/abs/0912.3170) prove log-mass central limit theorems for balls in specified systems. The grid result here is a **smooth, globally invertible failure** with a single physical measure on a uniformly hyperbolic fractal attractor. It answers the smoothness deficiency in the [earlier countable-baker example](20261204-new-1001-farmer-ott-yorke-renewal-baker.md). It does **not** resolve “typical” in the original unrestricted conjecture and is unscored.

## A criterion for non-Gaussian fixed-grid information

Let a probability \(\mu\) on a compact set \(A\subset\mathbb R^p\) be Ahlfors \(d\)-regular: at all sufficiently small scales, \(c r^d\le\mu(B(x,r))\le C r^d\) for \(x\in A\). Draw \(x\) from \(\mu\), and write \(C_\epsilon(x)\) for its cell in the fixed half-open grid of side \(\epsilon\). Set

\[
I_\epsilon(x)=-\log\mu(C_\epsilon(x)),\qquad
V_\epsilon(x)=I_\epsilon(x)-d\log(1/\epsilon).
\]

There are constants \(C_1,C_2\) such that every populated cell has mass at most \(C_1\epsilon^d\), and there are at most \(C_2\epsilon^{-d}\) populated cells. The first follows by enclosing a cube in a ball centered at a support point. For the second, take a maximal \(\epsilon\)-separated subset of \(A\). Its disjoint half-radius balls give the cardinality bound, and each covering ball of radius \(\epsilon\) meets a bounded number of cells. It follows that

\[
V_\epsilon\ge-\log C_1,\qquad
\Pr(V_\epsilon>t)\le C_2 e^{-t}\quad(t\ge0).
\]

In particular the means and second moments of \(V_\epsilon\) are uniformly bounded. If \(\operatorname{Var}(V_\epsilon)\) is uniformly bounded below by a positive number, the standardized information has a uniform finite lower bound. A fixed bounded standardized interval below that bound receives zero mass at every small scale, while a Gaussian gives it positive mass. Such an interval lies inside Farmer–Ott–Yorke's regime (28), since its squared standardized distance is bounded and \(\log(1/\epsilon)\) diverges. This is a statement about interval probabilities in the actual central comparison, independent of lattice atoms or tails at standardized distance tending to infinity.

## Force positive variance without changing the symbolic dynamics

Choose two disjoint separated closed patches of positive measure in \(A\), obtained by intersecting with small closed balls in the interiors of larger disjoint balls. Call them \(P_{\rm lo},P_{\rm hi}\), and their masses \(l,h>0\). Take a smooth ambient diffeomorphism \(\Phi\) that is the identity near \(P_{\rm lo}\) and a homothety with ratio \(t>0\) near \(P_{\rm hi}\), where \(t\) will be small. One can take a smooth strictly increasing radial profile about the center of the high patch, exactly linear with slope \(t\) on the smaller ball and the identity outside its larger ball. Let \(\mu_\Phi=\Phi_*\mu\) and compute its information on the same fixed ambient grid.

For small \(\epsilon\) every cell meeting the image of the low patch lies in the untouched region; its mass is at most \(C_L\epsilon^d\), with \(C_L\) independent of \(t\). Thus \(V_\epsilon\ge-\log C_L\) on at least \(l\) of the measure. On the high patch, the number of cells that meet its image is at most \(K t^d\epsilon^{-d}\), with \(K\) independent of \(t\). This uses the separated-point count on the source patch at scale \(\epsilon/t\), followed by the homothety on that patch. Among these cells, those of mass below \(h\epsilon^d/(2K t^d)\) together have mass at most \(h/2\). Hence on at least \(h/2\) of the measure
\[
 V_\epsilon\le-\log\!\big(h/(2K t^d)\big).
\]
Choose \(t\) so this upper bound is at least one below \(-\log C_L\). Two independent samples on the separated sets show \(\operatorname{Var}(V_\epsilon)\ge lh/2\), using \(\operatorname{Var}(V)=\tfrac12\mathbb E(V-V')^2\).

The strict separation persists for all sufficiently small \(C^1\) changes of \(\Phi\) near \(A\). On the high patch use a local Lipschitz bound \(2t\) for the changed map; on the low region use a local inverse Lipschitz bound 2 and the separated patch interiors. The Ahlfors cell-count and cube-mass constants change by fixed dimensional factors. Choose \(t\) with enough slack for these factors before making the perturbation. The two sampled patch masses are unchanged under pushforward. The pushed measure is still Ahlfors \(d\)-regular because the change of coordinates is bi-Lipschitz on a neighborhood of the compact support. This makes the non-Gaussian conclusion open in a smooth coordinate-change family, with no change to the fixed measurement grid.

## A smooth invertible fractal example, with an open basin

Here are details giving an actual measure to which the criterion applies. Use a solid torus with an extra radial direction inside \(\mathbb C\times\mathbb C\): write \((\theta,\rho,z)\) for \(((1+\rho)e^{2\pi i\theta},z)\), where \(|\rho|\le1/4,\ |z|\le1\). On this compact neighborhood \(K\) use the smooth embedding

\[
f(\theta,\rho,z)=(2\theta,\ \rho/8,\ z/8+\tfrac12 e^{2\pi i\theta}).
\]

It embeds a neighborhood of \(K\), since the two preimages of a base coordinate have opposite disk centers and disjoint small disks. It maps \(K\) strictly inside itself. Its maximal invariant set is the solenoid with \(\rho=0\), the inverse limit of circle doubling: a past choice fixes \(z\) uniquely by contraction. The standard [Smale–Williams construction and its physical measure](https://arxiv.org/pdf/0901.0316#page=17) use this same doubling/contraction mechanism. Explicitly take \(\theta\) uniform and the inverse-branch choices fair and independent conditional on \(\theta\). The resulting law \(\mu\) is invariant and mixing (the natural extension of the fair binary shift), and has support the entire solenoid.

To obtain a global invertible Euclidean system, let \(\tilde f,\tilde g\) be smooth compactly supported extensions of \(f\) near \(K\) and \(f^{-1}\) near \(f(K)\), respectively. For sufficiently small \(\lambda>0\) define on \(\mathbb R^4\times\mathbb R^4\)

\[
\mathcal F(x,y)=\big(\tilde f(x)+\lambda y,\ x-\tilde g(\tilde f(x)+\lambda y)\big).
\]

For output \((u,v)\), the inverse is \(x=v+\tilde g(u)\), \(y=(u-\tilde f(x))/\lambda\), so this is a \(C^\infty\) diffeomorphism. For a small closed normal ball around zero, take \(\lambda\) small enough that \(K\) times that ball maps into its interior, and
\(\|y'\|\le\lambda\,\operatorname{Lip}(\tilde g)\|y\|\) on this product. The maximal invariant set must have \(y=0\) (iterate from arbitrarily far back in the bounded trap), and there \(\mathcal F(x,0)=(f(x),0)\).

The solenoid is a transitive hyperbolic attractor. For \(f\), the stable directions are \(\rho,z\); the unstable direction is the graph obtained by differentiating the uniformly convergent past series for \(z\) below and expands in the base. For \(\mathcal F\), the derivative on \(y=0\) is upper block triangular, with tangential block \(Df_x\) and normal block \(-\lambda D\tilde g_{f(x)}\) uniformly contracting. The unstable bundle is the tangent one; an invariant full stable bundle is obtained by choosing the initial unstable component to cancel the convergent forward sum of unstable projections of the contracting normal forcing. Convolving the tangential stable response with that forcing gives exponential decay. This verifies the hyperbolic splitting on the ambient trap attractor. On each local unstable plaque (fixed past digits, varying \(\theta\)), the conditional law of \(\mu\) is Lebesgue in \(\theta\), hence absolutely continuous in leaf length. The [Sinai–Ruelle–Bowen physical measure theorem for a transitive hyperbolic attractor](https://www.ihes.fr/~ruelle/PUBLICATIONS/%5B81%5D.pdf#page=24) identifies it as the unique physical measure, with a basin of full Lebesgue measure in the trap. Smooth conjugacy pushes forward this physical measure.

Finally the solenoid law is Ahlfors \(d\)-regular with \(d=1+\log 2/\log 8=4/3\). On a short base interval pick consistent charts for backward lifts \(\theta_{-j}\). The disk coordinate is the series \(\tfrac12\sum_{j\ge1} 8^{-(j-1)}e^{2\pi i\theta_{-j}}\); on a fixed past branch it depends on \(\theta\) with uniformly bounded derivative, since \(|d\theta_{-j}/d\theta|=2^{-j}\). At a common \(\theta\), if two pasts first differ at \(j\), their \(j\)-th disk contributions are opposite and have distance \(8^{-(j-1)}\). The later contributions can cancel at most \(\sum_{i>j}8^{-(i-1)}=(1/7)8^{-(j-1)}\). Thus fiber distance is bounded above and below by constants times \(8^{-(j-1)}\). Comparing two base points first at a common angle, using the uniform Lipschitz bound, shows that the joint ambient distance is comparable to the maximum of base distance and this fiber scale. A ball of radius comparable to \(8^{-j}\) therefore has mass comparable to \(8^{-j}2^{-j}\) by the product law in the chart. Finitely many base charts give uniform constants. In particular this is not a smooth full-dimensional equilibrium or a mixture of measures from distinct attractors.

## Distinction from ball central limit theorems and remaining gate

There is a general comparison in the other direction at a diverging fluctuation scale. A ball of radius \(\sqrt p\,\epsilon\) centered at \(x\) contains its cell. Moreover the expectation of
\(\mu(B(x,\sqrt p\,\epsilon))/\mu(C_\epsilon(x))\) is bounded by a constant depending only on \(p\): for \(x\) in a cell bound the ball mass by the sum of a bounded number of nearby cell masses, integrate over the first cell to cancel its denominator, and sum; each neighbor's mass is counted only a bounded number of times. Hence the logarithmic ball-to-cell information difference has a uniform exponential tail. Any ball fluctuation result on a diverging scale (for example the nondegenerate scaling in [Leplaideur–Saussol](https://arxiv.org/abs/0912.3170)) therefore transfers to grid information with the same centering and scaling. This does not transfer a nonzero finite-scale normalization in the Ahlfors regular case above: here the actual grid variance stays bounded and positive.

The new example is smooth, invertible on the entire ambient Euclidean space, and has a fractal hyperbolic attractor and a natural measure, with a failure inside the stated standardized band. Its open family is **relative to smooth coordinate conjugacies of this attractor**, not open among unrestricted ambient \(C^\infty\) diffeomorphisms. The paper does not identify that relative family with “typical.” Do not count this as a disproof of that quantifier. The source search found standard solenoid regularity and log-mass central limit work, but no matching fixed-grid conjugacy construction in the inspected papers. No priority or independent-verification claim.
