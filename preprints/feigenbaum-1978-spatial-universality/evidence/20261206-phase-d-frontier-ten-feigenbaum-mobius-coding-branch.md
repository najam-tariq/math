# Exact quadratic geometry with a different scale, and the precritical obstruction

December 6 Pacific. Solo hand construction and weakest-step audit for [Feigenbaum's admitted prediction](20261206-phase-d-frontier-ten-feigenbaum-admission.md). The [gap-power construction](20261206-phase-d-frontier-ten-feigenbaum-gap-power-coordinate.md) changed the spatial scale and kept regular precritical slopes, but failed the full quadratic asymptotic. Here the coding branches give an exact quadratic tip and an exact changed scale. The immediate preimage of the maximum has **neither one-sided derivative**, so the example still fails the geometric hypothesis used in [Feigenbaum p. 31](https://sites.math.rutgers.edu/~zeilberg/Bio21/MF78.pdf#page=8). The obstruction below applies whenever the increasing coding branch agrees with one Möbius map on the outer Cantor copy. It makes no assumption on the rationality of the remaining pieces, unlike the [finite-cycle degree test](20261206-phase-d-frontier-ten-feigenbaum-rational-piece-obstruction.md).

## A concrete pair of contracting coding branches

Take \(a=1/4\), \(Sx=-ax\), \(I=[-a,1]\), \(\lambda=a^2=1/16\), \(D=9/64\), \(v=8/9\), and \(h=55/64\). Define
\[
 B(t)=1-Dt^2,\qquad M(t)=1-\lambda(1-t).
\]
Then \(B(1)=h\), \(B(v)=v\), \(B'(v)=-a\). On the fundamental interval \([a^2,1]\) define \(U\) by a straight segment from \((a^2,B(h))\) to \((h,M(h))\), and by \(M\) on \([h,1]\). These pieces are increasing: \(M(h)-B(h)=D(h^2-a^2)>0\). Define \(U\) everywhere on \(I\) by
\[
 U(S^n x)=B^n(U(x))\quad(x\in[a^2,1],\ n\ge0),\qquad U(0)=v.
\tag{1}
\]
The intervals \(S^n[a^2,1]\) cover \(I\setminus\{0\}\) and share endpoints only with the tiles two steps away. The rules match at these endpoints because \(U(a^2)=B^2(1)\). Since both \(B\) and \(S\) reverse order, each tile is increasing. Their values are ordered by the tiles: endpoints agree, and the images tend to \(v\) by the contraction of \(B\) on \([h,1]\), where \(|B'|\le9/32\). Thus \(U\) is continuous and strictly increasing, with \(U(-a)=h\), \(U(1)=1\).

Both branches are contractions. For the explicit check the base slopes of \(U\) are positive and at most \(3/17\): the bridge slope is less than \(D/(h-a^2)=3/17\). Across tile \(n\) the absolute derivative at differentiability points equals the base slope times \(\prod_{j<n} B^j(t)/v\) with \(t\in[B(h),1]\). Indeed \(|B'(t)|/a=t/v\). As \(|B^j(t)-v|\le(9/32)^j/9\), the sum of deviations of these factors from 1 is at most \(4/23\), and every deviation is at most \(1/8\). The product is bounded above by \(e^{4/23}<5/4\) and below by \(e^{-8/23}\), using \(\log(1-u)\ge-2u\) for \(0\le u\le1/8\). The resulting upper Lipschitz bound is below one and the lower Lipschitz bound is positive on every tile. The same bounds hold between tiles by continuity and summation of interval lengths, including across zero. This verifies both contraction and the later use of a nonzero lower slope for \(U\).

Let \(K\) be the Cantor set of the disjoint contracting branches \(S,U:I\to I\). Define a map on the **whole** interval \(I\) by \(g(x)=U^{-1}(B(x))\); this is legitimate because \(B(I)=[h,1]\). Its two identities on \(I\) are
\[
 gU=S,\qquad gS=Ug=B .
\]
The first is (1). For the second, \(B(Sx)=M(B(x))\) and \(M(B(x))=U(B(x))\) since \(B(x)\in[h,1]\). In particular on the disjoint closed intervals \(S^n U(I)\),
\[
 g(S^n U(x))=U^n S(x)\quad(x\in I),\qquad g(0)=1 .
\tag{2}
\]
For \(n\ge1\), \(U(Sx)\in[h,1]\) where \(U=M\). Direct substitution into (2) gives
\[
 1-g(S^n U(x))
 =a^{2(n-1)}(1-U(Sx))
 =a^{2(n-1)}D\,U(x)^2
 =\frac{D}{a^2}\,(S^n U(x))^2 .
\tag{3}
\]
In fact \(g(Sx)=B(x)\) shows that the parabola is exact on all of \(S(I)\), without any gap interpolation. This is an actual continuous unimodal map with a full quadratic tip and no extra turning point; on \(U(I)\) it equals \(SU^{-1}\).

The same identities give \(g^2S=Sg\) on all of \(I\). The two disjoint children are interchanged by \(g\) with the usual adding-machine coding (or directly iterate these two identities). In particular \(g^{2^n}(0)=(-a)^n\); the spatial factor has magnitude \(4\), different from the analytic quadratic example ([Dudko–Sutherland, Corollary 6.1](https://link.springer.com/article/10.1007/s00222-020-00949-8)).

For a separate basin check, set \(r=(h^2-a^2)/(h-a^2)<h\). Any orbit staying in the principal gap \((a^2,h)\) must use only values in \((a,h)\), since \(g(a)=h\) and \(g\) is decreasing. On \([a,h]\), \(B\) takes values on the linear bridge of \(U\), so \(g(x)=(h^2+r a^2-x^2)/r\). If \(x\ne y\) constituted a period-two orbit there, subtracting their two equations would give \(x+y=r\) and multiplying via substitution gives \(xy=r^2-h^2-r a^2<0\), impossible. The unique fixed point \(p\in(a,h)\) is repelling: \(p^2+rp=h^2+r a^2>r^2\) implies \(p>r/2\), hence \(|g'(p)|=2p/r>1\). A survivor's even iterates are monotone and would have to converge to a fixed point of \(g^2\); repulsion and injectivity force the survivor itself to be \(p\). Applying the same check after every scaled return leaves only countably many preimages of scaled repelling points. Every other orbit enters each successive invariant band union, so its distance to their intersection \(K\) tends to zero. Thus the changed factor occurs on the actual infinite attractor. This does not assert the multiplicative parameter ordering or the precritical slope hypothesis.

## Why no Möbius outer branch can make the immediate preimage regular

The following check uses only the values on the Cantor set, so modifying \(g\) or \(U\) on its gaps does not fix it. Let \(0<a<1\), let \(U\) be an increasing contraction as above with \(U(1)=1\) and \(U(I)=[h,1]\) disjoint from \(S(I)\), and retain the identities (2) on \(K\). Assume \(U\) agrees with a nonconstant Möbius function \(M\) on \(U(K)\), and assume a full positive quadratic asymptotic \(1-g(x)\sim\kappa x^2\) on \(K\) at zero. The point \(q=U(0)\) is the immediate right preimage of the maximum. A finite nonzero one-sided derivative of \(g\) at \(q\) implies, by the exact identity \(g(U(x))=-ax\), a finite nonzero one-sided derivative \(L\) of \(U\) at zero along \(K\).

For any fixed \(x\in K\), iterate (2) at \(S^n U(x)\). After the first application of \(U\), all of the points in \(U^n Sx\) lie in \(U(K)\) where the map is \(M\). Taking the ratio of consecutive deficits from 1 gives \(M'(1)=a^2\) by the quadratic asymptotic. Let \(\phi\) be the Möbius coordinate with \(\phi(1)=0\), \(\phi'(1)=-1\), and its pole at the other fixed point of \(M\). It obeys \(\phi(M(t))=a^2\phi(t)\). This pole is outside \([h,1]\): a Möbius map fixing 1 with multiplier in \((0,1)\) has iterates of \(h=U(-a)\in U(K)\) increasing to 1 by contraction of \(U\); the other fixed point cannot separate \(h\) from 1, since \(M\) is increasing on that interval and has no pole there. To justify the last fact without assuming equality off the Cantor set: if there were a real pole inside \([h,1]\), monotonicity of \(U\) on \(U(K)\) and equality at both endpoints would be incompatible with the reversed order of the endpoint images across the pole of an orientation-preserving Möbius map. Thus conjugation by \(\phi\) is regular on the full interval.

Since \(\phi(t)\sim1-t\) at 1, division of the same deficits by \(a^{2(n-1)}\) gives
\[
 \phi(U(Sx))=\kappa a^2 U(x)^2,\qquad U(Sx)=B_*(U(x)),\qquad
 B_*(t)=\phi^{-1}(\kappa a^2t^2).
\tag{4}
\]
The values at \(x=-a,1\) show that \(B_*\) is finite and analytic throughout \([h,1]\): the input to \(\phi^{-1}\) runs between two values in the interval \(\phi([h,1])\). It is decreasing with nonzero derivative there and maps \([h,1]\) to itself. By (4) the endpoint orbits under \(B_*\) tend to \(q\). Its even iterates preserve order, hence squeeze the whole interval to \(q\). The one-sided assumption gives \((B_*^2)'(q)=a^2\): use the ratios \((U(S^{n+2}x)-q)/(U(S^nx)-q)\) on the available side of zero. Since \(B_*'<0\), it follows that \(B_*'(q)=-a\).

Linearize the analytic contraction at \(q\) by an increasing analytic coordinate \(L_*\) with \(L_*(q)=0,L_*'(q)=1\) and \(L_* B_*=-aL_*\). One may obtain it locally as the limit \((B_*^n(t)-q)/(-a)^n\), whose telescoping errors are bounded by a geometric series on a small complex neighborhood. More explicitly, choose a local Lipschitz constant \(r\) with \(a<r<\sqrt a\); Taylor's quadratic remainder bounds the differences by a constant times \((r^2/a)^n\). Continue to the whole interval by a sufficiently large iterate, which is possible by the preceding squeeze. The derivative remains positive by the chain rule, since the derivatives of \(B_*\) never vanish. For a fixed nonzero \(x\in K\), take the parity of \(n\) with \(S^n x\) on the side where \(L\) exists. Then
\[
 L_*(U(x))=\lim_n \frac{L_*(U(S^n x))}{(-a)^n}=Lx .
\]
This gives a real analytic extension of \(U|_K\) to \(I\), namely \(L_*^{-1}(Lx)\); the image covers the required interval as is seen at \(x=-a,1\). It equals \(M\) on \(U(K)\), a set with an accumulation point in the interior. Real analytic uniqueness therefore forces this extension to agree with \(M\) throughout \(I\) (a putative intervening pole could not have the finite analytic limit). Now (4) is an identity of rational functions \(M\circ S=B_*\circ M\), because it holds on \(K\). The left has degree one and the right degree two. This contradiction rules out either one-sided nonzero slope. In the explicit example the positive lower and upper slopes of \(U\) rule out a zero or infinite derivative of \(g=S U^{-1}\) at \(q\) as well.

**Disposition.** This changes the scale while preserving the exact full quadratic tip, but fails at the nonturning preimage itself. Retire using a Möbius branch on the entire outer Cantor copy, even with arbitrary nonrational choices elsewhere. For a genuinely nonlinear outer branch with an attracting multiplier \(a^2\), the same calculation identifies the concrete compatibility to check: its normalized linearizing coordinate at \(1\) must take the value \(\kappa U(x)^2\) at \(Sx\) for every \(x\in K\). That compatibility and the multiplicative first-branch test remain open for a new construction. No disproof credit, independent verification, or priority conclusion.
