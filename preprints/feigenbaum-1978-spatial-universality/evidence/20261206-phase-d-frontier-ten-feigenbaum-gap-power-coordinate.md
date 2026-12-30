# Gap powers change spatial scaling and preserve inverse slopes, but fail the full quadratic tip

December 6 Pacific. Solo hand construction and decisive test for [Feigenbaum's spatial universality prediction](20261206-phase-d-frontier-ten-feigenbaum-admission.md). Instead of trying to regularize the stationary inverse of the provisional example, start with the ordinary analytic Feigenbaum map and re-embed its Cantor dynamics by taking powers of the gap lengths. This gives a \(C^1\) map with **nonzero slopes at the inverse images of the maximum**, while changing its spatial scale. But the exact secants force failure of the full quadratic asymptotic for every nontrivial power. The failure persists if the gap powers are multiplied by a positive coefficient continuous at the critical point and value. The construction cannot count as a disproof.

## Analytic seed and the new coordinate

Use the classical analytic real fixed point \(F\) of period-doubling renormalization, normalized by \(F(0)=1\), \(F(1)=-a\), \(s=-a\in(-1,0)\), with invariant core \(I=[-a,1]\). Its real map is even, with a nondegenerate quadratic maximum and no other critical point on the core. Use the [analytic fixed-point equation and normalization](https://link.springer.com/article/10.1007/s00222-020-00949-8), [Buff's fixed-point description](https://www.math.univ-toulouse.fr/~buff/Preprints/Feigenbaum/Feigenbaum.pdf), and [the standard real attractor description, §2.1](https://arxiv.org/pdf/0805.1152). In particular \(F^2S=SF\) for \(S(x)=sx\), and the principal restrictive interval \(S(I)\) has disjoint interior from its image \(F(S(I))=[h,1]\), where \(h=F(a)\). Thus \(h\ge a^2\). Equality is impossible: the identity gives \(F(h)=a^2\), so if \(h=a^2\) then \(F(a^2)=F(a)\) contrary to strict decrease on the positive branch. In fact \(h>a\), since \(h\le a\) would give \(F(h)\ge F(a)=h>a^2\), also impossible. Write \(F(x)=1-cx^2+O(x^4)\) at zero, with \(c>0\).

Let \(C=\overline{\{F^j(0):j\ge0\}}\) be the standard perfect nowhere dense Cantor set, containing \(-a,0,1\). Write \(T=F S\). The fixed-point identity, applied to the critical orbit by induction, gives
\[
 C=S C\ \dot\cup\ T C,
 \qquad C\setminus\{0\}=\bigsqcup_{n\ge0}S^n T C,
 \qquad C\cap S^n I=S^n C.
\tag{1}
\]
Indeed the even and odd iterates are \(S F^j(0)\) and \(T F^j(0)\), and the two children lie in disjoint intervals. The second equality follows by repeatedly removing the central child, whose intervals shrink to zero. Each shell \(S^n T C\) has one sign and its absolute values lie in \([a^nh,a^n]\); these bands are disjoint since \(h>a\). In particular \(C\) contains no distinct mirrored pair, so evenness and strict radial monotonicity make \(F|_C\) injective. It is onto because \(F^{2^n}(0)=s^n\to0\), which puts the initial critical point in the closure of the later orbit. Thus \(F|_C\) is a homeomorphism; below we use its continuous inverse, not a global inverse of \(F\) on the interval.

Fix \(\gamma>1\). Give each open gap \(J=(u,v)\) of \(I\setminus C\) the new length
\[
                         w(J)=(v-u)^\gamma.
\]
Define an increasing coordinate \(H\) by taking the cumulative sum of the new lengths, with affine interpolation across each gap, and translate so \(H(0)=0\). More explicitly the contribution of a gap is zero to its left, rises linearly from zero to \(w(J)\) across it, and is \(w(J)\) to its right. The sum is uniformly convergent because the total old length is finite and \(\gamma>1\). It is strictly increasing because every nonempty interval meets a gap on an open interval. For points of \(C\), the difference \(H(v)-H(u)\) is the sum of the new gap lengths in \((u,v)\); it has no contribution from \(C\) itself. The pure-power weights scale exactly under \(S\). By (1), for \(x\in C\),
\[
                         H(Sx)=-a^\gamma H(x).
\tag{2}
\]
The sign comes from reversal of order, and the multiplicative factor from the gap lengths in the central child. Therefore the values \(G_C(Hx)=H(Fx)\) define a conjugate map on \(H(C)\) with
\[
            \frac{G_C^{2^{n+1}}(0)}{G_C^{2^n}(0)}=-a^\gamma.
\]
This is different from \(-a\), so the change in spatial scale itself is real.

## Nonzero derivatives at the old preimages are attainable

Fix \(x\in C\setminus\{0\}\). All sufficiently nearby pairs in \(C\) lie in a single strictly monotone branch near \(x\). Also every \(C\)-point in a sufficiently small neighborhood of \(F(x)\) has its unique \(C\)-preimage in this same branch, by continuity of the inverse on \(C\). Thus for \(u,v\in C\) close to \(x\), \(F\) maps the gaps between \(u,v\) bijectively to the gaps between \(F(u),F(v)\), reversing order if appropriate. The absolute divided difference of \(G_C\) is a weighted average of \((|F(J)|/|J|)^\gamma\) over those gaps, with weights \(|J|^\gamma\). By the ordinary mean value theorem on the old gaps, as both endpoints tend to \(x\) the signed divided difference tends to
\[
                        d(x)=\operatorname{sgn}(F'(x))|F'(x)|^\gamma .
\tag{3}
\]
In particular this has a nonzero value at any preimage of the critical point in \(C\), including the immediate predecessor of zero. This avoids the stationary-preimage obstruction in the first construction.

For completeness, these data extend to a genuine \(C^1\) unimodal map on \(H(I)\) with no extra stationary points. The only remaining local compatibility check on \(H(C)\) is at zero. For two points in the same shell \(S^nTC\), all points in the old interval have absolute values in the same radial band. Any other point of \(C\) mapping into its image must have absolute value in that band and hence belong to that shell. The same transport of gaps works there and bounds the absolute divided difference by \(O(a^{n\gamma})\), since \(F'\) vanishes to order one at zero.

For two points in different shells let \(n\) be the smaller depth. Their new coordinate separation is bounded below by a positive constant times \(a^{n\gamma}\). If they are on the same side, the scaled principal gap \(S^n(a^2,h)\) separates them (the next shell on the same side has depth at least \(n+2\)); if on opposite sides, the shallower point alone has distance at least that much from zero. The same lower bound works if one point is zero. Both image coordinates are at distance \(O(a^{2n\gamma})\) from \(H(1)\): all points of \(C\) in the image interval near 1 come from the scaled absolute-value set \(|S^n C|=a^n |C|\), because shallower shells have larger absolute value than \(a^n\). Under the strictly monotone radial map, the gaps in this absolute-value set map to those in the image interval. Their lengths grow by at most \(O(a^n)\) on applying \(F\), and the sum of the \(\gamma\)-powers of their original lengths is at most a constant times \(a^{n\gamma}\). The latter is finite since \(|C|\) here denotes the compact set \(\{|x|:x\in C\}\), in a bounded interval, and \(\gamma>1\). This gives the claimed image estimate. Thus all divided differences near zero tend to zero, matching the continuous extension of (3) there.

To fill a complementary gap of \(H(C)\), preserve the endpoint output values and endpoint derivatives. On a given side of zero let \(d_1,d_2>0\) be the absolute endpoint derivatives and \(m>0\) the absolute secant. Choose positive derivative magnitudes that are linear ramps from \(d_1,d_2\) to a constant \(d_*\) over a relative fraction \(\eta\) at each end and constant in between. Take \(0<\eta\le1/4\) sufficiently small and \(d_*=(m-\eta(d_1+d_2)/2)/(1-\eta)>0\). The integral gives exactly the desired secant. Apply the appropriate sign and integrate to obtain the extension. Zero is not a gap endpoint because \(s^n\in C\) approaches zero from both sides. At any accumulation of gaps their endpoint slopes and secants converge to the assigned derivative by the two-point estimates just proved; so does \(d_*\), uniformly in the allowed \(\eta\). Joining these intervals therefore gives the stated \(C^1\) extension, with (3) on the Cantor set and all gap slopes of the appropriate strict sign. This proves existence of the claimed regular inverse slopes; it does not assert a new multiplicative cascade.

## The quadratic asymptotic fails even along the Cantor set

Suppose, contrary to the test, that some extension has a full positive quadratic coefficient at its maximum, so that \(H(1)-G_C(y)=\kappa y^2+o(y^2)\) on \(H(C)\) near zero, with \(\kappa>0\). Take endpoints \(u<v\) of any gap within the outer hull \([h,1]\). For even \(n\), the pair \(a^n u,a^n v\) bounds a gap in the shell \(S^n TC\); its image is a gap in \(C\) by the radial-band check. The old image gap length is \(c,a^{2n}(v^2-u^2)+O(a^{4n})\) for those fixed endpoints. Hence its new length divided by \(a^{2n\gamma}\) tends to \(c^\gamma(v^2-u^2)^\gamma\). The hypothetical quadratic asymptotic together with (2) gives the same limit as \(\kappa(H(v)^2-H(u)^2)\). Since \(H(v)-H(u)=(v-u)^\gamma\), cancel the gap width to get
\[
                H(u)+H(v)=\frac{c^\gamma}{\kappa}(u+v)^\gamma .
\tag{4}
\]
The outer Cantor set is perfect and nowhere dense, so endpoints of arbitrarily small gaps approach every interior point of it. Passing to such endpoints in (4) forces
\[
             H(x)=D x^\gamma \quad(x\in C\cap[h,1]),
             \qquad D=2^{\gamma-1}c^\gamma/\kappa>0.
\]
Now for small outer gaps approaching any point \(x>0\) of the outer Cantor set, the definition of \(H\) would require \((v-u)^\gamma=D(v^\gamma-u^\gamma)\). But the right side divided by \(v-u\) tends to \(D\gamma x^{\gamma-1}>0\), whereas the left side divided by \(v-u\) tends to zero. Contradiction. The argument uses actual endpoints along the attractor, so no interpolation across the complementary intervals repairs it.

The same obstruction holds for gap weights \(w(J)=\omega(J)|J|^\gamma\) when \(\omega\) is positive and has positive finite limits \(\omega_0,\omega_1\) uniformly on gaps approaching 0 and 1, respectively (and the total weight is finite). Define the unweighted-power coordinate \(H_0\) by the previous construction. Then at scaled endpoints \(H(a^n x)=\omega_0 a^{n\gamma}H_0(x)+o(a^{n\gamma})\), by uniform comparison of every gap inside the scaled interval. On each scaled image gap the weight is asymptotic to \(\omega_1\) times its old length to the power \(\gamma\). In (4) this replaces \(H\) by \(H_0\) and multiplies its right-hand constant by \(\omega_1/\omega_0^2\). The shrinking-gap contradiction is unchanged. A continuous positive position-dependent multiplier therefore does not repair the tip.

**Disposition.** Gap powers introduced a different scale and removed the inverse-slope problem within the Cantor dynamics, but fail the original positive leading-order quadratic requirement. This is separate from the still-provisional stationary-preimage construction. A usable re-embedding must modify the relative scaling of individual gaps beyond an asymptotically common power multiplier, while preserving the inverse slopes and proving its actual multiplicative family cascade. No independent verification, world-priority claim or tally credit.
