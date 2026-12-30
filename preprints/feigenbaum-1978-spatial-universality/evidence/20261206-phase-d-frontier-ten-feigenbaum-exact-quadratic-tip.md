# Different spatial scales with the same exactly quadratic maximum

December 6, 2026 Pacific. Solo hand construction for the [admitted Feigenbaum target](20261206-phase-d-frontier-ten-feigenbaum-admission.md). There are explicit globally \(C^1\) shapes satisfying the four printed Appendix A conditions, each with a genuinely quadratic tip, for which one parameter has an infinite period-doubling attractor with exact spatial scale \(1/a\). Two different rational \(a\)'s work. This is a provisional candidate for the original universality assertion at the infinite attractor. The publication connection that remains to be established is explained below.

## Why the available self-similar graph is not this witness

If a germ satisfies \(F(c)-F(c-bh)=b^2[F(c)-F(c+h)]\), \(0<b<1\), and has two-sided leading coefficient \(K=\lim_{h\to0}[F(c)-F(c+h)]/h^2>0\), the ratio at any fixed small \(h\) equals the ratio at all \((-b)^nh\), hence equals \(K\). Therefore the whole germ in the contracting neighborhood is exactly parabolic. This excludes a repeated nonparabolic profile from [*Chaotic Period Doubling*, §3.2](https://arxiv.org/pdf/0710.0667#page=11) as a witness with Feigenbaum's full two-sided hypothesis. Those examples allow a subsequential coefficient. In the construction below the tip is literally quadratic; self-similarity is imposed on the **return** by modifying the other branch. The earlier paper is the lead for trying low regularity but the explicit function, verification and varying scales below are derived here.

## Construct the core

Fix \(249/1000\le a\le1/4\), set \(s=-a\), \(I=[-a,1]\), \(h_0=1-a\), and \(T(x)=1-a x^2\) for \(0\le x\le1\). Define \(F(x)=1-x^2/a\) on \([-a,a]\). On \([a,h_0]\), use initial value \(F(a)=h_0\) and derivative
\[
 F'(x)=-2(1-t)-\frac{t}{2a}+C t(1-t),\quad
 t=\frac{x-a}{1-2a},\quad
 C=6\left(1+\frac1{4a}-\frac{1-a-a^2}{1-2a}\right).
\]
Integrating in \(t\) gives \(F(h_0)=a^2\). The endpoint slopes are \(-2\) and \(-1/(2a)\). Also \(C<39/10\): \(1+1/(4a)\le1+250/249\) and \((1-a-a^2)/(1-2a)\ge1375/1004\) directly on this range. Since \(-1/(2a)\le-2\) and \(t(1-t)\le1/4\), \(F'(x)\le-41/40\) throughout the gap bridge.

Extend to \([h_0,1]\) by \(F(Tx)=-aF(x)\). The intervals \(T^n[0,h_0]\), \(n\ge0\), tile \([0,1]\) up to their shared endpoints and the unique fixed point \(q\) of \(T\): \(T[0,1]=[h_0,1]\), and \(T\) is a contraction of constant at most \(2a\), with \(T(1)=h_0\) and \(T(0)=1\). On that tile use \(F(T^n x)=(-a)^n F(x)\) and set \(F(q)=0\). At \(h_0=T^2(0)\) the specified value \(a^2\) matches the iterated value; propagating gives agreement at every shared endpoint. The extension is strictly decreasing on the right: \(T\) and multiplication by \(-a\) reverse signs together, the tiles fit continuously, and values on the two sides of \(q\) have opposite signs. Values in either side tend to zero as the tiles approach \(q\), giving continuity.

For \(x\) near zero the formula gives \(F(Tx)=-a+x^2=-a+(1-Tx)/a\). In particular \(F(1)=-a\) and \(F'(1)=-1/a\). At the first seam \(h_0=T(1)\), the chain rule gives right derivative \((-a)(-1/a)/(-2a)=-1/(2a)\), the derivative prescribed from the left. Iterating \(T\) matches all subsequent seams. The finite first tile near \(T(0)=1\) has no derivative singularity by the explicit affine formula. The only remaining point for \(C^1\) is \(q\). The range of \(T\) gives \(q\ge h_0>1/2\), so \(|T'(q)|=2aq>a\). All high tiles lie in one neighborhood where \(a/|T'|\le\kappa<1\). The supremum of \(|F'|\) on successive high tiles contracts by at least \(\kappa\) under the derivative equation. Since \(F\) is continuous at \(q\), the mean value theorem on each side implies differentiability there with derivative zero and continuity of the derivative. Thus there is a flat inflection on the strictly decreasing branch at \(q\), not an additional extremum. The maximum at 0 remains exactly parabolic.

## Verify the infinite attractor and its scale

For \(x\in I\), \(sx\in[-a,a^2]\) and \(F(sx)=1-a x^2=T(|x|)\). When \(x<0\) both \(x,|x|\) lie on the central parabola, so \(F(|x|)=F(x)\). Thus
\[
 F^{2}(sx)=sF(x),\qquad F(s I)=[h_0,1],
\]
and \(sI=[-a,a^2]\) and \(F(sI)\) are disjoint. The map \(F:I\to I\) is onto; in particular \(F^2(sI)=sI\). Conjugating each first return by \(x\mapsto sx\) gives \(F^{2^n}(s^nx)=s^nF(x)\) for every \(x\in I\), and the two subintervals of the next first return are again disjoint. The associated trapping sets
\[
A_n=\bigcup_{j=0}^{2^n-1}F^j(s^nI)
\]
are compact, nested and invariant. For disjoint period bands, induct on \(n\): at the old return section each of the two children is sent to the other under the old return map; any intersection of their \(j\)-th images before that return would still be an intersection at the return. Their disjointness there follows from the displayed base identity, scaled by \(s^n\). Bands over distinct old bands are already separated by induction.

The set \(A=\bigcap_n A_n\) attracts all but countably many points in \(I\) in distance. Indeed the only way to fail to enter \(A_1\) is to remain in \((a^2,h_0)\). As \(F(a)=h_0\) and \(F(h_0)=a^2\), an orbit remaining in that gap lies in \((a,h_0)\), where \(|F'|\ge41/40\). The unique fixed point \(p\) in \((a,h_0)\) is the only survivor, since the distance to \(p\) strictly expands by that factor. After entering \(A_1\), an orbit visits \(sI\), where the first return is the scaled copy of the same map. Repeat at each level. A failure at any level means hitting a scaled copy of \(p\); its iterated preimage set is countable because each value has at most two preimages. For every other orbit, membership in each \(A_n\) is eventual and permanent, and nested compactness gives convergence in distance to \(A\). The critical orbit lies in every \(A_n\), and
\[
d_n=F^{2^n}(0)=s^n,\qquad d_{n+1}/d_n=-a .
\]
The distinct \(d_n\) make the attractor infinite and exhibit period doubling at every level. As a second scale check, the normalized local return \(F^{2^n}(d_n x)/d_n\) is exactly \(F(x)\) each time, and its second derivative at zero is \(-2/a\); there is no approximation or limit interchange. Taking \(a=1/4\) or \(249/1000\) gives two unequal spatial scales at order \(z=2\).

## Fit the original multiplicative family

Let \(u=-(1+a)\), \(v=1+a\). Extend \(F\) on \([u,-a]\) by the line through \((u,u)\) of slope 2, and on \([1,v]\) by the line through \((1,-a)\) of slope \(-1/a\). Both match values and derivatives at the joints and \(F(u)=F(v)=u\). Put \(P(x)=(x-u)/(v-u)\),
\[
 f(y)=\frac{F(P^{-1}y)-u}{1-u},\qquad
 \lambda_*=\frac{1-u}{v-u}=\frac{2+a}{2+2a}.
\]
Then \(\lambda_* f=P\circ F\circ P^{-1}\), \(0<\lambda_*<1\), and \(f\) is a positive hump on \((0,1)\), with endpoints zero and maximum one. Its derivative threshold \(|f'|<1\) in the component containing the maximum lies in the strictly concave parabolic piece; it corresponds to \(|x|<a\lambda_*/2\). The two-sided quadratic coefficient is positive.

Check Appendix A's fixed-point clause on the full interval \(0.99\,\lambda_*<\lambda<1\). In the old coordinate the map is \(u+\sigma(F(x)-u)\), \(\sigma=\lambda/\lambda_*\in(0.99,10/9]\). Its left endpoint is repelling (derivative \(2\sigma>1\)); elsewhere to the left of \(-a\) the line lies strictly above the diagonal. Between \(-a\) and 0 the value is at least \(u+0.99\cdot2\ge0.73>0\). On the strictly decreasing branch there is exactly one fixed point: at \(a\) the graph is above the diagonal by the same bound, and at \(h_0\) its value is at most \((1+a+10a^2)/9\le5/24<h_0\). The nonzero fixed point is therefore in \((a,h_0)\) and is repelling since \(\sigma|F'|>0.99\cdot41/40>1\). This checks all four of the Appendix's printed assumptions for both rational examples. The return ratios are unchanged by the affine coordinate \(P\). The global \(C^1\) model has one maximum, strict monotonicity on either side and one nonturning stationary point; smoother and nonvanishing-derivative versions of period-doubling theorems should not be conflated with these hypotheses.

## Remaining scope and priority

The explicit infinite attractors and different spatial scales concern actual \(\lambda f\) maps. In normalized coordinates an even extension also satisfies Feigenbaum's functional equation (38) on \([-1,1]\) with \(\alpha=1/a\), by the first-return identity. Multiple solutions of that equation, by themselves, would not refute the physical claim. The proof above separately supplies attraction and period doubling. What it does **not** prove is that \(\lambda_*\) is approached by the specific sequence of superstable \(\lambda_n\) in the *same* family as defined in (35), or that the paper's phrase “all infinite attractors” unambiguously includes the accumulation dynamics irrespective of that parameter approach. Next decisive test: establish existence of superstable parameters converging to \(\lambda_*\) in each multiplicative family, or prove the exact published accumulation-map assertion independently of (35). In particular, avoid using a generic transversality assumption that the present family is not known to satisfy. Also examine whether the extra nonturning stationary point is excluded elsewhere in the full original's intended class despite the explicit Appendix. The [admission note](20261206-phase-d-frontier-ten-feigenbaum-admission.md) separates older results and the low-regularity lead. Provisional and unscored; no independent review, kernel compilation or world-priority claim.
