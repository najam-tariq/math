# Superstable cascades in two quadratic-tip families with unequal spatial scales

December 6, 2026 Pacific. Hand continuation of the [explicit Feigenbaum construction](20261206-phase-d-frontier-ten-feigenbaum-exact-quadratic-tip.md) and the [admission](20261206-phase-d-frontier-ten-feigenbaum-admission.md). This gives a finite-parameter proof: two genuine, strictly ordered superstable period-doubling sequences in the original multiplicative families approach exactly the two proposed accumulation maps. Their critical return distances have distinct exponential rates. The maps here modify only the gap bridge and the outside extension of the earlier examples. The period-doubling limit uses exactly the earlier core mechanism.

## Construct a shape with enough room for finite parameters

Keep \(249/1000\le a\le1/4\), \(s=-a\), \(I=[-a,1]\), and \(h_0=1-a\). Use
\[
T(x)=1-a x^2,\qquad M=9/25,\qquad r=33/32,\qquad y_0=T(r).
\]
On \([-a,M]\) set \(F(x)=1-x^2/a\). On \([y_0,h_0]\) set \(F(x)=a^2+\sqrt{(1-x)/a}-1\). Join between \(M\) and \(y_0\) monotonically, with continuous derivative matching both endpoints and \(F'\le-51/50\). This is feasible using a constant negative derivative with short linear ramps to the endpoint derivatives. Indeed the required drop less the width is
\[
M-M^2/a-a^2-1/32+a r^2>1/100,
\]
while the width is less than \(38/100\). For the strict lower bound use \(M^2/a\le648/1245\), \(a^2\le1/16\), and \(ar^2\ge271161/1024000\). The mean drop per unit length is thus strictly greater than \(51/50\), and each prescribed endpoint derivative has larger magnitude. Taking the ramps sufficiently short and setting the middle slope by the integral gives the claimed bridge. In particular the entire \([a,h_0]\) is strictly expanding in absolute slope.

Define \(F\) on \([h_0,1]\) by the same tiled extension \(F(Tx)=sF(x)\) for \(x\in[0,1]\) as in the [original hand construction](20261206-phase-d-frontier-ten-feigenbaum-exact-quadratic-tip.md#construct-the-core). This uses the same endpoint values \(F(0)=1,\ F(h_0)=a^2\) and slopes \(F'(h_0)=-1/(2a)\), \(F'(1)=-1/a\); hence that \(C^1\) proof applies unchanged, including \(F(q)=F'(q)=0\) at the fixed point \(q\) of \(T\). Extend to \(u=-p=-1/2\) on the left, with \(F(u)=u\) and continuous derivative everywhere at least \(2\) on \([u,-a]\), ending with derivative \(2\). One can use an affine derivative with the correct average and endpoint. On the right extend the affine formula \(F(x)=-a-(x-1)/a\) to \(v=1+a(p-a)\), so \(F(v)=u\). Since \(v>r\), the above choice on \([y_0,h_0]\) ensures the useful exact identity
\[
F(Tx)=sF(x)\qquad(0\le x\le r).
\tag{1}
\]
For \(1\le x\le r\), both sides of (1) are \(a^2+x-1\); below 1 it is the defining identity.

As before, set \(P(x)=(x-u)/(v-u)\), \(f(y)=(F(P^{-1}y)-u)/(1-u)\), and \(\lambda_*=(1-u)/(v-u)\). In old coordinates the multiplicative family at \(\lambda=\sigma\lambda_*\) is
\[
G_\sigma(x)=\sigma F(x)-p(1-\sigma).
\]
The normalization, positivity, strict monotonicity and quadratic maximum are explicit. The component of \(|f'|<1\) containing the maximum lies in the parabola. For \(0.99<\sigma<1/\lambda_*\le25/24\), the left endpoint is fixed and repelling, and the graph lies above the diagonal up to \(a\): on the outer left this follows from slope \(2\sigma>1\); in the central piece up to \(a\) it follows from \(F\ge h_0\). At \(h_0\), the value is at most \(-1/2+(25/24)(a^2+1/2)<h_0\). The unique other fixed point is in \((a,h_0)\), with absolute derivative at least \(0.99\cdot51/50>1\). This checks the Appendix A conditions. At \(\sigma=1\), the identities \(F^2(sx)=sF(x)\), \(F(sx)=T(|x|)\) hold on \(I\). The [previous Cantor proof](20261206-phase-d-frontier-ten-feigenbaum-cantor-and-parameter-derivative.md#the-actual-period-doubling-attractor) therefore applies unchanged, as does exact critical return \(F^{2^n}(0)=s^n\).

## Exact recurrence on a shrinking parameter interval

Put \(\epsilon=1-\sigma\), \(\eta=1/16\), and \(b_n=-p\epsilon s^{-n}\). At a depth \(n\), write
\[
R_n(x)=s^{-n}G_\sigma^{2^n}(s^n x)=\sigma F(\sqrt{v_n(x^2)})+b_n .
\tag{2}
\]
For \(n=0\), take \(v_0(X)=X\), and use (2) for \(x\ge0\) and for negative \(x\) in the even parabolic region. The exact recurrence, on the domain of (2), is
\[
Y=\sigma\left[1-\frac{v_n(a^2X)}a\right]+b_n,\qquad
v_{n+1}(X)=\frac{1-\sqrt{v_n(Y^2)}}a,\quad X\in[0,1].
\tag{3}
\]
Indeed \(R_n(sx)=Y\) by the parabolic formula with \(X=x^2\). Then
\[
s^{-1}R_n(Y)=\sigma s^{-1}F(\sqrt{v_n(Y^2)})+b_n/s
=\sigma F(\sqrt{v_{n+1}(X)})+b_{n+1}
\]
by (1), since \(T(\sqrt{v_{n+1}(X)})=\sqrt{v_n(Y^2)}\). For this calculation we need \(Y\in[0,1]\), \(\sqrt{v_n(a^2X)}\le M\), and \(v_{n+1}(X)\in[0,r^2]\) at the particular \(X\) where the identity is used. We can compute (3) on \([0,1]\) without enforcing the last upper bound everywhere; the representation (2) then applies only at the \(X\)'s where it is needed, as checked below. The first step is explicit:
\[
v_1(X)=\sigma X+\frac{(1+p)\epsilon}{a}.
\]

Write \(w_n(X)=v_n(X)-X,\ m_n=w_n(0)\). Choose a positive parameter with \(m_1\le\eta\). At every step with \(n\ge1\), assume
\[
0<m=m_n\le\eta,\qquad -\tfrac3{10}m\le w_n'\le0,
\qquad |b_n|\le m/3,\quad \epsilon\le m/6.
\tag{4}
\]
These hold initially by the first-step formula, with \(\epsilon\le1/96\) and \(\sigma\ge79/80\). From (4), \(0<w_n\le m\) and \(v_n\) is increasing. The parabolic input in (3) has square at most \(a^2+m\le1/8<M^2\). For \(K=\sqrt{Y^2+w_n(Y^2)}\),
\[
\begin{split}
Y(X)&\ge3/4-(23/5)m\ge37/80,\\
57/80\le Y(0)&\le1-(18/5)m,\qquad Y(X)\le Y(0),\\
K(0)&\le Y(0)+m/(2Y(0))\le1-(18/5-40/57)m<1.
\end{split}
\]
Here \(1/2+1/a<23/5\); for the upper estimate on \(Y(0)\), use \(\sigma/a\ge(79/80)4\) and \(b_n\le m/3\). Since \(v_n\) is increasing, \(K(X)\le K(0)\). It follows that (3) has real nonnegative values and
\[
m_{n+1}\ge4(18/5-40/57)m>11m.
\tag{5}
\]
The slope cone continues even when the new central value exceeds \(\eta\). Differentiating (3) gives the exact product
\[
1+w_{n+1}'=\sigma(1+w_n'(a^2X))(1+w_n'(Y^2))Y/K.
\]
All four factors are in \((0,1]\), and \(1-Y/K\le m/(2Y^2)\). Thus
\[
0\le-w_{n+1}'\le
\left(\frac16+\frac35+\frac{3200}{1369}\right)m
< \frac3{10}\,m_{n+1}.
\]
If \(m_{n+1}\le\eta\), (5) also propagates the last two conditions of (4) because \(1/a<11\). At all such intermediate depths \(v_n(X)\le 1+\eta<r^2\), so (2) holds on all of \([-1,1]\). The renormalized map is even for \(n\ge1\), as its first original iterate is applied in the even parabolic part. The intermediate maps send \([-1,1]\) into itself. Their upper endpoint bound follows from
\[
R_n(0)=\sigma(1-m_n/a)+b_n \le 1,
\qquad R_n(0)>7/10,
\tag{6}
\]
by (4) and \(\sigma\ge79/80\); their lower bound follows from \(F(r)>-2/5\), \(|b_n|\le1/48\). Notice also \(R_n(sx)=Y(x^2)>0\) for \(|x|\le1\); the same positivity holds at \(n=0\). This verifies the arguments, ranges and signs used for the actual orbit, not only the formal iteration of (3).

## Obtain exact superstable roots at all sufficiently large depths

Let \(\epsilon_n\) be the first positive parameter where \(m_n=\eta\) with all earlier \(m_j\le\eta\). The first-step formula defines \(\epsilon_1\). On \([0,\epsilon_n]\), (3) constructs \(v_{n+1}\) continuously, and at \(\epsilon_n\) its central value is larger than \(11\eta\). Thus there is a first threshold \(\epsilon_{n+1}\in(0,\epsilon_n)\). This construction justifies its own induction domain; it needs no monotonicity of the whole family. Equation (5) also gives \(\epsilon_n\le\epsilon_1/11^{n-1}\).

At \(\epsilon_n\), use the sharper test at \(X=0\) with \(m=\eta\):
\[
K(0)^2\le (1-(18/5)\eta)^2+\eta
= (31/40)^2+1/16 < (41/50)^2.
\]
Hence \(m_{n+1}>18/25\). Along the same interval let \(\bar\epsilon_n\) be its first parameter with \(m_{n+1}=7/10\). It lies between \(\epsilon_{n+1}\) and \(\epsilon_n\). For \(0\le\epsilon\le\bar\epsilon_n\), the critical value representation for \(R_{n+1}(0)\) is valid, because \(v_{n+1}(0)\le7/10<1\), even if the terminal map on the whole of \([-1,1]\) is not described by (2).

The fixed point \(q\) of \(T\) is less than \(5/6\), by substituting \(5/6\) into \(T\). Thus \(q^2<25/36<7/10\), so \(F(\sqrt{7/10})<0\). On this interval
\[
|b_{n+1}|\le p\,\epsilon_1\, a^{-n-1}/11^{n-1}\longrightarrow0 .
\]
It follows that \(R_{n+1}(0)<0\) at \(\bar\epsilon_n\) for all sufficiently large \(n\). At \(\epsilon=0\) it is 1. There is a root \(e_{n+1}\in(\epsilon_{n+1},\bar\epsilon_n)\), the lower endpoint being excluded by (6) whenever \(m_{n+1}\le\eta\). Choose the first such root from the limiting parameter side. These roots are strictly ordered:
\[
0<e_{n+2}<\epsilon_{n+1}<e_{n+1}<\epsilon_n.
\]
Therefore the physical parameters \(\lambda_{n+1}=\lambda_*(1-e_{n+1})\) strictly increase to \(\lambda_*\).

At each root the critical point has **least** period \(2^{n+1}\), since all smaller dyadic returns are nonzero by (6), and its multiplier is zero. The orbit has the actual period-doubling kneading word: at the terminal depth \(R_n^2(0)=0\) and \(R_n(0)>0\). For earlier depths iterate \(R_j^2(sx)=sR_{j+1}(x)\), using the intermediate range in (6) and \(R_j(sx)>0\). At the physical \(k\)-th return, \(0<k<2^{n+1}\), the sign is \((-1)^{\nu_2(k)}\), where \(\nu_2(k)\) is the exponent of \(2\) in \(k\). Indeed an odd iterate at its own depth is positive, and dividing out each power of two rescales by \(s\). At the base depth the even iterates stay in \([-a,a]\), where the true map is even; no reflection is imposed on its full domain. This is the same truncated word as at the binary Cantor attractor, not just a sequence of periodic orbits of the right cardinalities.

## Narrow the possible interference with the first-new-zero convention

Fix large \(n\) and \(0\le\epsilon<e_{n+1}\). The previous levels through \(n\) are controlled. Let \(m=v_{n+1}(0)\), \(H(x)=\sigma F(x)+b_{n+1}\), and \(Q\) the unique zero of \(H\) on \([0,1]\). Uniformly for these parameters \(Q\in[81/100,85/100]\) and \(|b_{n+1}|<1/100\) for large \(n\), because it converges to \(q\in(81/100,85/100)\). The following strict comparison holds for \(a\le x<Q\):
\[
x^2+H(x)^2<Q^2.
\tag{8}
\]
On \([a,h_0]\) the expanding descending bridge gives \(0<H(x)\le1-x+1/100\). The convex quadratic \(x^2+(1-x+1/100)^2\) is less than \(13/20\) at both endpoints of \([249/1000,751/1000]\), hence throughout. For \(h_0\le x<Q\), \(H(x)\le a^2+1/100<1/12\) and \(|H'(x)|<5\). The derivative bound is direct from (1): on its first tile \(|F'(T x)|=|F'(x)|/(2x)\le 1/a\). For \(0<x\le M\) this is equality; from \(M\) to \(y_0\) the interpolated derivative is bounded by the larger endpoint magnitude \(2M/a\), and above \(y_0\) the explicit square root has smaller magnitude. Subsequent tiles contract derivative magnitudes by at least the factor \(1/(2h_0)\le2/3\). If \(Q-x\le1/25\), then \(H(x)^2\le25(Q-x)^2\le Q-x<(Q-x)(Q+x)\). Otherwise use \(H(x)^2<(1/12)^2\) against \((Q-x)(Q+x)>(1/25)(81/100+3/4)\). This proves (8).

Suppose \(m\ge\eta\) before the chosen root \(e_{n+1}\). Since \(R_{n+1}(0)=z=H(\sqrt m)>0\) before that root, \(\sqrt m<Q\), and \(\sqrt m\ge1/4\ge a\). Equation (3) and the above derivative product ensure \(v_{n+1}'\le1\) on the constructed profile, even when \(m>\eta\). Thus \(v_{n+1}(z^2)\le m+z^2<Q^2\) by (8). This is an input where (2) is valid, and it gives \(R_{n+1}(z)>0\). In particular a period-\(2^{n+2}\) superstable root **cannot** intervene at a parameter where \(m_{n+1}\ge\eta\). An intervening root on the far side of the first threshold can occur only if \(m_{n+1}\) subsequently drops below \(\eta\). The earlier cone for spatial slope does not itself rule out that parameter recrossing. This reduces the branch issue to a concrete monotonicity or recrossing test.

## Spatial consequence and scope

At the superstable parameters of period \(2^{n+1}\), write \(c=P(0)\) and \(g_\lambda=\lambda f\). By (6) and the affine coordinate change,
\[
\frac{7}{10(v-u)}a^n
<
\left|g_{\lambda_{n+1}}^{2^n}(c)-c\right|
\le\frac{a^n}{v-u}.
\tag{7}
\]
Hence the \(n\)-th root of the middle quantity tends to \(a\); it does not depend on any limiting-amplitude assumption. A finite nonzero \(r=1\) spatial scaling limit in Feigenbaum's [printed p. 46, equation (35)](https://sites.math.rutgers.edu/~zeilberg/Bio21/MF78.pdf#page=23) would force \(\alpha=1/a\). The paper's [printed p. 47 accumulation-map formulation](https://sites.math.rutgers.edu/~zeilberg/Bio21/MF78.pdf#page=24) gives a separate exact check with \(\lambda\) held at \(\lambda_*\): the displacement is exactly \(s^n/(v-u)\) and the normalized first return equals \(F\) at every level. Thus for \(a=1/4\) and \(a=249/1000\), both in the same quadratic class, the required spatial factors are respectively \(4\) and \(1000/249\). No reported decimal approximation is used in the contradiction, and this does not make a claim about parameter ratio \(\delta\).

**Scope before scoring.** These are genuine ordered sequences of roots for the exact multiplicative families and polynomial critical tips. We choose first roots when moving from the limiting parameter at each depth. [Appendix B, printed p. 49](https://sites.math.rutgers.edu/~zeilberg/Bio21/MF78.pdf#page=26) describes a computational rule choosing the first new zero when *increasing* the parameter from the preceding root. The calculation above excludes interference while the central profile is above its first threshold; it does not establish the absence of all recrossings or all earlier roots. The spatial formulation at the limit is exact for the constructed cascades. Also the nonturning stationary precritical point remains part of each model: neither the abstract nor the explicit regularity conditions on printed pp. 27 and 48 exclude it, but some stricter later unimodal formulations do. Keep the campaign score provisional pending a focused check of the original branch convention, intended scope and close prior art, rather than claiming these examples refute later smooth universality theorems.
