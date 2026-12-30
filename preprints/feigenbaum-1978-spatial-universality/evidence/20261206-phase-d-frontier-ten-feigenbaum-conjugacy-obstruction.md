# What a slope repair by coordinate change would require

December 6, 2026 Pacific. Solo hand test for the [provisional Feigenbaum construction](20261206-phase-d-frontier-ten-feigenbaum-first-zero-and-scope.md), [Feigenbaum 1978, pp. 31–35](https://sites.math.rutgers.edu/~zeilberg/Bio21/MF78.pdf#page=8). Tested a concrete repair: keep the original period-doubling orbits and spatial scales by conjugacy, modifying the coordinate where the right branch has a nonturning stationary point. A coordinate change that is regular on a neighborhood of the original maximum cannot restore nonzero slopes along all precritical trajectories. Moreover no slope repair can simultaneously conjugate the whole original multiplicative family by a fixed coordinate change regular at the maximum. This leaves the witness provisional.

## Forced flattening at infinitely many precritical points

Let \(s=-a\), \(T(x)=1-a x^2\), \(T(q)=q\), and \(F\) be either model of the [finite parameter construction](20261206-phase-d-frontier-ten-feigenbaum-superstable-cascade.md) at the accumulation map. On the base tile \(J=[0,1-a]\), \(a^2\le F(x)\le1\); on the translated tiles \(T^j J\), \(F(T^j x)=s^j F(x)\). Put \(b=2aq\) and \(\beta=\log a/\log b>1\) because \(a<b<1\). The flatness is two-sided with a definite order in the following comparison sense:
\[
|F(q+h)|\asymp |h|^\beta \qquad (h\to0).
\]
Indeed \(T(q+h)-q=-b h(1+h/(2q))\). Along successive iterates from \(J\), \(|T^j x-q|\le (2a)^j |x-q|\), and the factors \(1+(T^j x-q)/(2q)\) are uniformly bounded away from zero. The sum of the absolute logarithms of these factors is uniformly bounded, by the geometric decay (on the allowed interval the logarithm is Lipschitz as a function of the relative displacement). Thus \(|T^j x-q|\asymp b^j\) uniformly on \(J\) since the base tile is a positive distance from \(q\), whereas \(|F(T^j x)|\asymp a^j\). The tiles cover near \(q\) on both sides. This proof does not assume a limiting Taylor coefficient at \(q\).

Write \(q_n=s^n q\) for \(n\ge0\). The exact return identity gives
\[
F^{2^n}(q_n)=0,\qquad
|F^{2^n}(q_n+h)|\asymp |h|^\beta
\]
for fixed \(n\) as \(h\to0\). There is no visit to zero before the stated return: otherwise zero would be periodic, contrary to \(F^{2^j}(0)=s^j\) for all \(j\ge0\).

Suppose \(G=H\circ F\circ H^{-1}\) is \(C^1\), \(H\) is an increasing homeomorphism differentiable with positive derivative at zero, and all original-map steps of \(G\) along the orbit from \(H(q_n)\) to \(H(0)\) have nonzero derivatives before the hit. Then \(G^{2^n}\) has a nonzero derivative at \(H(q_n)\). By conjugacy and first-order expansion at both ends,
\[
\begin{aligned}
|H(q_n+h)-H(q_n)|
&\asymp |G^{2^n}(H(q_n+h))-H(0)|\\
&=|H(F^{2^n}(q_n+h))-H(0)|
\asymp |h|^\beta .
\end{aligned}
\]
Consequently \(H'(q_n)=0\) for every such regularized return. If all returns are regularized this forces zeros of \(H'\) accumulating at \(0\), incompatible with \(H\) being \(C^1\) on a neighborhood of zero and having \(H'(0)>0\). In particular a change localized near \(q\), or any change affine near zero, fails at large depth. One can also check the latter directly: if \(H\) is affine near zero, then for large \(n\) it is affine on \(s^n I\), and the entire normalized \(2^n\)-return of \(G\) there is the old \(F\) after canceling that affine factor. Its flat inverse of zero remains.

This condition is compatible in principle with a merely differentiable coordinate at zero whose derivative is not continuous there. Under that weaker assumption the spatial ratio is still \(s\), since \((H(s^n)-H(0))/s^n\to H'(0)\). The argument does not exclude constructing such a coordinate, nor does it show that a coordinate produces a valid \(C^1\) new map or a new parameter cascade.

## Conjugating the whole multiplicative family is more restrictive

In the old coordinate the family is \(F_\sigma=D_\sigma\circ F\), where \(D_\sigma(y)=u+\sigma(y-u)\), \(u=-1/2\). A simultaneous conjugacy by \(H\) to a multiplicative family with common base \(\widetilde u=H(u)\), allowing a scalar reparametrization \(\tau(\sigma)\) with \(\tau(1)=1\), must satisfy
\[
H(u+\sigma(y-u))-\widetilde u
=\tau(\sigma)(H(y)-\widetilde u)
\quad (y\in\operatorname{ran}F).
\]
This follows by substituting \(y=F(x)\) in the conjugated equations and using the relation at \(\sigma=1\). The range interior contains both zero and \(q\). At \(y=0\) the identity shows that \(\tau\) is differentiable at \(1\), with \(\tau'(1)=(-u)H'(0)/(H(0)-\widetilde u)>0\). At every other interior \(y\), differentiate in \(\sigma\) at \(1\); by the affine change from \(\sigma\) to the argument of \(H\) this gives the *ordinary* derivative of \(H\) there, with no global smoothness assumption:
\[
(y-u)H'(y)=\tau'(1)\bigl(H(y)-\widetilde u\bigr)>0 .
\]
In fact integration makes \(H(y)-\widetilde u\) a positive constant times \((y-u)^{\tau'(1)}\) on the range interior. A one-sided range of parameters approaching \(1\) from below already forces the strictly positive left derivative, enough for the contradiction at \(q\). But a repair of the \(n=0\) inverse requires \(H'(q)=0\) by the preceding calculation. Thus the exact family cascade cannot be inherited by simultaneous conjugacy. A different coordinate could be used solely to design the limiting map, but the actual multiplicative family through that map would need its own cascade proof.

## Disposition

The published pp. 31–35 use continuity of orbit scaling and nonvanishing inverse slopes in the iterative shape discussion; p. 37 also states the claimed basin includes the Appendix A class. The latter supports taking low regularity seriously, but it does not remove the Phase D intended-scope issue for a stationary preimage in a limiting return. No promotion. Reopen only on a new construction that keeps nonzero precritical slopes and controls its own parameter family, a singular coordinate that meets both those constraints by a fresh proof, or source evidence resolving the exact intended scope. No computational witness search or independent verification.
