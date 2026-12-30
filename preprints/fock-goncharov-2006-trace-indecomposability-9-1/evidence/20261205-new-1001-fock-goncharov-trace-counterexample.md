# A nonperipheral monodromy trace that splits in the positive Laurent semiring

December 5, 2026, America/Los_Angeles. Solo hand proof of a counterexample to [Fock–Goncharov Conjecture 9.1, printed p. 141](20261205-new-1001-fock-goncharov-trace-source.md). See the [exact-claim prior-art screen](20261205-new-1001-fock-goncharov-trace-prior-art.md).

**Result.** On the once-punctured genus-two surface and with \(m=n=2\), take a curve that goes twice around one cuff of an interior pair of pants and once around a second cuff in reverse. Its trace of square is the sum of two nonzero elements of the original integral positive Laurent semiring. All three cuffs used in the proof are essential and nonperipheral in the ambient surface.

## Surface, loop, and trace convention

Make the surface by gluing an ordinary pair of pants \(P\) to a second pair of pants with one interior point removed, matching their three cuffs. Based oriented loops \(a,b,c\) around the cuffs of \(P\) can be chosen with \(abc=1\). Choose \(\delta=a^2b^{-1}\). Its abelianization in \(\pi_1(P)\) is \((2,-1)\), so it is neither trivial nor conjugate to any power of a cuff, whose abelianizations lie in the directions \((1,0),(0,1),(1,1)\). The pants are incompressible. In a complete Fuchsian metric the geodesic cuffs bound a geodesic pair of pants, and the geodesic of \(\delta\) lies in its interior: a lift of the pants bounded by the cuff lines is convex, and an axis lies on its boundary only for a peripheral class in the pants. Thus \(\delta\) is nonperipheral in the ambient surface. This witness uses the actual quantifier on loops in Corollary 9.2(a), without claiming that \(\delta\) is simple.

For a projective element \(g\), let \(\tau(g)=\operatorname{tr}(\widetilde g)^2\) for either determinant-one lift. The invariant in Conjecture 9.1 at power two is \(P(g)=\operatorname{tr}(\widetilde g^2)=\tau(g)-2\), by Cayley–Hamilton. The sign of the lift affects neither polynomial.

## Positivity and integral powers in every chart

For a loop \(g\), in the square roots of the shear coordinates of any ideal triangulation the determinant-one holonomy is represented, up to conjugation and sign, by a product of left and right turn matrices
\[
 L=\begin{pmatrix}1&1\\0&1\end{pmatrix},\qquad
 R=\begin{pmatrix}1&0\\1&1\end{pmatrix}
\]
and edge matrices \(\operatorname{diag}(x^{1/2},x^{-1/2})\), with orientations handled by the corresponding shear-coordinate convention. This is the [rank-two monodromy formula](https://doi.org/10.1007/s00209-023-03355-x) stated in the introduction there, the \(PGL_2\) instance of the original snake formula. These are precisely the charts at issue: in [Fock–Goncharov §6.1, p. 72](https://www.numdam.org/article/PMIHES_2006__103__1_0.pdf#page=72), the atlas uses a triple-flag factor per triangle and a Cartan parameter on each oriented internal edge. For rank two the triple of distinct projective lines has no moduli and the edge parameter is the cross ratio (the explicit rank-two description is in [§6, p. 83](https://www.numdam.org/article/PMIHES_2006__103__1_0.pdf#page=83)); the resulting coordinates are the shear coordinates, with no additional triangle coordinates. Reversing coordinate conventions that invert an edge variable does not alter the positive Laurent property.

Every entry of the product has nonnegative integer coefficients in the square-root variables. On positive real shear coordinates its trace is positive, so this trace equals the positive trace of the determinant-one matrix (the sign is fixed by that real evaluation). The trace of its square and the square of its trace are Laurent polynomials with nonnegative integer coefficients in the same variables. Since \(P(g)\) and \(\tau(g)\) are projective invariants, they lie in the original rational function field. Changing signs of the individual formal square roots rules out all odd powers, proving both belong to \(\mathbf L_+\), with *integer exponents*, for the loops used below.

On the positive real locus let \(x,y,z\) denote the positive determinant-one traces of \(a,b,c\). For geodesic pants one can choose determinant-one lifts with negative traces on all three oriented cuffs and product identity; see the negative Fricke octant in [Goldman, Theorem 4.1.1](https://arxiv.org/pdf/0901.1404#page=41). Thus with *positive* lifts \(A,B\) of \(a,b\) one has \(\operatorname{tr}(AB)=-z\). The product \(xyz\) is itself projectively invariant: it equals \(-\operatorname{tr}(A)\operatorname{tr}(B)\operatorname{tr}(AB)\), unchanged under either sign choice. In each chart the positive traces of the three cuffs multiply to a positive Laurent expression for this invariant in the square-root variables. The same sign-change argument gives integer exponents, so \(xyz\in\mathbf L_+\). Identities checked on the positive real locus hold as identities of rational functions, since positive real points of a birational shear chart are Zariski dense.

## Explicit positive sum

By Cayley–Hamilton and the elementary trace identity for \(SL_2\),
\[
 \operatorname{tr}(AB^{-1})=xy+z,
 \qquad
 \operatorname{tr}(A^2B^{-1})=x(xy+z)-y=(x^2-1)y+xz.
\]
Consequently \(P(\delta)=F_1+F_2\), where
\[
 \begin{aligned}
 F_1&=x^2z^2,\\
 F_2&=x^2(x^2-2)y^2+(y^2-2)+2(x^2-1)xyz .
 \end{aligned}
\]
Indeed their sum is \(((x^2-1)y+xz)^2-2\). We have already shown \(x^2,y^2,z^2,x^2-2,y^2-2,xyz\in\mathbf L_+\), and \(x^2-1=(x^2-2)+1\). Closure under sums and products proves positivity with integral exponents across the atlas. Both summands are nonzero on the positive real locus. This is a decomposition into two nonzero elements of exactly the semiring in the printed conjecture.

**Scope and provenance.** The loop is non-simple, which Corollary 9.2(a) and Conjecture 9.1 do not exclude. This result does not disprove an atomicity statement confined to powers of simple loops. The determinant-one even trace, not an arbitrarily scaled matrix representative, is used throughout. I derived and checked this counterexample by hand in the current native research chat. No independent review or world-priority claim.
