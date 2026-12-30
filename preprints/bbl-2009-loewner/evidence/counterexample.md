# Strict determinantal comparison without Loewner order

4 December 2026. A counterexample to Question 4.1 of Borcea, Brändén and Liggett, [*Negative dependence and the geometry of polynomials*](https://arxiv.org/abs/0707.2340v1), first public in 2007. See the [original preprint, p. 26](https://arxiv.org/pdf/0707.2340v1#page=26) and the [source and prior-art screen](source-and-prior-art.md).

For positive semidefinite matrices \(A,B\) and \(Z=\operatorname{diag}(z_1,\dots,z_n)\), put
\[
 P_X(z)=\frac{\det(I+XZ)}{\det(I+X)}.
\]
The question asks whether \(P_A\unlhd P_B\) in the paper's order on strongly Rayleigh measures implies \(A\preceq B\) in Loewner order. For this counterexample we verify a single proper-position step, \(P_A\ll P_B\): by Theorem 4.11 and Definition 4.1 this is sufficient for \(P_A\unlhd P_B\) without using chains of length greater than one or limits.

Take
\[
 A=\begin{pmatrix}2&1\\1&2\end{pmatrix},\qquad
 B=\begin{pmatrix}3&-2\\-2&3\end{pmatrix}.
\]
They are real symmetric and positive definite: their real quadratic forms are \(r^2+s^2+(r+s)^2\) and \(r^2+s^2+2(r-s)^2\), respectively. Yet \(B-A=\left(\begin{smallmatrix}1&-3\\-3&1\end{smallmatrix}\right)\) has quadratic form \(-4\) at \((1,1)^T\). Thus the claimed conclusion fails.

The generating polynomials, with real strictly positive coefficients and value 1 at \((1,1)\), are
\[
 P_A=\frac{1+2z_1+2z_2+3z_1z_2}{8},\qquad
 P_B=\frac{1+3z_1+3z_2+5z_1z_2}{12}.
\]
They are distinct (the constant terms already differ). To check stability and proper position, let \(D=\operatorname{diag}(1,-1)\), \(J=(1,1)^T(1,1)\), and \(B'=DBD=A+J\). The unnormalized determinant \(p_X=\det(I+XZ)\) satisfies \(p_{B'}=p_B\) since \(D\) commutes with \(Z\). Write \(M=A+Z^{-1}\). For \(z_1,z_2\) in the upper half-plane and any \(\lambda\) with \(\operatorname{Im}\lambda\le0\), the matrix \(M+\lambda J\) is invertible, since for any nonzero \(v=(v_1,v_2)^T\) the imaginary part of its quadratic form is
\[
 \operatorname{Im}(1/z_1)|v_1|^2+
 \operatorname{Im}(1/z_2)|v_2|^2+
 \operatorname{Im}(\lambda)|v_1+v_2|^2<0.
\]
Taking \(\lambda=0,1\) proves that both input generating polynomials are strongly Rayleigh.

For \(w\) in the upper half-plane, let \(a=1+3w/2\), also in the upper half-plane. The determinant \(\det(M+\lambda J)\) is affine in \(\lambda\), as is seen by expanding the \(2\times2\) determinant: the two \(\lambda^2\) terms cancel. Therefore
\[
 P_B+wP_A=\frac{z_1z_2\,a}{12}
             \det\bigl(M+a^{-1}J\bigr).
\]
Every factor is nonzero. Indeed \(\operatorname{Im}(a^{-1})<0\) so the same quadratic form calculation gives invertibility. By Theorem 4.11(2), this proves the requisite proper position in the stated orientation. The hypotheses hold and \(A\npreceq B\), as required.

Diagonal sign conjugation is the mechanism, not a degeneracy of the comparison: the measures here really are different and satisfy the stronger one-step relation. The example refutes the comparison of the *specified matrices*. It makes no claim against a revised question that permits changing the representatives by diagonal phase conjugation.

The companion [Lean file](BBLLoewner.lean) checks the two explicit polynomial nonvanishing statements, the normalized one-step comparison, the nonnegativity of the two real matrix forms and the negative witness for the difference. See the [compiler receipt](lean-verification.json): exit code 0, no unfinished proofs, and no added axioms. The pen-and-paper determinant expansions identify those formulas with the matrices in the exact original statement.
