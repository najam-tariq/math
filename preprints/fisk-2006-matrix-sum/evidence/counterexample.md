# Positive-definite coefficient matrices can give a Hurwitz-unstable determinant

4 December 2026. Counterexample to Steve Fisk's [*Polynomials, roots, and interlacing*](https://arxiv.org/abs/math/0612833v1), [2006 v1, Question 213, printed p. 724](https://arxiv.org/pdf/math/0612833v1#page=738), retained as [2008 v2, Question 193, printed p. 742](https://arxiv.org/pdf/math/0612833v2#page=755). The [source and prior-art check](source-and-prior-art.md) is separate.

Fisk asks whether \(\det(\sum_{j=1}^{n}g_j(x)M_j)\) is Hurwitz stable whenever the inputs \(g_j\) are in his \(\mathcal P^{\rm pos}(r)\) and \(M_j\) are positive-definite matrices. Here all the polynomials must be real-rooted of the same degree \(r\), with every coefficient positive; the determinant being Hurwitz stable requires no zero in the open right half-plane.

Take \(n=2,r=3\), and set
\[
 g(x)=(x+1)(x+2)(x+3),\qquad
 h(x)=(x+29)(x+41)(x+65).
\]
Both have degree three and all coefficients strictly positive (each comes from products of strictly positive coefficients of linear factors); the six listed zeros are distinct real negative numbers. Take
\[
 M_1=\begin{pmatrix}72&72\\72&73\end{pmatrix},
 \qquad M_2=\begin{pmatrix}1&1\\1&2\end{pmatrix}.
\]
For a real vector \((u,v)\), the quadratic forms are \(72(u+v)^2+v^2\) and \((u+v)^2+v^2\). Both are strictly positive off the origin, so the real symmetric matrices are positive definite. Their \((1,2)\) entries in the products \(M_1M_2\) and \(M_2M_1\) are 216 and 145, respectively, so this witness also uses noncommuting matrices.

Expand the determinant:
\[
 \det(gM_1+hM_2)=(72g+h)(73g+2h)-(72g+h)^2
                 =(72g+h)(g+h).
\]
The first factor is
\[
\begin{aligned}
 72g(x)+h(x)
   &=73x^3+567x^2+6531x+77717\\
   &=(73x+713)(x^2-2x+109).
\end{aligned}
\]
The quadratic has roots \(1\pm6i\sqrt{3}\), since \(x^2-2x+109=(x-1)^2+108\). Both have real part \(1\), so the determinant is not Hurwitz stable. This gives the exact negation with no zeros or matrix eigenvalues on a relevant boundary.

The [Lean check](FiskMatrixSum.lean) verifies the six input roots through the real-negative root predicates, the input coefficient signs and expansions, strict positivity of the two matrix forms, the determinant identity, and the exhibited zero with strictly positive real part. See the [compiler receipt](lean-verification.json).

This does not reuse the Bézout witness. That distinct question used two bivariate inputs and failed for a divided-difference coefficient; here both inputs are univariate and the full determinant of a positive-definite matrix combination fails.
