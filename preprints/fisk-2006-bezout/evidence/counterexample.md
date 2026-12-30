# A Bézout entry with a right-half-plane zero

4 December 2026. An explicit counterexample, constructed by hand in this chat, to Steve Fisk's [*Polynomials, roots, and interlacing*](https://arxiv.org/abs/math/0612833v1), Question 210 on printed p. 723 of the [original 2006 preprint](https://arxiv.org/pdf/math/0612833v1#page=737). The same question appears as Question 190 in [the 2008 revision](https://arxiv.org/pdf/math/0612833v2#page=755). See [source and citation audit](source-and-prior-art.md).

Fisk asks whether every entry of the Bézout matrix of \(f,g\in\mathcal P_2^{\mathrm{pos}}\) is Hurwitz stable in \(y\), using the coefficient matrix in \(u,v\) of
\[
 \frac{f(v,y)g(u,y)-f(u,y)g(v,y)}{u-v}.
\]
Here the input class requires upper-half-plane nonvanishing (real bivariate polynomials) and strictly positive coefficients of every monomial through the total degree. Hurwitz stability of an entry requires nonvanishing when \(\Re y>0\). These are different half-planes on purpose.

Let
\[
 \begin{aligned}
 f(x,y)&=x^2+(6+10y)x+5+30y+9y^2,\\
 g(x,y)&=x^2+(11+10y)x+14+39y+9y^2.
 \end{aligned}
\]
Both have total degree two, and the coefficients of \(1,x,y,x^2,xy,y^2\) in each are positive. To check their upper-half-plane property, write
\[
 A=\begin{pmatrix}1&0\\0&5\end{pmatrix},\quad
 B=\begin{pmatrix}5&-4\\-4&5\end{pmatrix},\quad
 C=\begin{pmatrix}1&-2\\-2&4\end{pmatrix},\quad M=xI+A+yB.
\]
Expanding gives \(f=\det M\) and \(g=\det(M+C)\). For \(v\in\mathbb C^2\) nonzero,
\[
 \Im(v^*(M+E)v)=\Im(x)\|v\|^2+\Im(y)\bigl(\|v\|^2+4|v_1-v_2|^2\bigr)>0
 \qquad(E=0,C)
\]
when both imaginary parts are positive. Neither matrix can annihilate \(v\), so both determinants are nonzero. These inputs also meet the one-variable slice description: fixing \(y\) real gives a monic characteristic polynomial of a real symmetric matrix up to the sign of the argument; fixing \(x\) real uses the congruence by \(B^{-1/2}\) and gives a constant \(9>0\) times such a characteristic polynomial. The degrees of both slices are two for every real specialization.

Put \(b=6+10y\), \(c=5+30y+9y^2\), \(d=9+9y\). Then \(f=x^2+bx+c\) and \(g=f+5x+d\). The numerator of the Bézoutian equals \(f(v)(5u+d)-f(u)(5v+d)\), with \(y\) fixed. Expanding and dividing by \(u-v\) gives
\[
 (5c-bd)-d(u+v)-5uv.
\]
The constant coefficient in \(u,v\) is therefore the \((1,1)\) entry. It is
\[
 5c-bd=-29+6y-45y^2.
\]
Its roots are \((1\pm 12i)/15\); both have real part \(1/15>0\). This one nonzero entry fails Hurwitz stability and disproves the stated claim.

The counterexample survives a stronger joint condition: \(f+zg\) is upper-half-plane nonvanishing in three variables. Indeed \(C\) has rank one, so \(\det(M+\lambda C)=f+\lambda(g-f)\). Hence \(f+zg=(1+z)\det(M+\frac{z}{1+z}C)\). For \(\Im z>0\), one has \(\Im(z/(1+z))=\Im z/|1+z|^2>0\); \(v^*Cv=|v_1-2v_2|^2\ge0\). The previous imaginary-part argument still applies. The stronger property is not needed for the printed claim.

The [Lean witness check](FiskBezout.lean) uses the explicit polynomials and checks upper-half-plane nonvanishing, strict positivity of the six listed coefficients of each input, the full Bézout numerator identity, and the specified right-half-plane zero of its constant entry. It compiled with exit code 0, no unfinished proofs and no added axioms; see the [compiler receipt](lean-verification.json). The joint-condition observation is checked by the pen-and-paper argument above.
