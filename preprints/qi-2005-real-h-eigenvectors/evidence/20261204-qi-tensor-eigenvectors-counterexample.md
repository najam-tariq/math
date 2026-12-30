# A counterexample to Qi's Conjecture 5

**2026-12-04. Pen-and-paper proof; not a kernel verification.** [Exact original statement, source and prior-art screen](20261204-qi-tensor-eigenvectors-source.md). We construct a specified family of real symmetric tensors of dimension three, with algebraic entries, for which every sufficiently large even order in the family has exactly three real H-eigenvector lines. All three lie in one plane. No numerical search is used, and a smallest order is not asserted.

## 1. Fix three critical directions in one plane

Let \(a=(1,2,3)/\sqrt{14}\), \(b=(2,-1,0)/\sqrt5\), and \(H=\operatorname{span}(a,b)\). They are orthogonal unit vectors. For \(i=1,2,3\), let \(e_i\) be the coordinate unit vectors, \(t_i=a\cdot e_i\), \(w_i=(e_i-t_i a)/\sqrt{1-t_i^2}\), and
\[
p_i=t_i a+\sqrt{1-t_i^2}\,b.
\]
The projective points \([p_i]\) are distinct: all coefficients along \(a,b\) are positive, and the first coefficients \(t_i\) are distinct. Each \(w_i\) is perpendicular to \(a\) and none is \(-b\), as their third coordinates are nonzero. Let \(q(s)\) be the unique real quadratic of degree at most two with
\[
q(t_i^2)=\frac{a\cdot(w_i\times b)}{1+w_i\cdot b}.
\]
Define \(C(s)=(1-q(s)^2)/(1+q(s)^2)\) and \(S(s)=2q(s)/(1+q(s)^2)\). On \(S^2\) let \(\Phi(u)\) rotate \(u\) about \(a\) with cosine \(C((a\cdot u)^2)\) and sine \(S((a\cdot u)^2)\), using the sign convention that \(a\times w\) is positive rotation of a perpendicular vector \(w\). This map preserves \(a\cdot u\); its inverse is the same formula with the sine negated. It is an odd analytic diffeomorphism and sends \(e_i\) to \(p_i\), by the half-angle formula for \(w_i\) and \(b\).

The even function
\[
F(u)=\sum_{i=1}^3 i\,(\Phi^{-1}(u)_i)^2
\]
therefore has precisely the critical points \(\pm p_i\) on \(S^2\), and all six are nondegenerate. Indeed the quadratic before composition has precisely the coordinate lines as critical directions, and the eigenvalue gaps \(i-j\) give nonzero tangent Hessian eigenvalues. We will transport these critical points to a rational quotient with denominator \(D_m(x)=\sum x_i^m\) rather than allow even small displacements out of \(H\).

## 2. Approximate using the required Fermat denominator

For each even function \(g\) used below write \(\widehat g(x)=g(x/\|x\|_2)\). Each such extension will be rational and homogeneous of degree zero. Here are the exact numerator and denominator choices. Put
\[
Q=x\cdot x,\quad P=Q^2 q((a\cdot x)^2/Q),\quad R=Q^4+P^2,\quad
Y=R(a\cdot x)a+(Q^4-P^2)(x-(a\cdot x)a)-2P Q^2(a\times x).
\]
\(P\) is a polynomial since \(q\) has degree at most two, and the inverse rotation of \(x\) is \(Y/R\). Use numerator \(\sum_{\ell=1}^3 \ell Y_\ell^2\) and denominator \(QR^2\) for \(\widehat F\). For the interpolation functions below, use denominator \(Q^3\), with their nonzero scalar constants absorbed into the numerator. In the chart \(x_i=1\), with remaining coordinates \(z\), substitute \(x_i=1\) in these numerator and denominator formulas to get \(U_i(z),V_i(z)\). In each case \(V_i\ge1\) on real coordinates. Take \(M_i=1+\sum_\alpha |[z^\alpha]V_i|\,2^{|\alpha|}\), so \(V_i<M_i\) on \([-2,2]^2\). Set \(d=\lfloor\sqrt m\rfloor\) and
\[
P_{i,m}[g](z)=\frac{U_i(z)}{M_i}\sum_{r=0}^{d}(1-V_i(z)/M_i)^r,\qquad
N_m[g](x)=\sum_{i=1}^3 x_i^m P_{i,m}[g](x_{\ne i}/x_i),\qquad
L_m[g]=N_m[g]/D_m.
\]
For sufficiently large \(m\) all degrees in the \(P_{i,m}\) are smaller than \(m\), so the expression for \(N_m[g]\), expanded as monomials, defines a real homogeneous polynomial of degree \(m\), including when some \(x_i=0\).

**Claim: \(L_m[g]\to\widehat g\) in \(C^2\) in projective coordinates.** On the box the exact error is \((U_i/V_i)(1-V_i/M_i)^{d+1}\). Compactness gives a common upper bound \(\rho<1\) on \(1-V_i/M_i\) for the finitely many charts and functions. Up to two derivatives of the error are bounded by \(O((1+d)^2\rho^{d-1})\), by the product and chain rules. Also the degree of \(P_{i,m}\) is \(O(1+d)\) and its coefficient \(\ell^1\) norm is at most \(B^{d+1}\) for some constant \(B>1\): polynomial coefficient \(\ell^1\) norm is submultiplicative, and \(U_i,V_i,M_i\) are fixed.

Use a chart \(x_j=1\) with \(|x_k|\le1\) for the other coordinates, and bound the \(i\)-th term of \(N_m[g]-D_m\widehat g\). If \(|x_i|\ge3/4\), the ratios \(x_{\ne i}/x_i\) and their derivatives through order two are bounded and the ratios are in the approximation box. Multiplication by \(x_i^m\) loses at most a factor \(O(m^2)\) in these bounds. If \(|x_i|\le3/4\), use monomials: the least exponent on \(x_i\) in \(x_i^mP_{i,m}(x_{\ne i}/x_i)\) is at least \(m-\deg P_{i,m}\). Bounds through order two are \(O(m^2 B^{d+1}(3/4)^{m-\deg P_{i,m}-2})\). The term \(x_i^m\widehat g\) is bounded in the same manner using the bounded derivatives of \(\widehat g\) on the chart. In going from \(N_m[g]-D_m\widehat g\) to \(L_m[g]-\widehat g\), use \(D_m\ge1\) and the polynomial-in-\(m\) bounds on the first two derivatives of \(1/D_m\). Both errors still go to zero since \(d=\lfloor\sqrt m\rfloor\). The three chart squares cover real projective space, and the chart transformations to the unit sphere have bounded derivatives on these squares. This proves the claim, including uniform control on the sphere.

## 3. Interpolate the critical points exactly

For each \(p_i\), fix an algebraic orthonormal tangent basis \(v_{i,1},v_{i,2}\), for instance by projecting the first coordinate vector with nonzero projection, normalizing, and taking the cross product with \(p_i\) for the second basis vector. Put
\[
 h_{i,j}(u)=(v_{i,j}\cdot u)(p_i\cdot u)
 \prod_{k\ne i}\frac{1-(p_k\cdot u)^2}{1-(p_k\cdot p_i)^2}.
\]
These are even and their homogeneous extensions are rational: replace the first product of two linear forms by its quotient by \(Q\), and each \((p_k\cdot u)^2\) by \((p_k\cdot x)^2/Q\). Their tangent derivatives at \(p_i\) in the ordered bases form the identity matrix. At a different \(p_k\), the appropriate factor and its tangent derivative vanish, so all cross derivatives are zero.

Let \(Jg\in\mathbb R^6\) denote the six directional derivatives of \(g\) at the \(p_i\) along those bases. Restrict each \(L_m\) to the sphere when applying \(J\). Form the matrix \(M_m\) with columns \(J L_m[h_{i,j}]\), and define \(\beta_m=M_m^{-1}J L_m[F]\) once it is invertible. The claim in Section 2 gives \(M_m\to I\) and \(JL_m[F]\to JF=0\); hence \(\beta_m\to0\). The explicit numerator of the witness family is
\[
 f_m=N_m[F]-\sum_{i,j}(\beta_m)_{i,j}N_m[h_{i,j}].
\]
The coefficients are algebraic: all the initial vectors, interpolation, arithmetic chart representations and evaluation of these rational derivatives at algebraic data are algebraic. The resulting \(f_m/D_m\) has derivative exactly zero at each \(p_i\) and, by evenness, at \(-p_i\). It converges to \(F\) in \(C^2\) on \(S^2\), since \(L_m[F]\to F\), each \(L_m[h_{i,j}]\) is bounded in \(C^2\), and \(\beta_m\to0\).

There are no additional critical points for all sufficiently large even \(m\). To see this, take disjoint small convex coordinate balls centered at the six critical points. Write \(K\) for the Hessian of \(F\) at the center of such a ball and \(\sigma>0\) for its smallest singular value. Shrink each ball so \(\|\operatorname{Hess}F-K\|<\sigma/4\) throughout it. For large \(m\), \(\|\operatorname{Hess}(f_m/D_m)-K\|<\sigma/2\) there. If two gradient zeros occurred in the ball, integrating the Hessian on the line segment joining them implies \(\|K\delta\|\le(\sigma/2)\|\delta\|\) for their displacement \(\delta\). This is impossible for a nonzero displacement. Off the six balls, the gradient norm of \(F\) has a positive minimum by compactness, which survives \(C^1\) approximation. The six imposed stationary points are therefore the complete real critical set.

## 4. Translate back to the exact conjecture

Let \(A_m\) be the unique symmetric tensor whose homogeneous form is \(f_m\), i.e. divide each coefficient of \(x^\alpha\) by \(\binom m\alpha\) for the entry with index multiset \(\alpha\). This is an even-order, real symmetric tensor of dimension \(n=3\). For a nonzero real vector \(x\), stationarity of the scale-invariant quotient \(f_m/D_m\) on the unit sphere is equivalent to vanishing of its full gradient: the radial derivative is always zero. Since \(D_m(x)>0\), the quotient rule gives the exact equation \(A_m x^{m-1}=\lambda x^{[m-1]}\) with \(\lambda=f_m(x)/D_m(x)\). Consequently its entire real H-eigenvector set is the three punctured lines \(\mathbb R p_i\setminus\{0\}\). These span \(H\) of dimension two, so there cannot be \(n=3\) linearly independent H-eigenvectors. This refutes Conjecture 5. It makes no assertion about spanning by complex eigenvectors (Conjecture 4).

**Provenance.** The rotation, Fermat-denominator approximation and derivative interpolation construction were developed by hand in this chat after the source screen. No inherited witness, computational search, or independent reviewer was used. The source record distinguishes the earlier count theorem from the exact spanning claim; a negative prior-art search is not established world priority.
