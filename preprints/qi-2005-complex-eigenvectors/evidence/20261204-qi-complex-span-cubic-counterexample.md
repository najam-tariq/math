# A real symmetric cubic tensor has only two complex eigenvector directions

2026-12-04. Pen-and-paper disproof of the unrestricted complex spanning statement in [Qi's published Conjecture 4](20261204-qi-complex-span-cubic-source.md). The example has order \(m=3\) and dimension \(n=3\). It uses equation (2), not the Euclidean-normalized E-eigenproblem. See the [separate prior-art screen](20261204-qi-complex-span-cubic-prior-art.md).

## The real cubic

Let \(P(u,v,w)=u^3+v^3+w^3\), \(r=\sqrt[3]{2}\), and \(\omega=e^{2\pi i/3}\). Use complex coordinates \(X,Y,Z\) given by the invertible linear substitution
\[
u=X+Z+Y,\qquad v=X+Z-Y,\qquad
w=-r(\omega X+\omega^2 Z).
\]
In fact \(Y=(u-v)/2\), and \(X,Z\) are determined by \(X+Z=(u+v)/2\) and \(\omega X+\omega^2 Z=-w/r\), whose coefficient determinant is nonzero. Real \(u,v,w\) imply \(Y\) real and \(Z=\overline X\), by conjugation and uniqueness in that linear system.

Set \(\gamma=1-\omega\) and define
\[
C=6X(Y^2+\gamma XZ),\qquad
D=6Z(Y^2+\overline\gamma XZ).
\]
The substitution gives \(P=C+D\): the pure cubes \(X^3,Z^3\) cancel and the remaining coefficients of \(X^2Z,XZ^2\) are \(6(1-\omega),6(1-\omega^2)\). Let \(F=i(C-D)\), read back in the original \(u,v,w\) coordinates. This is a real homogeneous cubic, because the real structure exchanges \(C,D\) and conjugates \(i\). An explicit real expression, with \(s=(u+v)/2\) and \(t=-w/r\), is
\[
F=\frac6{\sqrt3}
\left[(s+2t)\left(\frac{u-v}{2}\right)^2
+(s+t)(s^2+st+t^2)\right].
\]
The unique coefficient tensor \(A\) with \(F=Ax^3\) and symmetric entries is therefore real. In each index multiset its entry is the corresponding polynomial coefficient divided by the number of permutations.

## All eigenvectors

Qi's equation \(Ax^2=\lambda x^{[2]}\) is equivalent to \(\nabla(F-\lambda P)=0\) at the nonzero vector \(x\). This equivalence uses \(\nabla F=3Ax^2\) and \(\nabla P=3x^{[2]}\). It remains valid under the invertible change of coordinates, by the chain rule; no normalization or division by \(P\) has been made.

The pencil member is
\[
F-\lambda P=(i-\lambda)C+(-i-\lambda)D .
\]
For any two nonzero complex coefficients \(a,b\), choose \(\tau\ne0\) with \(\tau^2=a/b\). The diagonal substitution \((X,Y,Z)\mapsto(\tau X,Y,\tau^{-1}Z)\) scales \(C\) by \(\tau\) and \(D\) by \(\tau^{-1}\). Consequently \(aC+bD\) is a nonzero scalar times the pullback of \(P=C+D\) by this substitution. The original \(P\) has no nonzero gradient zero, since its three partials are \(3u^2,3v^2,3w^2\). The same holds for every such \(aC+bD\).

The only possible eigenvalues are thus \(\lambda=i\) and \(\lambda=-i\). At \(i\) the pencil is a nonzero multiple of \(D\). Its \(X\)-derivative is \(6\overline\gamma Z^2\), forcing \(Z=0\); its \(Z\)-derivative then forces \(Y=0\). Conversely on that \(X\)-axis all three derivatives vanish. At \(-i\), the interchanged argument for \(C\) gives just the \(Z\)-axis. In original coordinates the only projective eigenvectors are
\[
[1:1:-r\omega]\quad\text{and}\quad[1:1:-r\omega^2].
\]
They are distinct, both in \(u=v\), and their complex span has dimension two. They happen to lie on \(P=0\); the printed equation (2) permits these directions. This proves the precise negation, since the real supersymmetric tensor has dimension three.

**Scope and provenance.** The pencil and reality argument were constructed in this chat, by hand and without a worker or computational witness search. The proof refutes complex spanning under the printed \(m,n\ge2\) assumptions. It does not refute an even-order variant and does not score a second result from the absence of real eigenvalues. The earlier even-order real nonspanning construction was separate. No independent review, formal compilation, or world-priority claim is made.
