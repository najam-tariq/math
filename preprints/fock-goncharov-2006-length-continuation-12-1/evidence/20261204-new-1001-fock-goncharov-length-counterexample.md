# A continuation outside the quasifuchsian domain

Hand proof in the December 4–5, 2026 research turn, America/Los_Angeles. [Exact published Fock–Goncharov Conjecture 12.1 and original-work receipt](20261204-new-1001-fock-goncharov-length-source.md). [Separate prior-art screen](20261204-new-1001-fock-goncharov-length-prior-art.md).

**Result.** The length of an essential simple loop on the once-punctured torus continues holomorphically along a path of irreducible, type-preserving framed representations from a Fuchsian point to a point where a different generator has projective order two. The endpoint is outside the quasifuchsian domain. The continuation is a function on an open neighborhood of the path, not just a constant assigned to the path.

Let \(S\) be the once-punctured torus, and fix simple generators \(a,b\) of its free fundamental group meeting once, with peripheral class \([a,b]\) up to conjugacy and inversion. Set \(l\) equal to the nonperipheral simple curve \(a\) with weight one. By Definition 12.3(2) in the original, \(I(l,\cdot)\) is its hyperbolic length on the real Teichmüller locus.

### An open holomorphic continuation

On the complex framed moduli space write
\[
 w(\rho)=\operatorname{tr}(\widetilde{\rho(a)})^2.
\]
It is a regular conjugacy invariant: equivalently it is \((\operatorname{tr} M)^2/\det M\) on a \(GL_2\) representative, so it is independent of the projective representative, the sign of the \(SL_2\) lift, and the framing. On the complex open set \(D=\{\operatorname{Re}w>4\}\), define
\[
       F(\rho)=2\log\left(\frac{\sqrt{w(\rho)}+\sqrt{w(\rho)-4}}{2}\right).
\]
The square roots are the branches with positive real part. Both exist on their respective right half-planes, and the argument of the logarithm still has positive real part. Thus the formula is single-valued holomorphic on \(D\). At a positive real hyperbolic structure \(a\) is hyperbolic, and the positive lift has expanding eigenvalue \(\lambda=(\sqrt w+\sqrt{w-4})/2>1\). Its length is \(2\log\lambda\), so \(F\) is the actual local holomorphic continuation of the pairing from the real locus.

### A path in this open set ending at a nonfaithful character

Start from a marked complete Fuchsian punctured torus and lift its generators to \(SL_2(\mathbb R)\). After conjugation and sign choice write
\[
 A=\begin{pmatrix}\lambda&0\\0&\lambda^{-1}\end{pmatrix},\qquad
 B=\begin{pmatrix}p&q\\r&s\end{pmatrix},\qquad \lambda>1 .
\]
The peripheral commutator is nontrivial parabolic. The determinant identity \(ps-qr=1\) gives
\[
       \operatorname{tr}[A,B]=2-qr(\lambda-\lambda^{-1})^2.
\]
The value \(+2\) would make \(qr=0\), in which case \(A,B\) share an eigenline and the Fuchsian group would be elementary. Hence the trace is \(-2\), giving \(qr>0\) and \(ps=1+qr>0\). One may take the explicit trace triple \((\operatorname{tr}A,\operatorname{tr}B,\operatorname{tr}AB)=(3,3,3)\) in [Goldman's Fricke-space criterion, Theorem 4.1.2](https://arxiv.org/pdf/0901.1404#page=42). For it take \(\lambda=(3+\sqrt5)/2\), \(p=3(\sqrt5-1)/(2\sqrt5)\), \(s=3(\sqrt5+1)/(2\sqrt5)\), and \(q=r=2/\sqrt5\); the determinant and three traces follow by substitution.

Now send \(a\) to \(A\) and \(b\) to \(B(t)=B\operatorname{diag}(t,t^{-1})\) for \(t\in\mathbb C^\times\). The diagonal factor commutes with \(A\), and hence \([A,B(t)]=[A,B]\) as matrices. In particular the parabolic and its unique invariant line are unchanged. Use that fixed line as the framing; this is a holomorphic family in the exact moduli space of the conjecture, and even in the type-preserving locus. The two off-diagonal entries of \(B(t)\) are nonzero, so \(A,B(t)\) share neither of the two eigenlines of \(A\). The representation is irreducible throughout.

Take \(t_\ast=i\sqrt{s/p}\), which is defined since \(s/p>0\). Then \(\operatorname{tr}B(t_\ast)=pt_\ast+s/t_\ast=0\) and \(\det B(t_\ast)=1\). Cayley–Hamilton gives \(B(t_\ast)^2=-I\); its projective image has order exactly two. Thus \(b^2\ne1\) in the surface group is in the kernel. A quasifuchsian representation is faithful, so this endpoint is outside the conjectured domain. For example the path \(t(u)=(s/p)^{u/2}e^{\pi i u/2}\), \(0\le u\le1\), runs from \(1\) to \(t_\ast\). All along this path \(w=(\lambda+\lambda^{-1})^2>4\). Thus the component of \(D\) containing the starting point contains the endpoint, and the genuine holomorphic function \(F\) gives continuation from the Fuchsian germ to an open neighborhood of the endpoint outside the quasifuchsian locus.

This contradicts the per-lamination restriction “exactly” by a nonzero, nonperipheral lamination and a type-preserving irreducible path. It makes no claim about the maximal common domain for an entire collection of laminations, or about choosing a single branch around arbitrary loops outside \(D\).

**Verification and provenance.** Exact statement, source, holomorphic formula, determinant, commutator, framing, and endpoint torsion checked by hand in this native chat. No computational search, Cairn result, or earlier campaign result was used. No independent review or world-priority claim.
