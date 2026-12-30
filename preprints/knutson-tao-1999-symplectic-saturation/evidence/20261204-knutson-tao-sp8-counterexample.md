# A symplectic counterexample to Knutson–Tao's §7 conjecture

2026-12-04. Pen-and-paper proof. [Original statement and source receipt](20261204-knutson-tao-other-groups-source.md) · [separate post-construction priority screen](20261204-knutson-tao-sp8-prior-art.md).

Use \(G=\operatorname{Sp}(8,\mathbb C)\) and in standard dominant weight coordinates take
\[
\lambda=(4,4,4,3),\qquad \mu=(4,2,1,1),\qquad \nu=(4,4,1,0).
\]
These are dominant integral weights. Put \(m_r(a,b;c)=\dim\operatorname{Hom}_{\operatorname{Sp}(2r,\mathbb C)}(V_c,V_a\otimes V_b)\). The longest Weyl group element in type \(C_r\) is \(-1\), so all of these irreducibles are self-dual, and \(m_r(a,b;c)\) also counts invariants of the triple. We will show
\[
m_4(\mu,\nu;\lambda)=0,\qquad m_4(2\mu,2\nu;2\lambda)>0 .
\]

## The full centralizer hypothesis

In a symplectic basis, write \(T=\{\operatorname{diag}(t_1,\ldots,t_4,t_1^{-1},\ldots,t_4^{-1})\}\). For a torus element \(s\), its \(s\)-eigenspaces pair symplectically only for reciprocal eigenvalues: if \(s v=a v,\ s w=b w\), invariance of the form says \((ab-1)\langle v,w\rangle=0\). For \(a\ne\pm1\) the paired eigenspaces are dual, and the factor in the centralizer is the full general linear group of the \(a\)-eigenspace (acting inverse-transpose on its partner). Any such factor gives the centralizer a positive-dimensional central torus. Conversely the \(1\) and \(-1\) eigenspaces are nondegenerate, and when those are all the eigenspaces the centralizer is the product of their symplectic groups. Thus \(s\in T\) has semisimple centralizer exactly when all \(t_i\) are signs.

Here \(\lambda+\mu+\nu=(12,10,6,4)\), so its character is identically one on all these torus elements. This checks the extra hypothesis in §7 for the entire set of relevant torus elements.

## Coordinate deletion on a symplectic tensor-product face

For \(a,b,c\) dominant integral in type \(C_r\), let \(a_{\widehat{j}}\) denote deletion of coordinate \(j\). If \(1\le i,j,k\le r\), \(i=j+k-1\), and \(a_j+b_k=c_i\), then
\[
m_r(a,b;c)=m_{r-1}(a_{\widehat{j}},b_{\widehat{k}};c_{\widehat{i}}). \tag{1}
\]
Here are the hypotheses of [Roth's reduction theorem](https://doi.org/10.1093/imrn/rnq245) applied explicitly; see conditions [2.6.1–2.6.2](https://arxiv.org/pdf/1004.5133#page=9) and Theorem [3.1.1](https://arxiv.org/pdf/1004.5133#page=10). They require dominance, not strict dominance or a known nonzero starting multiplicity.

Take the maximal parabolic stabilizing the line of weight \(e_1\). Its simple Levi roots are \(I=\{\alpha_2,\ldots,\alpha_r\}\), and its semisimple Levi group is \(\operatorname{Sp}(2r-2,\mathbb C)\). For \(d=1,\ldots,r\) put \(w_d=s_{d-1}\cdots s_1\), with \(w_1=1\); it is the unsigned permutation whose list of images of the coordinate vectors is \(d,1,\ldots,d-1,d+1,\ldots,r\). Thus \(w_d^{-1}(x)\) puts \(x_d\) first and leaves the remaining coordinates in their original order. Its Coxeter length is \(d-1\) (exactly the inversions on difference roots), and it is minimal in its right coset modulo the Weyl group of the Levi: it takes every positive Levi root to a positive root.

The parabolic quotient is \(\mathbb P^{2r-1}\), since every line is isotropic. The opposite Schubert class for \(w_d\) there is \(h^{d-1}\), where \(h\) is the hyperplane class, and the corresponding opposite class upstairs is its pullback. Thus \(h^{j-1}h^{k-1}=h^{i-1}\) with coefficient one, and the lengths add. The remaining equality in Roth's theorem says \(w_j^{-1}a+w_k^{-1}b-w_i^{-1}c\in\operatorname{span}_{\mathbb Q}I=e_1^\perp\), which is exactly \(a_j+b_k=c_i\). Restriction to the semisimple Levi then drops the first coordinate of each permuted weight, giving (1).

Apply (1) first with \((j,k,i)=(2,3,4)\): \(\mu_2+\nu_3=2+1=3=\lambda_4\). The resulting rank-three inputs and output are respectively \((4,1,1),(4,4,0);(4,4,4)\). Apply (1) again with \((j,k,i)=(1,3,3)\), since \(4+0=4\). Both equalities hold after any common scaling \(s\in\mathbb Z_{>0}\). Therefore
\[
m_4(s\mu,s\nu;s\lambda)=m_2\big((s,s),(4s,4s);(4s,4s)\big). \tag{2}
\]

## The rank-two calculation

For a check using a published classification, the three rank-two weights at scale 1 are \((1,1),(4,4),(4,4)\). The [Kapovich–Millson cone inequalities, §2.3 and Theorem 1.3](https://www.math.ucdavis.edu/~kapovich/EPR/KM_2006.pdf) apply: the \(x\) and \(y\) coordinates agree in each weight, the three numbers \(1,4,4\) satisfy the triangle inequalities, and the maximum \(x_i+y_j=8\) is at most half the coordinate total, \(9\). The sum \((9,9)\) is in the root lattice but not \(2P(C_2)=2\mathbb Z^2\); with all three weights on the \(\omega_2\) ray, Theorem 1.3 gives zero. At scale 2 the inequalities persist and the weight sum lies in \(2P(C_2)\), so the multiplicity is positive.

An elementary check of this last step avoids the classification. The exceptional isogeny \(\operatorname{Sp}_4\to \operatorname{SO}_5\) is realized by its action on the five-dimensional primitive part of \(\bigwedge^2\mathbb C^4\), of weight \((1,1)\); wedge product gives the nondegenerate invariant symmetric form. On \(W=\mathbb C^5\) with quadratic form \(q\), the degree-\(d\) piece of \(\mathbb C[W]/(q)\) is the dual of the irreducible of weight \((d,d)\). Indeed the projective quadric of isotropic lines is the flag variety for the vector weight, and the degree-\(d\) piece is its space of sections of \(\mathcal O(d)\), by the quadric hypersurface sequence and Borel–Weil. These modules are self-dual. Their triple invariants are thus invariant polynomial classes separately homogeneous in three vector variables.

An invariant class of degrees \((1,4,4)\) would lift by complete reducibility to an invariant polynomial of those degrees on \(W^3\). For a generic \((X,Y,Z)\), their span is nondegenerate and its orthogonal complement contains a nonisotropic vector. Reflect in that vector to obtain an orthogonal transformation of determinant \(-1\) fixing \(X,Y,Z\). Composing the reflection with \(-I_W\) gives an element of \(\operatorname{SO}_5\) sending all three vectors to their negatives. The total degree is odd, so the polynomial vanishes on this dense open set and is zero. At degrees \((2,8,8)\), the invariant polynomial
\[
(X\cdot Y)(X\cdot Z)(Y\cdot Z)^7
\]
is nonzero modulo the three quadratic equations: for the standard complex bilinear dot product take \(X=(1,\mathrm i,0,0,0),\,Y=(1,-\mathrm i,0,0,0),\,Z=(1,0,\mathrm i,0,0)\), each null, with pairwise dot products \(2,1,1\). This gives a nonzero class. By (2), the original triple therefore has zero invariants at \(s=1\) and nonzero invariants at \(s=2\).

The displayed \(\operatorname{Sp}_8\) triple satisfies the centralizer condition and the scaled hypothesis of the exact 1999 §7 conjecture while failing its conclusion.

**Provenance.** The rank-two hole type and the face restriction theorem are published inputs, cited above. The two coordinate deletions and the rank-four triple were constructed in this chat by hand, after admission of the exact conjecture. The initially tried triple \(((10,6,6,5),(4,4,3,3),(6,6,1,0))\) was discarded: its terminal rank-two triple violates \(y_1\le y_3+x_2\) and cannot work at any scale. No solver, separate worker, paid research call, publication or independent review was used. The proof is argued on paper, not represented as a kernel check.
