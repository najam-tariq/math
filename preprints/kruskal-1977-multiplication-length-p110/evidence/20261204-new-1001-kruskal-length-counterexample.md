# A counterexample to Kruskal's p. 110 multiplication-length prediction

December 4, 2026 (America/Los_Angeles). Constructed and checked by hand in the current native chat, with no automated witness search or earlier campaign result. [Exact 1977 source and admission](20261204-new-1001-kruskal-length-source.md); [separate priority screen](20261204-new-1001-kruskal-length-prior-art.md). No independent review or first-discovery claim.

Kruskal predicts that for each real \(I\times J\times K\) array \(X\) and integer \(0<M<I\),
\[
\ell(X)\ \ge\ I-M+\min_{\operatorname{rank}T=M}\ell(TX). \tag{K}
\]
Here \(T\) is real \(M\times I\), \(TX\) acts on the first mode, and \(\ell\) measures active scalar multiplications for the stated bilinear outputs. The original p. 110 explicitly omits the 1-nondegeneracy assumption from the preceding rank corollary. We violate (K) by an arbitrarily large amount with **every coefficient positive, every first-mode slice invertible, and both other flattenings of full rank**.

## Family and exact comparison

Fix an integer \(r\ge2\), and take \(I=3r\), \(J=K=r\), \(M=r\). For \(1\le j\le r\), \(1\le i\le 3r\), set \(A_{ji}=i^{j-1}\). Let \(B,C\) be any entrywise positive invertible \(r\times r\) matrices; for instance take both to be \((i^{j-1})_{1\le j,i\le r}\). Define \(X\) by its bilinear output vector
\[
w(u,v)=C\big((Au)\odot(Bv)\big), \qquad
X_{i\ell k}=\sum_{j=1}^r C_{kj} A_{ji} B_{j\ell}.
\]
The coefficient entries are positive. The slice obtained by fixing \(u=e_i\) is the matrix \(C\operatorname{diag}(A_{\cdot i})B\), invertible for every \(i\). The input-\(v\) flattening is full rank since \(w(e_i,v)=0\) forces \(v=0\) for any such \(i\). The output flattening is full rank since already for \(u=e_i\), \(v\mapsto w(e_i,v)\) is onto. Thus there is no zero input coordinate, zero slice, zero entry or redundant output. There are linear dependencies *among* the first-mode slices: \(A\) has rank \(r\) because its first \(r\) columns form a Vandermonde matrix, and the kernel of \(u\mapsto C\operatorname{diag}(Au)B\) is exactly \(\ker A\), of dimension \(2r\).

The displayed algorithm uses \(r\) active products; \(A,B,C\) are fixed and so cost only free linear operations. In fact \(\ell(X)=r\): the \(r\) homogeneous quadratic outputs are linearly independent by the onto property just proved. In a division-free straight-line evaluation, all output polynomials modulo affine polynomials lie in the span of the classes of the active multiplication registers. Each active product supplies at most one such class; additions and constant operations add none. This gives the lower bound of \(r\) in the paper's length model. The upper bound alone suffices to falsify (K), even in a larger computational model.

Choose \(T\) with any \(r\) linearly independent row vectors from \(\ker A\), transposed to rows. Then \(\operatorname{rank}T=M=r\), \(AT^\mathsf{T}=0\), and the compressed array is zero because its output at \((s,v)\) is \(w(T^\mathsf{T}s,v)\). Its length is zero, and all lengths are nonnegative, so the **exact minimum** in (K) is zero. The RHS of (K) is \(3r-r=2r\) while its LHS is \(r\); the violation is \(r\). This is an interior \(M\), with \(M,J,K\) all growing, and applies on the positive open parameter class of rank-\(r\) matrices \(A\) and positive invertible \(B,C\).

For a fixed checkable example take \(r=2\), \(A\) with rows \((1,1,1,1,1,1)\) and \((1,2,3,4,5,6)\), \(B=C=\begin{pmatrix}1&1\\1&2\end{pmatrix}\), and rows of \(T\) equal to \((1,-2,1,0,0,0)\) and \((0,0,0,1,-2,1)\). The two rows are independent and each is killed by both rows of \(A\). Inequality (K) gives \(2\ge4\).

## Why the unqualified ambient term fails

This refutes the express removal of nondegeneracy in (K); it does not refute the preceding rank corollary or any proposed conjecture in the first-mode nondegenerate case. The same contradiction does not need a zero compressed tensor: even if the minimum were restricted to the nonempty collection of full-rank \(T\) with \(TX\ne0\), its nonnegative value would leave the RHS at least \(2r>r\).

More precisely let \(U\) denote the first input space, \(Z\) the common kernel of the map in that input, and \(s=\dim Z\). Removing \(Z\) preserves length in both directions, by restriction to a complement and by precomposition with the quotient map. For any \(M\)-plane of \(U\), its image in \(U/Z\) has dimension at least \(m_0=\max(0,M-s)\). Conversely every \(m_0\)-plane downstairs lifts to an \(M\)-plane upstairs, by choosing a linear lift and adding \(M-m_0\) independent directions in \(Z\). Since another input restriction can only lower length, the original minimum is exactly the minimum over \(m_0\)-planes of the effective \(I-s\) dimensional input space. If \(M\ge s\), the ambient offset \(I-M\) is then the effective offset \((I-s)-m_0\) and the inequality reduces to the nondegenerate case or the zero-dimensional restriction. If \(M<s\) the minimum is zero, and the proposed offset \(I-M\) overcounts the effective input dimension \(I-s\). The explicit family attains length exactly equal to the effective input dimension, exposing the full overcount. Consequently \(I-\max(M,s)\) is the dimensionally correct offset if one first states a valid nondegenerate length theorem; this argument does not prove that theorem.
