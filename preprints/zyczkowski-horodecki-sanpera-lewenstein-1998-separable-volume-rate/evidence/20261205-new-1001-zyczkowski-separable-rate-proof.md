# The original flat-spectrum separability probability is superexponential in balanced dimensions

December 5, 2026. Solo hand disproof of the [1998 original's exponential separation-volume law, 1,627 citations](20261205-new-1001-zyczkowski-separable-rate-source.md). The measure used throughout is their independent uniform spectrum and Haar eigenbasis. In balanced systems \(\mathbb C^d\otimes\mathbb C^d\), \(N=d^2\), I prove \(P_{d,d}\le e^{-c N\log N}\) for all large \(d\). In contrast, \(P_{2,N/2}\ge e^{-C N}\) on the same even total dimensions. On the balanced subsequence of powers of two the upper bound also has the right order for \(-\log P\) by an elementary lower bound below. In particular no finite exponential rate in the composite dimension describes the balanced systems.

Write \(\rho=U\operatorname{diag}(\lambda_j)U^*\), where \(\lambda\) is uniform on the \(N\)-coordinate simplex. Write \(\mathrm{Sep}\) for the compact convex hull of rank-one product states. Use the standard Haar concentration inequality: if a real function on \(U(r)\) has Lipschitz constant \(L\) for unnormalized Hilbert–Schmidt distance, then either tail at distance \(t\) from its mean is bounded by \(2\exp(-c_0rt^2/L^2)\); see [Meckes and Meckes, Theorem 15 and its concentration consequence](https://www.maths.tcd.ie/EMIS/journals/EJP-ECP/article/download/2551/2551-14838-1-PB.pdf#page=11). All remaining estimates are by hand.

## 1. A spectrum with a nearly flat tail is already superexponentially rare

Let \(J=\{j:\lambda_j\le4/N\}\), \(r=|J|\ge3N/4\), \(\bar\lambda=r^{-1}\sum_{j\in J}\lambda_j\), and
\[
\delta=\sum_{j\in J}|\lambda_j-\bar\lambda|,\qquad \varepsilon=N^{-1/8}.
\]
If \(\delta\le\varepsilon\), at most \(N/8\) tail coordinates can differ from \(\bar\lambda\) by more than \(8\varepsilon/N\). Thus at least \(\lfloor N/2\rfloor\) distinct coordinates lie in an interval of radius \(8\varepsilon/N\) about some point in \([0,4/N]\). Discretize the center with a grid of step \(\varepsilon/N\), using at most \(4/\varepsilon+2\) centers and increasing the interval length to \(18\varepsilon/N\).

For \(k=\lfloor N/2\rfloor\) specified coordinates, their marginal density on the coordinate simplex is \((N-1)!/(N-k-1)!\,(1-\sum_{i=1}^k x_i)^{N-k-1}\) and is therefore at most \(N^k\). This is obtained by integrating the constant density over the remaining simplex. The probability all \(k\) coordinates lie in one interval is at most \((18\varepsilon)^k\). A union bound over centers and choices of coordinates gives
\[
\mathbb P(\delta\le\varepsilon)\le (4/\varepsilon+2)2^N(18\varepsilon)^k\le\exp(-c_1N\log N)
\]
for a fixed \(c_1>0\) and all sufficiently large \(N\). This does not assume any upper bound on the other eigenvalues.

## 2. Given a nonflat tail, very few eigenbases give a separable state

Condition on the whole spectrum and the eigenvectors outside \(J\). Their span and weighted contribution \(\rho_{\rm top}\) are now fixed. The remaining eigenbasis is Haar in its \(r\)-dimensional orthogonal complement, so, using an isometric inclusion \(V:\mathbb C^r\to\mathbb C^N\) with that image, the conditional state is
\[
\rho(U)=\rho_{\rm top}+VU L U^*V^*,\qquad L=\operatorname{diag}(\lambda_j:j\in J),\quad U\in U(r).
\]
Let \(W\) be the diagonal matrix of signs of \(\lambda_j-\bar\lambda\), minus the average of those signs times the identity. Then \(\operatorname{tr}W=0\), \(\|W\|_\infty\le2\), and the Hermitian observable \(A(U)=VU WU^*V^*\) satisfies \(\operatorname{tr}(\rho(U)A(U))=\delta\) for every \(U\). This follows by expanding the tail trace and using \(\operatorname{tr}(\rho_{\rm top}A)=0\). Its support functional against separable states is
\[
M(U)=\sup_{\|a\|=\|b\|=1}\langle a\otimes b,A(U)(a\otimes b)\rangle.
\]
Each fixed product-vector expectation has conditional mean zero by \(\operatorname{tr}W=0\), and its Lipschitz constant in \(U\) is at most \(4\). The latter follows by subtracting the two unitary conjugations and using operator norm bounded by Hilbert–Schmidt norm. Take a \(1/N\)-net of the unit sphere of each local \(\mathbb C^d\), each with at most \((3N)^{2d}\) points by the Euclidean ball packing bound. The product net approximates all unit product vectors within \(2/N\), and the quadratic form has error at most \(8/N\) there. Concentration and a union bound on the at most \((3N)^{4d}\) net points, with threshold \(K\sqrt{d\log N/N}\) for a large fixed \(K\), give
\[
\mathbb E_U M(U)\le C_2\sqrt{d\log N/N}.
\]
Indeed the failure probability is at most \(e^{-c_2d\log N}\), and \(M(U)\le2\). All constants are uniform in the conditioned spectrum and top eigenvectors.

Consider the trace-norm distance \(F(U)=\inf_{\sigma\in\mathrm{Sep}}\|\rho(U)-\sigma\|_1\). Trace duality with \(A(U)\) and the support bound give \(F(U)\ge(\delta-M(U))/2\). Thus if \(\delta>\varepsilon\) and \(N=d^2\) is large, \(\mathbb E F\ge\varepsilon/4\), since \(\sqrt{d\log N/N}=o(N^{-1/8})\). Importantly, \(F\) is more tightly Lipschitz than the observable: the fixed top term cancels and Schatten Hölder gives
\[
|F(U)-F(U')|\le\|ULU^*-U'LU'^*\|_1\le2\|L\|_2\|U-U'\|_2\le\frac4{\sqrt N}\|U-U'\|_2,
\]
using \(\sum_{j\in J}\lambda_j^2\le(4/N)\sum_{j\in J}\lambda_j\le4/N\). Apply Haar concentration to the lower tail of \(F\): the conditional probability of separability (\(F=0\)) on each good spectrum is at most \(2e^{-c_3 N^2\varepsilon^2}=2e^{-c_3N^{7/4}}\). Combining both spectrum cases gives \(P_{d,d}\le e^{-cN\log N}\) after enlarging the fixed lower threshold on \(N\). The conditioning on the top eigenvectors is essential to obtain this uniform bound even for very spiked spectra.

## 3. A constructive lower bound in unbalanced systems

Let the smaller local dimension \(s\) be a power of two, and write \(N=sb\). The \(s^2\) Hermitian unitary tensor products of Pauli matrices form a basis \(S_j\) orthonormal for the normalized trace. If \(E=N\rho-I_N\) satisfies \(\|E\|_\infty\le1/s^2\), expand \(E=\sum_j S_j\otimes B_j\) with \(B_j=s^{-1}\operatorname{tr}_A((S_j\otimes I_b)E)\). Each \(B_j\) is Hermitian, using cyclicity in the partial trace for operators on the traced factor, and \(\|B_j\|_\infty\le\|E\|_\infty\) by contractivity of normalized partial trace and unitarity of \(S_j\). In an eigenbasis of \(S_j\), the matrix \(I_N/s^2+S_j\otimes B_j\) is a sum of positive products: each second-factor coefficient is \(I_b/s^2\pm B_j\), which is positive. Summing over j proves separability of \(I_N+E\), hence of \(\rho\).

Generate the uniform simplex by \(\lambda_i=Y_i/\sum_jY_j\) with independent rate-one exponentials \(Y_i\). On the event \(Y_i\in[1,1+s^{-2}]\) for all i, one has \(|N\lambda_i-1|\le s^{-2}\). Thus every unitary gives a separable state on this event, whose probability is at least \((e^{-2}/s^2)^N\). At \(s=2\) this yields the claimed exponential lower bound for \(P_{2,N/2}\), and at \(s=d\) a power of two it yields \(P_{d,d}\ge e^{-N(2+\log N)}\). For example, already at the same even dimensions \(N=4^k\) the negative log grows on the \(N\log N\) scale for the balanced factorizations and is at most linear for the qubit factorizations. Even both factors can tend to infinity: at \(N=4^{k^2}\) take \(s=2^k\), yielding negative log \(o(N\log N)\) rather than the balanced lower bound on the negative log.

**Why the numerical PPT proxy can have the wrong scale.** In fact the probability of a positive partial transpose is at least \(e^{-C'N}\) even in the balanced case of this same ensemble. To see this, require \(Y_i\in[1,1+a]\) for a small fixed \(a>0\), so the matrix of eigenvalue displacements \(D=\operatorname{diag}(N\lambda_i-1)\) has trace zero and \(\|D\|_\infty\le a\). Conditional on the spectrum, for each fixed unit vector \(w\in\mathbb C^N\) the real function \(\langle w,(UDU^*)^\Gamma w\rangle\) has mean zero and Lipschitz constant at most \(2a\) in Hilbert–Schmidt distance. This follows by writing it as \(\operatorname{tr}[(ww^*)^\Gamma UDU^*]\) and using \(\|(ww^*)^\Gamma\|_2=1\); here \(\Gamma\) denotes partial transposition. Concentration and a \(1/4\)-net of at most \(9^{2N}\) vectors give, for sufficiently small constant \(a\), conditional probability at least \(1-e^{-N}\) that every net test has absolute value at most \(1/3\). The usual net norm comparison gives \(\|(UDU^*)^\Gamma\|_\infty\le 2/3\), because the net approximation error is at most half the operator norm. Thus \(\rho^\Gamma\ge0\) on that event. The spectrum event has probability \((e^{-1}-e^{-1-a})^N\), achieving the claimed PPT lower bound. It does not give an exact PPT rate or settle the paper's numerical suggestion about PPT and factorization. It does show an exponential-scale separation from separability under their actual sampling model.

The exact contradiction is to a finite exponential law: \(-N^{-1}\log P_{d,d}\to+\infty\). A mere exponential *upper* bound remains true here. The refuted prediction is about separability, not the auxiliary PPT percentage plotted in the original. [Exact source](20261205-new-1001-zyczkowski-separable-rate-source.md) and [separate prior-art screen](20261205-new-1001-zyczkowski-separable-rate-prior-art.md). No independent review or world-priority claim.
