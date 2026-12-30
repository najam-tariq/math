# Equal interaction blocks can reverse May's stability prediction

December 5, 2026. Solo pen-and-paper result. Target: [May (1972), printed p. 414, final block-organization prediction and exact 3,427-citation receipt](20261205-ten-distinct-papers-may-block-stability-admission.md). In May's original centered independent interaction model, equally sized blocks can have stability probability tending to zero while the unstructured layout with the same interaction distribution and connectance has stability probability tending to one. The construction also matches the number of present interactions in each row. It concerns linear stability under \(A=B-I\), exactly May's criterion, and imposes no requirements on population dynamics beyond that matrix model.

## Unstructured centered interactions: a determinant bound

Let \(n\ge2,\ 1\le d<n\), \(C=d/(n-1)\), and set the diagonal of \(B\) to zero. Choose an unstructured directed off-diagonal support by one of the following prescriptions:

1. Include each ordered off-diagonal position with probability \(C\), independently, as in May's probabilistic model.
2. Choose \(nd\) of the \(n(n-1)\) positions uniformly without replacement, so the realized connectance is exactly \(C\).
3. For each row independently, choose \(d\) other columns uniformly without replacement, so *every row*, as well as the full matrix, has exactly the prescribed number of interactions.

On present positions put independent copies of a centered real random variable with variance \(\sigma^2\), independent of the support. All three support distributions have the same probability \(C\) for each single off-diagonal position. The expectation below is over both the positions and the weights. Define \(D(z)=\det(I-zB)=1+\sum_{k=2}^n c_k z^k\), since the diagonal is zero. A term of \(c_k\) consists of choosing a \(k\)-subset and a permutation of that subset with no fixed point, and taking the signed product of its \(k\) ordered entries. This is the expansion in disjoint directed cycles. Different terms have different sets of ordered entries, so conditional on the support they are orthogonal in second moment: in their product at least one centered independent weight occurs exactly once, whenever all entries are present. Thus only the squares of individual monomials remain.

For a given term, the chance that all its positions are present is \(C^k\) in case 1. In case 2 it is \((nd)_k/[n(n-1)]_k\le C^k\), where \((u)_k\) is the falling factorial. In case 3 it is exactly \(C^k\) because a permutation term uses distinct rows. There are at most \(\binom nk k!\le n^k\) terms. Consequently
\[
\mathbb E c_k^2\le (n C\sigma^2)^k,\qquad
\mathbb E\sum_{k=2}^n |c_k|\le\frac{a^2}{1-a}
\quad\text{if } a=\sigma\sqrt{nC}<1.
\]
If \(\sum_{k=2}^n |c_k|<1\), then \(D\) has no zero for \(|z|\le1\), because there \(|D(z)-1|<1\). Hence every eigenvalue of \(B\) has modulus strictly less than one and \(A\) is strictly stable. Markov's inequality proves, for each of the three unstructured ensembles,
\[
\Pr(A\text{ unstable or marginal})\le \frac{a^2}{1-a}.
\tag{1}
\]
This is a finite bound, independent of any circular law, spectral-edge limit, numerical experiment, or consideration of the sign of the resolvent.

## Organized equal blocks: an instability event becomes typical

Choose \(n=K(d+1)\). Instead of a random layout, partition the \(n\) rows and columns into \(K\) equal blocks of size \(d+1\), put an interaction at every off-diagonal position inside each block, and put zeros everywhere else. This is the same kind of disjoint block organization as May's motivating example. It has exactly \(nd\) present interactions and each row has \(d\), matching case 3 exactly and case 2 in total. Draw each present weight independently from the *same* \(N(0,\sigma^2)\) law in both layouts.

Take \(\sigma=d^{-3/4}\) and let \(p=\Pr(G>2)>0\) for \(G\sim N(0,1)\). In a specified block, the event that every one of its \(d(d+1)\) present entries exceeds \(2\sigma\) has probability \(p^{d(d+1)}\). On this event the block is a nonnegative matrix with every row sum greater than \(2d\sigma=2d^{1/4}>1\). By Perron–Frobenius its largest nonnegative eigenvalue exceeds one. One such block makes \(B-I\) strictly unstable. Different blocks are independent, so
\[
\Pr(A_{\mathrm{blocks}}\text{ stable})\le
(1-p^{d(d+1)})^K\le \exp(-Kp^{d(d+1)}).
\tag{2}
\]
Set \(K=\lceil p^{-2d(d+1)}\rceil\). Let \(d\to\infty\). In the unstructured ensembles \(a^2=n d\sigma^2/(n-1)=d^{-1/2} n/(n-1)\to0\), so (1) gives stability probability tending to one. In the block ensemble (2) gives stability probability tending to zero. Blocks grow in size as well as number; there are no singleton blocks, self-interaction changes, covariance changes, planted nonzero averages for the weights, or interaction budget changes. The positive-block event was defined only to prove a lower bound on the probability of instability under the stipulated centered Gaussian law; it is not a conditioning step in the construction.

**A second strength regime.** For \(\sigma=(4\sqrt d)^{-1}\) and \(n\ge16\), \(a^2\le1/15\), \(a<0.26\) and the right side of (1) is less than \(0.091\). For \(d\ge16\) the positive-block event still gives an eigenvalue exceeding \(2d\sigma=\sqrt d/2>1\), so (2) still applies. The reversal also holds at a fixed fraction of the nominal May stability threshold, with unstructured stability above 90% and block stability tending to zero. Alternatively fix any sufficiently large \(d\), hence a single fixed nonzero \(\sigma\), and grow \(K\); the same finite bounds apply to all large \(K\).

**The block layout can also be weakly connected.** Start with the same equal blocks. In each of the first \(K-1\) blocks change one off-diagonal position in one row to an interaction toward the next block, retaining the distribution of all present weights and exactly \(d\) positions per row. The graph of positions is connected when directions are ignored. The matrix is block upper triangular, so its eigenvalues are still exactly those of its diagonal blocks. Each such block has at least \(d-1\) present entries in every row; when all its present entries exceed \(2\sigma\), the minimum row sum exceeds \(2(d-1)\sigma>1\) in both displayed regimes for \(d\ge16\). Block events remain independent and each probability is at least \(p^{d(d+1)}\). The conclusion therefore does not depend on disconnectedness. This optional variant does not claim that the graph of positions is strongly connected.

This proves the opposite ordering of stability probabilities, at identical \(n,C,\sigma\) and damping, for May's block comparison. It does not contradict the main unstructured May threshold in its ordinary regime. The [separate audit](20261205-ten-distinct-papers-may-block-stability-audit.md) distinguishes this result from earlier findings about two macroscopic blocks, nonzero means, correlated interactions, and corrections to edge-fluctuation scales. Hand checked only; no independent or kernel verification.
