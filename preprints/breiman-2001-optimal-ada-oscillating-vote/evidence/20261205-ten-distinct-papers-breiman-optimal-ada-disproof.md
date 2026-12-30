# Exactly optimal AdaBoost with no limiting empirical law or weighted vote

December 5, 2026 UTC. Solo hand construction. Target: [Leo Breiman, *Random Forests*, Machine Learning 45 (2001), §7 p. 20 following Eq. (10)](https://www.eecis.udel.edu/~shatkay/Course/papers/BreimanRandomForests2001.pdf#page=16), DOI 10.1023/A:1010933404324. [Earlier exact-scope note](20261205-ten-distinct-papers-breiman-scope.md); [fresh exact source and separate prior-art audit](20261205-ten-distinct-papers-breiman-optimal-ada-audit.md). The original conjectures an ergodic invariant weight law for deterministic AdaBoost and the resulting convergence of its normalized vote to the corresponding random-forest vote. The counterexample starts uniformly and the weak learner exhaustively minimizes current weighted training error on every call.

**Result.** With six distinct training error sets, a fixed deterministic best-learner rule produces an empirical weight law that fails to converge even on a polynomial test function. Every subsequential empirical measure is noninvariant for the selected AdaBoost map. With twelve fixed classifiers (each of those six training rules has two realizations agreeing on the training set but with distinct predictions at one test point), the **same distribution orbit** also gives two different subsequential limits, \(2/3\) and \(1/3\), for Breiman's exact Eq. (10). Thus no invariant law in the sense needed for that asymptotic equivalence can describe this run. The claim is not that the map has no invariant probability on any unrelated initial state.

## One factor: an exact optimal update

Use eight labeled positions in four groups of sizes \(1,2,4,1\), denoted active groups \(1,2,3\), and a spectator. In one factor there are three error sets, one per active group. The spectator is never an error. Denote the sorted active weights at the \(k\)-th local update by \(p_k,u_k,R_k\), and the spectator mass by \(d_k\). At uniform initialization these are \((1,2,4,1)/8\). The optimal local error is \(p_k\). AdaBoost rescales the selected error set to mass \(1/2\); everything else is multiplied by \(1/[2(1-p_k)]\). The smallest active weight therefore becomes the largest. With \(R_k=1/2\), the other active weights are in the same order as before, strictly below \(1/2\). The recurrence is
\[
 p_{k+1}=\frac{1/2-d_k-p_k}{2(1-p_k)},\qquad
 d_{k+1}=\frac{d_k}{2(1-p_k)},\qquad R_{k+1}=1/2 .
\]

For an exact check of the order and monotonicity, put
\[
 p_*=\frac{3-\sqrt5}{4},\quad c=\frac{\sqrt5-1}{2},\quad
 x_k=p_*-p_k,\quad r_k=x_k/d_k.
\]
The value \(p_*\) is the fixed point of the displayed \(p\)-update at \(d=0\), and \(1-2p_*=c\), \(2(1-p_*)=1/c\). Direct substitution gives \(r_{k+1}=1-c r_k\). Initially \(r_0=5-2\sqrt5\in(1/2,3/4)\), and this interval maps strictly inside itself. These inequalities ensure \(p_k>0\) (use \(p_*>0.19\), \(d_k\le1/8\)), and
\[
 u_k-p_k=1/2-2p_*+(2r_k-1)d_k>0,\qquad u_k<1/2.
\]
Thus the sorted recurrence applies inductively. Also
\[
 0<\frac{x_{k+1}}{x_k}
   =\frac{1/r_k-c}{2(1-p_k)}
   \le (2-c)c=3c-1<1,\qquad d_{k+1}/d_k\le c<1 .
\]
In particular \(p_k\) strictly increases to \(p_*\). The active labels rotate in a fixed order, and their mass vectors tend along the three phases to the cyclic rotations \(g_i\) of \(g_0=(p_*,1/2-p_*,1/2)\), choosing indices \(i\bmod 3\) in the order of the rotation actually taken. Every error is strictly positive and less than \(1/5\). Finally, the spectator statistic \(L_k=-\log d_k\) obeys
\[
 L_k=k\ell+O(1),\qquad \ell=\log(2(1-p_*))>0 ,
 \tag{1}
\]
since \(\sum_k x_k<\infty\).

## Two factors: exact global optimality and oscillation of the weight law

Take the Cartesian product of the two eight-position training indices, i.e. 64 training examples, initialized with uniform weights. Use three row classifiers misclassifying precisely the examples whose first index is in a designated active group, and three column classifiers using the second index instead. They are six distinct training rules. They can be realized by decision stumps on six binary features prescribing the six predictions; an unused coordinate makes all training examples distinct. Assign both positive and negative training labels, and prescribe each prediction accordingly. This gives a fixed finite class, not a sequence of changed training sets.

When the weights factor as a product of the row and column marginals, a row update changes only the row marginal, and a column update only the column marginal: the multiplier is constant across each class of the other index. Induct from uniform initialization. The two-factor optimum is therefore the smaller of the current two local minimum errors. The unique local optimizer rotates through the three active labels. One can include the negatives of all classifiers: their errors on the trajectory are at least \(1/2\), since every active marginal is at most \(1/2\).

Here is one fixed deterministic rule for choosing among global minimizers. At equality of their best row and column errors, if the row spectator mass \(d\) is strictly between 0 and 1, choose the row block first when \(\lfloor\log_2(-\log d)\rfloor\) is even, and the column block first when it is odd. For any other ties use a fixed priority, with the row block first at zero spectator mass. Within a block choose the smallest label among any tied minimizers. Outside the stated cases any fixed exhaustive rule may be used. No iteration number, changing classifier family, or hidden state is an input.

At the start of each two-round batch the two local step counts are equal, so both marginals are exactly the same. Taking either block raises its local minimum error from \(p_k\) to \(p_{k+1}>p_k\). The other block is therefore the **strictly** better block at the next round and is chosen then. This restores equality with both factors updated \(k+1\) times. Hence each batch has exactly two globally optimal rounds. The rule selects the order only; it never selects an error strictly above the best. The equality it uses is structural under this standard initialization and holds at every completed batch.

Let a batch be even or odd according to the parity of \(\lfloor\log_2 L_k\rfloor\). Define \(K_m=\min\{k:L_k\ge2^m\}\) for sufficiently large integers \(m\). By (1), \(K_m=2^m/\ell+O(1)\), and the number of batches in the band \([2^m,2^{m+1})\) is \(2^m/\ell+O(1)\). Up to the end of band \(m\), the fraction of even batches tends to \(2/3\) for even \(m\) and \(1/3\) for odd \(m\), by summing the geometric series of even bands (the \(O(m)\) count error is negligible).

For the empirical weight law, use a continuous polynomial observable of the two vectors \(a,b\) of active marginal masses:
\[
 \Psi(a,b)=\frac{-\det\begin{pmatrix}1&1&1\\a_1&a_2&a_3\\b_1&b_2&b_3\end{pmatrix}}
 {\tfrac12\big[(g_{0,1}-g_{0,2})^2+(g_{0,2}-g_{0,3})^2+(g_{0,3}-g_{0,1})^2\big]} .
\]
It is zero at each batch boundary (identical marginals). At the middle of large batches it tends to \(+1\) for row-first and \(-1\) for column-first, because the limiting marginal pair is \((g_{i+1},g_i)\) or its transpose. The determinant for a cyclic shift is minus the denominator and is independent of \(i\). Thus the empirical averages of \(\Psi\) over complete batches have subsequential limits \(+1/6\) and \(-1/6\). This failure uses only the six distinct training rules.

There is also a direct obstruction to treating any weak empirical limit as invariant. All empirical limits are supported on the nine phase pairs \(g_i\otimes g_j\), with the spectator masses zero. At each such boundary point the fixed rule takes the row block on the tie, so it sends the phase difference \(i-j\pmod3\) to its cyclic successor. An invariant probability on these phase points must give its three phase-difference classes equal mass. Every empirical weak limit instead gives mass \(1/2\) to difference zero: exactly one state per batch approaches a diagonal phase point, and the other approaches an off-diagonal phase point a fixed positive distance away. So no such limit can be invariant.

## Breiman's exact weighted vote

For each of the six rules include two fixed stumps with the same training predictions and opposite predictions at one additional test point \(z\); use separate binary features for the variants to realize them literally. The optimal training error and every distribution update are unchanged. Resolve this secondary tie within the already chosen rule by predicting \(+1\) if the active block's present statistic \(\lfloor\log_2(-\log d)\rfloor\) is even and \(-1\) if it is odd. At zero spectator mass or whenever the logarithm is undefined, take the positive variant. The choice is one fixed function of the weights. At either update within batch \(k\), the block about to be updated has spectator mass \(d_k\); therefore both updates in the batch predict the same sign at \(z\), positive exactly in the even bands.

Both rounds of batch \(k\) have error \(p_k\), and \(Q_k=\log[(1-p_k)/p_k]\) tends to the strictly positive constant \(Q_*=\log[(1-p_*)/p_*]\). Replacing \(Q_k\) by \(Q_*\) in the normalized weighted vote perturbs it by \(o(1)\): the total absolute replacement cost is \(o(n)\) over \(n\) batches, and the denominator is \(2nQ_*+o(n)\). Hence the weighted \(+1\) vote after the complete batches up to successive band ends tends along alternating subsequences to \(2/3\) and \(1/3\). A deterministic start, positive weights, exact exhaustive optimization, and the standard AdaBoost update and vote are all maintained. The test-point variants only translate the existing dynamical failure into the numerical vote in §7; they are not needed to make the empirical weight law fail.

The exact scope is a deterministic state-dependent tie rule among global minimizers, which §7 does not rule out. No failure for a uniquely optimal weak learner or a fixed state-independent index-priority rule is claimed. No standalone invariant measure on an unrelated orbit is asserted impossible.
