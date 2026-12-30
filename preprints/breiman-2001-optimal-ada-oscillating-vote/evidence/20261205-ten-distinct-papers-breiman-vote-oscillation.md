# AdaBoost with a fixed weak learner and no limiting vote

December 5, 2026. Solo hand construction. This is a counterexample to the extension of the AdaBoost vote convergence prediction to arbitrary deterministic weak learners with a uniform weak edge. It is not counted: Breiman's explanation of the intended conjecture uses the globally minimum error at each round. The construction deliberately relaxes that condition.

## Counterexample

Fix a group size \(k\ge 3\). There are \(2k+1\) training points in \(A\sqcup B\sqcup\{0\}\), with \(|A|=|B|=k\), and one designated test point \(z\). Take any nonconstant binary training labeling. For each \(i\in A\sqcup B\) define \(h_i\) to reproduce the training labels except at \(i\), where it gives the other label. At \(z\), precisely the \(h_i\) with \(i\in A\) predict \(+1\). These are distinct fixed classifiers. They can also be realized as fixed decision stumps: assign one binary feature to each of the \(2k\) prescribed prediction columns, including its value at \(z\), and read the corresponding feature.

Use ordinary AdaBoost.M1, starting uniformly. The deterministic base learner is defined on every strictly positive weight vector \(w\) by the following rule. Set \(u_G=\max_{i\in G}w_i\) for \(G=A,B\). Let \(G\) be the group with larger \(u_G\), breaking an equality in favor of \(A\); write \(H\) for the other group. If
\[
u_G w_0^{15}\ge 4u_H^{16},
\]
choose \(H\); otherwise choose \(G\). Within the chosen group return the classifier \(h_i\) for a least-weight point, with a fixed index order to break ties. This rule uses only the current weights and finitely many polynomial comparisons, with no round index or hidden state.

If \(e=w_i\) is the chosen error, then \(0<e\le 1/k\). Write
\[
q=\log((1-e)/e),\qquad d=\log(2(1-e)).
\]
AdaBoost multiplies the selected weight by \(1/(2e)\) and every other weight by \(1/(2(1-e))\). In particular \(w_i'=1/2\), every other weight is strictly smaller than \(1/2\), weights remain positive, and the rule has a uniform error advantage of at least \(1/6\) over \(1/2\). With larger \(k\), the error difference from the global optimum at every round is at most \(1/k\), so any fixed positive additive tolerance suffices. The construction makes no multiplicative approximation claim.

Set \(x=-\log w_0\), \(r_i=\log(w_i/w_0)\) and \(s_G=\max_{i\in G}r_i\). Each round increments \(x\) by \(d\), increments the selected \(r_i\) by \(q\), and leaves all other \(r_j\) fixed. The selected value becomes \(x'-\log 2\), the strict new maximum. The switch condition becomes \(s_G\ge 16s_H+\log 4\). Uniform initialization gives \(r_i=0\), so \(r_i(t)\) equals the full accumulated vote for \(h_i\) after \(t\) rounds.

The updates split into successive phases using one group at a time. In a phase the other maximum is fixed and the chosen maximum grows by \(d\) per round after the entry round. It must reach the switch threshold, since \(\log(4/3)\le d\le\log 2\). At a switch, the new group's maximum becomes the old maximum plus \(d\), so it cannot reach the reverse threshold on its entry round: the old maximum is positive and \(d\le\log 2<\log 4\). Thus groups alternate forever. Number the phase endpoints \(t_n\) as states immediately before the first update in the opposite group, and let \(m_n\) be the maximum in the group ending its phase there. From the second phase on,
\[
m_n=16m_{n-1}+\log 4+\delta_n,\qquad 0\le\delta_n\le\log 2 .
\]
The error interval follows from the last update crossing the threshold and the entry being below it. The sequence \(m_n\) tends to infinity, \(m_n/m_{n-1}\to16\), and phase lengths tend to infinity because the state variable rises by at most \(\log 2\) per round.

Within each group, the selection of a least-weight point is also the selection of a least \(r_i\). Each selected value is replaced by the strict overall maximum. Thus any \(k\) consecutive rounds within one phase visit all its \(k\) points. At the end of a phase of length at least \(k\), all its values lie in \([m_n-(k-1)\log 2,m_n]\). The frozen group's values retain this same statement with \(m_{n-1}\). Summing the accumulated votes therefore gives, along endpoints of the \(A\) phases,
\[
\frac{\sum_{i\in A}r_i(t_n)}{\sum_{i\in A\cup B}r_i(t_n)}\longrightarrow \frac{16}{17}.
\]
Along endpoints of the \(B\) phases the limit is \(1/17\). This is exactly the normalized \(+1\) vote at \(z\) in Breiman's Eq. (10). Even the binary prediction alternates between these two subsequences. The divergence requires no zero error, nonzero-error initialization convention, varying training set, or gate that depends on time.

## The empirical weight measures also fail to converge

Take the continuous observable \(F(w)=\sum_{i\in A}w_i\) on the closed simplex. During a phase, each update multiplies all weights outside the chosen group by at most \(3/4\). Consequently, using the states just after updates, the sum of deviations of \(F\) from \(1\) over an \(A\) phase is at most \(3\); the sum of deviations from \(0\) over a \(B\) phase is also at most \(3\). Shifting the sampled states by one round changes a time average by at most \(1/t\).

At each phase endpoint \(x(t_n)=m_n+\log 2\). The increment bounds imply
\[
\limsup_n\frac{t_{n-1}}{t_n}
\le\frac{\log 2}{16\log(4/3)}<\frac{3}{16};
\]
the strict inequality uses \((4/3)^3>2\). The average of \(F\) over the first \(t_n\) rounds therefore has limsup at least \(13/16\) and liminf at most \(3/16\). In particular, the empirical weight distributions themselves have no weak limit from the prescribed uniform start. This is a failure of empirical convergence; it does not assert nonexistence of invariant ergodic measures on other subsets or under other weak learners.

Separate [source, scope and prior-art screen](20261205-ten-distinct-papers-breiman-scope.md). No independent verification or established priority.

## Exhaustive learner on the same training construction

If the learner always chooses the least weight among *all* \(2k\) singleton errors, the same strict-new-maximum property forces each \(2k\) consecutive rounds to use every classifier once. Hence at all sufficiently late times the \(r_i\) differ by at most \((2k-1)\log 2\); all tend to infinity since \(x\) does. The normalized coefficient of each classifier tends to \(1/(2k)\), and the normalized vote at every point converges. This proves the present singleton geometry cannot carry the observed vote failure into the globally optimal version.
