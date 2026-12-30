# Finer ReLU features increase effective model complexity and test error

December 5, 2026. Solo hand construction and proof. Target: [Nakkiran et al., original ICLR 2020 Hypothesis 1, p. 3 and 1,108-citation receipt](20261205-ten-distinct-papers-nakkiran-emc-admission.md). The counterexample is to the over-parameterized direction of the published generalized double descent hypothesis. It uses its actual expected training-error definition of effective model complexity (EMC) and the paper's stated tolerance \(1/10\).

## Distribution and the training procedure

Draw \(X\) with equal probability uniformly from the two intervals \([-2,-1]\) and \([1,2]\). Its clean class is \(g(X)=\operatorname{sign}(X)\), and the observed label \(Y\) is the clean class independently flipped with probability \(\rho=1/4\). Use the same fixed distribution for iid training and test examples. This is a balanced, continuous, separated two-class problem with feature-independent symmetric label noise. Neither the data distribution nor the noise law depends on \(n\) or on the network size.

For even \(b\), partition each interval into \(b/2\) equal cells, each of probability \(1/b\). If a cell has endpoints \(a,d\) and midpoint \(c\), its feature is the continuous tent
\[
\phi(x)=\frac{2}{d-a}\big((x-a)_+-2(x-c)_++(x-d)_+\big).
\]
The two-layer ReLU score is \(f_w(x)=\sum_{j=1}^b w_j\phi_j(x)\). Fit its linear readout with ordinary squared loss and a fixed positive ridge penalty by minimizing \(\sum_{i=1}^m (Y_i-f_w(X_i))^2+\lambda\|w\|_2^2\), for any fixed \(\lambda>0\). Equivalently, ordinary full-batch gradient descent run to convergence on this strictly convex readout objective finds the same solution. Only the resolution and corresponding hidden width change. The readout is trained at both widths, and the fixed features depend on no training labels. Disjoint interior supports give
\[
w_j=\frac{\sum_{i:X_i\in j}Y_i\phi_j(X_i)}
{\lambda+\sum_{i:X_i\in j}\phi_j(X_i)^2}.
\]
Predict the sign of the score, with any one fixed label for a zero score. Cell endpoints have probability zero. Within a cell predictions are constant; with exactly one sampled point in the cell the prediction is its observed label.

## Actual effective model complexity increases

Let \(e_m(b)\) be expected training misclassification on \(m\) samples and let \(E_b=\max\{m:e_m(b)\le1/10\}\). A training example can be misclassified only if some other sample shares its cell and has the opposite label, since a cell with just one label has that sign. The probability of a shared cell and opposite labels for a fixed pair is \(2\rho(1-\rho)/b=3/(8b)\). Hence
\[
e_m(b)\le \frac{3(m-1)}{8b},\qquad E_b\ge \lfloor 4b/15\rfloor+1.
\]

Conversely, put \(Z_j=\sum_{i=1}^m Y_i\,1_{\{X_i\in j\}}\). Every classifier constant on each cell makes at least \((m-\sum_j|Z_j|)/2\) training mistakes. The summands of \(Z_j\) have mean \(g_j(1-2\rho)/b\) and variance at most \(1/b\). By Cauchy–Schwarz, \(\mathbb E|Z_j|\le m(1-2\rho)/b+\sqrt{m/b}\). It follows that
\[
e_m(b)\ge \rho-\tfrac12\sqrt{b/m}.
\]
In particular \(e_m(b)\ge1/8>1/10\) for every \(m\ge16b\), so \(E_b<16b\); no assumption that \(e_m\) is monotone is needed for this upper bound. Set \(b'=64b\). At \(m=16b\), \(e_m(b')<3/32<1/10\), so \(E_{b'}\ge16b>E_b\). Both EMCs are finite, strictly ordered, and can be arbitrarily large relative to the actual \(n\) used in the test. For example, let \(n\to\infty\) and take \(b=2n^2\).

## Expected independent test error strictly worsens

Given an independent test point's cell, let \(K\) be its occupancy among the \(n\) training examples. Then \(K\sim\operatorname{Bin}(n,1/b)\), independently of which cell the test point occupies. An empty cell gives clean-class accuracy \(1/2\) averaged across the balanced cells. With one observation clean accuracy is \(1-\rho=3/4\). With \(k\ge2\) observations, condition on their positive tent heights. The event that the clean-class signed sum is positive is increasing in the independent signs, which equal the clean sign with probability \(3/4\). Under fair signs, the averaged clean accuracy would be \(1/2\) by symmetry; a tie, if any, contributes \(1/2\) across the two reflected clusters. Monotone coupling therefore makes the actual clean accuracy at least \(1/2\) and at most \(1\) for any positive occupancy.

The noisy test risk is \(R_b=\tfrac12-(1-2\rho)(q_b-\tfrac12)\), where \(q_b\) is expected accuracy for the clean class. Thus
\[
\frac18\frac{n}{b}\left(1-\frac1b\right)^{n-1}
\ \le\ \tfrac12-R_b
\ \le\ \frac14\frac nb.
\]
If \(1\le n\le b/2\), the left side is at least \(n/(16b)\). For \(b'=64b\) the right side is \(n/(256b)\). As a result
\[
E_{64b}>E_b,\qquad R_{64b}-R_b\ge\frac{15n}{256b}>0.
\]
For any fixed proposed separation from the interpolation regime, the preceding choice \(b=2n^2\) eventually lies beyond it at both widths. The effect holds without relying on equality of risks, a regime boundary, label memorization on a finitely supported distribution, or substituting parameter count for EMC.

## The change in width can be made arbitrarily small in relative terms

For a second version, replace each tent by the ReLU trapezoid equal to one on a central \(1-1/b\) fraction of its cell, zero at the endpoints and outside, with linear ramps. This is a linear combination of four ReLUs; training is exactly the same ridge readout. Its output and the majority-on-each-cell classifier agree for the training sample whenever all observations in the relevant cell are on the plateau. For a chosen training example, the probability of a ramp in its cell is at most \((1+(m-1)/b)/b\), by the union bound on the example itself and on the other examples. The expected training-error difference is bounded by that same quantity.

For majority voting, with \(K=1+\operatorname{Bin}(m-1,1/b)\) the size of a randomly chosen training example's cell, expected training error is \(\mathbb E h_K\), where \(h_k=\mathbb E\min(B_k/k,1-B_k/k)\), \(B_k\sim\operatorname{Bin}(k,\rho)\). Exchangeability gives this formula even in tied cells, where either decision misclassifies exactly half the examples. The function \(h_k\) is nondecreasing in \(k\): the mean of the \(k\)-element averages obtained by removing one observation from \(k+1\) is the full \((k+1)\)-element average, and \(z\mapsto\min(z,1-z)\) is concave. Also \(h_1=0<h_2\) and \(h_k\to\rho\) by the law of large numbers. If \(m/b\to u\ge0\), the occupancy distribution tends to \(1+\operatorname{Pois}(u)\) by the binomial formula, so the trapezoid training error tends to \(H(u)=\mathbb E h_{1+\operatorname{Pois}(u)}\). This is continuous, strictly increasing from zero to \(\rho\): for \(v>u\), couple by adding an independent Poisson variable and use the event that the first variable is zero and the increment is one. The plateau error vanishes on every bounded \(m/b\) range. The earlier all-classifier upper bound still gives \(E_b/b<16\), so the unique \(u_*\) with \(H(u_*)=1/10\) satisfies \(E_b/b\to u_*\). For the lower limit test \(m=\lfloor u b\rfloor\) for \(0<u<u_*\); for the upper limit take any converging subsequence of \(E_b/b\) and use \(H(u)\le1/10\).

The zero- and one-occupant test calculations are unchanged, and occupancies of at least two have probability at most \(\binom n2/b^2\). Consequently \(R_b=\tfrac12-\tfrac18(n/b)+O((n/b)^2)\) as \(n/b\to0\). Fix any \(\eta>0\), take \(b'\) to be the even integer nearest \((1+\eta)b\), and let \(b=2n^2\). Then \(E_{b'}/E_b\to1+\eta\) and \((R_{b'}-R_b)/(n/b)\to\eta/[8(1+\eta)]>0\). Thus the strict reversal also occurs for any fixed positive fractional increase, however small.

The conclusion concerns the universal direction in Hypothesis 1 for neural-network-based classification, not the existence of double descent in the specific fully trained ResNets, CNNs and Transformers in the article. The local ReLU features give this family an explicit inductive bias; the original hypothesis does not require learning every layer or prescribe nonlocal features. The separate [claim and prior-art audit](20261205-ten-distinct-papers-nakkiran-emc-audit.md) records that distinction. No independent mathematical review or formal proof checker was used.
