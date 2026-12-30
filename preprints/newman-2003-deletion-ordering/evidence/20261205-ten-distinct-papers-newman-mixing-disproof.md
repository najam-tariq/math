# Opposite robustness orderings in one assortativity family

December 5, 2026. Hand construction for the [robustness extension in Newman's published §III C and §IV](20261205-ten-distinct-papers-newman-mixing-admission.md), *Physical Review E* **67**, 026126 (2003). [Exact-claim and prior-art audit](20261205-ten-distinct-papers-newman-mixing-prior-art.md).

**Claim.** Within one family of the form of Newman's eq. (35), with fixed vertex-degree distribution, an assortative ensemble can be strictly more robust to removal in order of initial degree and strictly less robust to uniform vertex deletion than a disassortative ensemble. In both comparisons robustness means the fraction of deleted vertices the ensemble can withstand before losing the giant component. All edge-type probabilities are strictly positive. This negates the proposed carryover from degree-targeted to random deletion in the general model. The particular rank-one direction of eq. (37) is not the one tested here.

## 1. The two joint endpoint laws

Order the excess degrees as \(k=0,2,4\), so vertex degrees are \(d=1,3,5\). Let the common marginal at an edge endpoint be \(q=(8,11,1)/20\), with separable law \(Q=qq^{\mathsf T}\). Use the two endpoint tables
\[
 E_- =\frac{1}{1000}\begin{pmatrix}10&389&1\\389&160&1\\1&1&48\end{pmatrix},\qquad
 E_+ =\frac{26}{25}Q-\frac1{25}E_-=
 \frac1{50000}\begin{pmatrix}8300&10662&1038\\10662&15410&1428\\1038&1428&34\end{pmatrix}.
\]
Each is symmetric, has row and column sums \(q\), and has strictly positive entries. The common law of vertex degrees \(1,3,5\) has proportions \((120,55,3)/178\) because its entries are proportional to \(q_i/d_i\).

The mean and variance of excess degree under \(q\) are \(13/10\) and \(131/100\). Under \(E_-\), the mean product of the two excess degrees is \((4\cdot160+16\cdot1+16\cdot48)/1000=178/125\). Subtract the squared mean to obtain covariance \(-133/500\) and hence Pearson coefficient \(-133/655<0\). The coefficient for \(E_+\) is \(+133/16375>0\): its deviation from \(Q\) is minus \(1/25\) times that of \(E_-\). In particular the two laws belong to a single eq. (35) family: take \(M=(E_--Q)/(-133/500)\), so it has zero row sums and \(\sum_{ij}k_i k_j M_{ij}=1\); then \(E(r)=Q+r\,\operatorname{Var}(k)M\). The whole segment between the two values of \(r\) stays strictly positive.

## 2. Checking a giant without a simulation

For either table let \(P_{ij}=e_{ij}/q_i\) be the conditional type at the other end of a stub from type \(i\). If vertices of original type \(j\) survive independently with proportion \(s_j\), the forward mean matrix in the locally tree-like model (the particles are unexamined outgoing stubs) is
\[
 B_{ij}=P_{ij}s_j k_j.
\tag{1}
\]
Here an exposed stub from type \(i\) finds a type \(j\) vertex with probability \(P_{ij}\); a surviving such vertex contributes \(k_j\) further stubs. We use only two simple tests: if the largest row sum of (1) is below one there is no giant, and a single type \(i\) already supplies a giant when \(s_i k_i P_{ii}>1\). These tests bound the true giant-loss transitions, not the initial giant sizes.

Here is a finite-graph justification, including the relation to Newman's weighted ensemble. Take compatible sizes, with \(S q_i\) stubs in type \(i\), for \(S\) the total number of stubs. The prescribed table \(E\) is realized by uniformly partitioning the type-\(i\) stubs into pools of size \(S e_{ij}\), then matching paired pools independently and uniformly (an internal pool is matched to itself; choose sizes with even internal pool counts). For any fixed radius, component exploration converges to the finite-type branching exploration (1): it samples only boundedly many stubs from pools of linear size, proportion errors tend to zero, and the probability of a collision tends to zero. If all row sums are bounded by \(m_0<1\), a vertex of maximum degree five has limiting probability at most \(5m_0^{\ell-1}\) to have a surviving path reaching distance \(\ell\). A component of linear size forces such a path from each of its vertices for each fixed \(\ell\) and large enough network size, since degree is bounded. Apply Markov's inequality to the fraction of vertices with such paths, first let network size tend to infinity, then let \(\ell\) tend to infinity. The largest component has size \(o_p(n)\).

For the positive test, look only at edges internal to type \(i\). The number of internal stubs at a type-\(i\) vertex converges in distribution to \(D\sim\mathrm{Binomial}(d_i,P_{ii})\), by sampling its finitely many stubs from its type pool. The empirical law converges in probability too: two distinct vertices sample asymptotically independently, so the variance of every empirical frequency tends to zero. Conditional on that degree sequence, the subgraph is the ordinary configuration model, with degrees bounded by five. Its mean is positive and \(\mathbb E[D(D-1)]/\mathbb ED=k_i P_{ii}\). The [single-type percolation theorem, Janson Corollary 3.6](https://www2.math.uu.se/~svantejs/papers/sj215.pdf#page=13), gives a giant of linear size under type-\(i\) retention \(0<s_i<1\) when \(s_i k_i P_{ii}>1\); bounded degrees and the strictly positive binomial probabilities meet its degree-sequence hypotheses. Retaining other types cannot remove that giant. Both tests still hold under a sufficiently small perturbation of the table, since all the inequalities used are strict.

For the law in Newman's eq. (29), a degree-prescribed matching with empirical endpoint table \(X=(x_{ij})\) has weight \(\prod_{i<j}e_{ij}^{Sx_{ij}}\prod_i e_{ii}^{Sx_{ii}/2}\). Conditional on \(X\), it is the same uniform pool construction with \(X\) in place of \(E\). To see that \(X\to E\), the number of labeled matchings at that table is
\[
 \frac{\prod_i(Sq_i)!}{\prod_{i<j}(Sx_{ij})!\prod_i 2^{Sx_{ii}/2}(Sx_{ii}/2)!}.
\]
This counts the partitions of the type pools and then their matchings. Multiply by the weight and take logs; Stirling's formula leaves a table-independent term minus \(S\sum_{ij}x_{ij}\log(x_{ij}/e_{ij})/2\), up to \(O(\log S)\) uniformly. The entropy term is nonnegative and zero only at \(E\), compatible along our rational sizes. The number of tables is polynomial in \(S\), so tables outside every neighborhood of \(E\) have probability tending to zero. The same argument works if vertex-type counts are first sampled from the common vertex law: their stub marginal tends to \(q\), and a feasible table tending to \(E\) can be obtained by rounding off-diagonal entries and using diagonals for the margins, with bounded parity corrections (all entries of \(E\) are positive). Thus the bounds apply to Newman's weighted law as well as the exactly prescribed mixing. One may order ties randomly in an original-degree ranking; equivalently for the estimates use independent labels within each equal-degree class. Strict margins and the concentration of class counts give the same comparisons with an exact number removed, by coupling between slightly larger and smaller retention probabilities.

The comparisons also apply to simple graphs: for bounded degrees and strictly positive limiting pool proportions, the probability a pool matching is simple is bounded away from zero. For completeness, count loops and unordered pairs of parallel edges as bad events in the matching. For any fixed factorial moment, a collection of disjoint bad cycles with \(v\) vertices uses \(v\) edges, and its probability is asymptotic to the product of their probabilities, by the fixed-size pool sampling formula. A collection with overlapping distinct bad cycles has a connected group with more edges than vertices, hence contributes \(O(S^{-1})\) after choices of its vertices and boundedly many stubs per vertex. Thus the factorial moments of the bad count tend to those of a Poisson variable with finite mean (the limiting first moment), and the probability of zero bad events has a positive limit. The estimates are uniform as the empirical table tends to \(E\). Conditioning on simplicity preserves all statements holding with high probability. With a prescribed degree sequence, a simple graph has the same number of labeled-stub representations regardless of its edge pattern, so this also respects the weighting in eq. (29).

## 3. The inequalities reverse

**Uniform deletion.** Since \(E_+\le(26/25)Q\) componentwise, at uniform retention \(s\) every row sum of (1) is at most \(s(26/25)(13/10)\). At \(s=3/5\) this is strictly below one. In \(E_-\), the degree-five class alone has forward mean \(s\cdot4(48/50)=s\cdot96/25\); at \(s=2/5\) it is strictly above one. Thus the disassortative ensemble survives even under strictly more uniform deletion than destroys the assortative one.

**Deletion in order of starting degree.** In \(E_-\), already when only a tenth of degree-five vertices are retained and the other vertices are untouched, no giant survives. Type zero leaves have no forward continuations, so discard their stubs from (1) for the subcritical test. The two remaining row sums are
\[
 2\frac{160}{550}+\frac4{10}\frac{1}{550}<1,
 \qquad
 2\frac{1}{50}+\frac4{10}\frac{48}{50}<1.
\]
In \(E_+\), even after all degree-five vertices have been removed and a further tenth of the degree-three vertices are removed, the degree-three subgraph has forward mean
\[
 \frac9{10}\cdot2\frac{15410}{27500}=\frac{13869}{13750}>1.
\]
The degree proportions are the same for both ensembles, so this is a strictly larger targeted removal fraction: asymptotically \((3+55/10)/178\) versus \((9/10)(3/178)\). In particular both ensembles have a giant before any deletions. The inequalities compare the giant-loss thresholds in two deletion protocols, in opposite orders, and prove the claim.

**Boundary of the result.** Our direction \(M\) in (35) is indefinite. With the paper's special direction (37), which is a positive rank-one update to \(Q\) as \(r\) increases, the analogous random-threshold reversal is impossible by symmetric matrix monotonicity. This example leaves those simulations intact and shows that the proposed qualitative carryover needs an extra restriction on the general mixing matrix.
