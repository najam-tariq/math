# Linear worst-case asymptotic variance for an exact bootstrap filter with Gibbs moves

December 5, 2026. Personally constructed and checked by hand. [Exact p. 338 author conjecture and 2,535-citation receipt](20261205-ten-distinct-papers-pmcmc-variance-source.md); [separate scope and prior-art audit](20261205-ten-distinct-papers-pmcmc-variance-audit.md). Unscored pending exact interpretation. The model has a learnable unknown parameter, informative observations of a persistent hidden state, nonconstant weights, genuine multinomial path resampling, and exact conditioning of the moving parameter. No path is rejuvenated, no backward smoother is added, and no computation is used to find the model or prove the bounds.

## 1. Model and exact algorithm

The static unknown parameter \(\theta\in\{0,1\}\) has equal prior weights. The initial hidden bit \(X_1\) is fair under both states of the parameter. Thereafter set

\[
K_\theta(x,1)=\tfrac14+\tfrac14x+\tfrac14\theta,
\quad Y_t=(Z_t,V_t),
\quad P_\theta(Z_t=1)=\tfrac15+\tfrac35\theta,
\quad P(V_t=1\mid X_t=x)=\tfrac{9+2x}{20}.
\]

The components of \(Y_t\) are conditionally independent given \(\theta,X_t\); the \(Z_t\) sequence is independent of the hidden chain and the \(V_t\) sequence conditional on \(\theta\). All transition probabilities are in \([1/4,3/4]\); all single-observation weights are in \([\underline g,\overline g]=[9/100,44/100]\). Both states remain uncertain after any finite list of observations. The observations distinguish the two parameter values, and the parameter changes the transition of the hidden chain at every step from time two. Each exact parameter conditional is a distribution on two points determined by finite transition and observation counts. The \(V\) observations have nonconstant likelihood on the hidden states.

Use \(N\) unweighted paths after multinomial resampling. Per path, sample \(\theta\) from its exact Gibbs conditional given that path and the observations so far; propagate an additional hidden state via \(K_\theta\), weight by the new observation likelihood, and resample the extended paths multinomially. Refresh \(\theta\) independently conditional on each resampled extended path, retaining it for the next proposal. Moving this refresh to just before the next proposal gives the identical algorithm. A final parameter refresh gives the empirical **joint** posterior. Sampling the initial state fair and the initial parameter from its prior is included in the first proposal.

Fix an observed sequence. Let \(\eta_t\) be the exact posterior of \(X_{1:t}\), \(\pi_t\) the posterior of \(\theta\) marginalized over the path, and \(\pi_t(\theta\mid x)\) the exact conditional used at the Gibbs move. On paths let \(Q_t h(x)\) denote the conditional mean of \(w_t h(x,X_t)\) for one mutation from the old path; its expectation takes the parameter draw just described. Set \(m_t=\eta_{t-1}Q_t1\). Bayes' rule gives \(\eta_t h=\eta_{t-1}Q_t h/m_t\) exactly and \(m_t=P(Y_t=y_t\mid y_{1:t-1})\). In a composition of the \(Q_t\)'s the intermediate Gibbs redraws are changes of conditional representation, so integrating them yields the ordinary marginal predictive likelihood. In particular, if \(x\) is a path of length \(s\) and \(L^\theta_{s,T}(x_s)\) is the future observation likelihood starting from its last state with parameter kept fixed,

\[
Q_{s+1:T}1(x)=\sum_\theta \pi_s(\theta\mid x)L^\theta_{s,T}(x_s).
\]

This can also be checked by induction, cancelling the intermediate conditional normalizing factors with the corresponding weighting. The representation is valid despite the algorithm's re-drawing the parameter at every step.

## 2. Variance increments for the actual bootstrap-and-Gibbs algorithm

For a joint test function \(|f(\theta,x)|\le1\) at time \(T\), write \(f_T(x)=\mathbb E[f(\theta,x)\mid x,y_{1:T}]\). Put, for \(1\le s\le T\),

\[
R_{s,T}(x)=\frac{Q_{s+1:T}1(x)}{\eta_s Q_{s+1:T}1},\qquad
h_{s,T}(x)=\frac{Q_{s+1:T}(f_T-\eta_T f_T)(x)}{\eta_s Q_{s+1:T}1}.
\]

An empty composition is the identity. Then \(\eta_s R_{s,T}=1\), \(\eta_s h_{s,T}=0\), \(|h_{s,T}|\le2R_{s,T}\), and \(Q_s h_{s,T}/m_s=h_{s-1,T}\) by cancellation of normalizers. The time-zero path is deterministic and \(h_{0,T}=0\).

Let \(V_T(f)=\lim_{N\to\infty} N\operatorname{Var}(\widehat\eta_T^N(f)\mid y_{1:T})\), for the empirical joint estimate. For completeness the variance terms are the usual finite-stage particle variance decomposition, obtained here directly. At stage \(s\), apply the resampling statistic to \(h=h_{s,T}\). The weighted average before resampling is \(\sum_i w_i h(Z_i)/\sum_i w_i\). Conditional on the old paths, the proposed extensions (including each fresh parameter draw) are independent; their weighted numerator has conditional mean \(\eta^N_{s-1}Q_s h\). The numerator apart from this mean is a centered proposal innovation. The empirical average after multinomial resampling differs from the weighted average by a second, conditionally centered innovation. Since \(\eta_{s-1}Q_s h=0\), replacing the empirical denominator divided by \(N\) by \(m_s\) in the numerator is negligible at order \(N^{-1/2}\). Finite state spaces at fixed \(T\) and a deterministic positive lower bound on weights justify this in \(L^2\): bounded conditional independent averages have fourth moments of order \(N^{-2}\), and induction with the positive denominator gives the same fourth-moment fluctuation of each empirical coordinate. The product of the centered numerator and the fluctuation of the reciprocal denominator then has squared expectation of order \(N^{-2}\). The propagated conditional mean is precisely \(\eta_{s-1}^N h_{s-1,T}\). Thus the first-order innovations telescope and are uncorrelated (each has conditional mean zero in the order in which it is generated). The additional final parameter draw, conditional on the paths, yields one more centered innovation of limiting variance at most one. All these limits can equivalently be obtained by the finite-stage conditional CLT; the second-moment argument suffices here.

The limiting mutation contribution of stage \(s\) is bounded above by
\[
 m_s^{-2}\eta_{s-1}\mathbb E[w_s^2 h_{s,T}(Z)^2\mid x]
 \le (\overline g/\underline g)\,\eta_s h_{s,T}^2 .
\]
The inequality uses \(w_s^2\le\overline g w_s\) and the exact population update. The resampling contribution is **equal** to \(\eta_s h_{s,T}^2\), since the limiting marks are independently resampled from \(\eta_s\) and its mean of \(h\) is zero. In particular
\[
\sum_{s=1}^T\eta_s h_{s,T}^2\le V_T(f)
\le 1+(1+\overline g/\underline g)\sum_{s=1}^T\eta_s h_{s,T}^2. \tag{1}
\]

## 3. Unknown-parameter term and uniform linear growth

At fixed parameter the ratio of the predictive likelihoods \(L^\theta_{s,T}(z)/L^\theta_{s,T}(z')\) for two last states lies in \([1/3,3]\). For \(T>s\), sum all future outcomes over the first next-state transition, whose rows have pointwise probability ratios in \([1/3,3]\). The two states' observations before the next transition are already in the past; all later nonnegative likelihood summands coincide. For \(T=s\) the ratio is one. Let \(\overline L^\theta_{s,T}=P_\theta(y_{s+1:T}\mid y_{1:s})\); averaging over the exact conditional last state preserves that comparison. Therefore the normalized likelihood ratios satisfy
\[
 R_{s,T}(x)\le3\sum_\theta \pi_s(\theta\mid x)\frac{\pi_T(\theta)}{\pi_s(\theta)},\qquad
 \eta_s R_{s,T}^2\le9\sum_\theta\frac{\pi_T(\theta)^2}{\pi_s(\theta)}. \tag{2}
\]
The first inequality is Bayes' rule with the bound by \(3\overline L^\theta_{s,T}\); the second is Jensen followed by the tower identity \(\eta_s\pi_s(\theta\mid x)=\pi_s(\theta)\). This is the step that accommodates the persistent, unknown parameter without a uniform forgetting assumption on the joint state.

For this explicit model the right side is bounded almost surely uniformly in \(1\le s\le T\), under either true parameter \(\theta_*\). Let \(D=(3/5)\log4\), the KL divergence per observation of the direct \(Z\) component. By the strong law the log likelihood ratio wrong/true in this component is \(-Dt+o(t)\). The hidden-data factor associated with each successive \(V\) observation lies in \([9/20,11/20]\) under either parameter, even after conditioning on earlier \(V\)'s; its log-likelihood-ratio contribution is bounded by \(c=\log(11/9)\) in absolute value. Here \(D>3c\), since \(4>(11/9)^5\). Choose \(\delta>0\) with \(3\delta<D-3c\); put \(L=D-c-\delta>0\) and \(U=D+c+\delta<2L\). Almost surely there are finite positive constants, uniform in \(t\), such that the wrong posterior mass satisfies \(c_1e^{-Ut}\le\pi_t(1-\theta_*)\le c_2e^{-Lt}\), while true posterior mass is bounded below by another positive constant. This follows from the odds bounds for all sufficiently large \(t\) and positivity at the finitely many earlier dates. For \(s\le T\), the wrong contribution to (2) is thus at most \(c_2^2e^{-2LT+Us}/c_1\), and the true contribution is also bounded. Equations (1)–(2) give \(\sup_{\lVert f\rVert_\infty\le1}V_T(f)\le C(Y)T+1\) almost surely.

There is also a linear **data-averaged** bound without using the strong law. For either possible true parameter, \(O_t(\theta)=\pi_t(\theta)/\pi_t(\theta_*)\) is its prior odds times a likelihood-ratio martingale for the observations. For any \(s\le T\),
\[
\mathbb E_{\theta_*}\left[\left.\frac{\pi_T(\theta)^2}{\pi_s(\theta)}\right|Y_{1:s}\right]
\le \mathbb E_{\theta_*}\left[\left.\frac{\pi_T(\theta)}{\pi_s(\theta)}\right|Y_{1:s}\right]
\le \frac{1}{\pi_s(\theta_*)}\mathbb E_{\theta_*}[O_T(\theta)/O_s(\theta)\mid Y_{1:s}]
=\frac{1}{\pi_s(\theta_*)}.
\]
For \(\theta=\theta_*\) use \(O_t=1\). Finally \(\mathbb E_{\theta_*}1/\pi_s(\theta_*)=1/\pi_0(\theta_*)=2\), by summing the expected odds. Therefore the expected worst normalized variance in (1)–(2) is bounded by a deterministic constant times \(T\), plus one. No almost-sure bound is being integrated without proof.

## 4. The linear order is attained; the parameter mean does even better

Use the fixed smoothing statistic \(f(\theta,x)=1_{\{x_1=1\}}\). Its exact mean stays in \([3/14,11/14]\) at all horizons: given either parameter, the initial odds are one, the first \(V\)-observation multiplies the odds by a factor in \([9/11,11/9]\), and the future likelihood ratio for the two possible first hidden states is in \([1/3,3]\). Mixing over the posterior of the parameter keeps the same bounds. For this statistic \(h_{s,T}(x)=R_{s,T}(x)(1_{\{x_1=1\}}-\eta_T f_T)\). Thus \(\eta_s h_{s,T}^2\ge(3/14)^2\eta_s R_{s,T}^2\ge (3/14)^2\) for every \(s\ge1\). The resampling contributions in (1) yield \(V_T(f)\ge(3/14)^2T\). The filter has exactly linear worst-case order for normalized path tests; it is not a model where genealogy or Monte Carlo error disappears.

Conversely for the posterior parameter mean (take \(f=1_{\{\theta=1-\theta_*\}}\)), the same calculation can be sharpened. Split the normalized future likelihood into its true and wrong contributions \(R_*,R_w\) before averaging, so \(h=(1-\pi_T(w))R_w-\pi_T(w)R_*\). The proof of (2) gives \(\eta_s R_\theta^2\le9\pi_T(\theta)^2/\pi_s(\theta)\), separately for each component. Consequently \(\eta_s h^2\le18\pi_T(w)^2(1/\pi_s(w)+1/\pi_s(\theta_*))\). The explicit bounds give \(V_T(f)\le C(Y)T e^{-(2L-U)T}+\pi_T(w)\), where the last term bounds variance of the final parameter draws and \(2L>U\). A parameter test of the type portrayed in the figure can thus have *decreasing* variance for the same filter while the joint path retains its true linear loss. This does not assume any finite-\(N\) collapse is harmless.

## 5. A nonasymptotic normalized bound on an informative submodel

For the strictly positive model above, first consider any data sequence with \(Z_t=0\) for all its dates, and arbitrary \(V\)-data. Each observation then multiplies the wrong/true odds for true \(\theta_*=0\) by at most \((1/4)(11/9)<1\). In particular \(\pi_T(1)/\pi_s(1)\le1\) and \(\pi_T(0)/\pi_s(0)\le2\) for every \(s\le T\). Therefore \(\sup_x R_{s,T}(x)\le6\), simultaneously in both indices and data lengths. A variant makes the same conclusion hold for **almost every data sequence under the true parameter**: change only the direct observation at \(\theta=0\) to \(Z_t=0\) surely (leave \(P_1(Z_t=0)=1/5\)). The new likelihood ratio bound per observation is \((1/5)(11/9)<1\). Conditional on \(\theta_*=0\) all the \(V_t\)'s still give noisy, nonconstant evidence about the persistent hidden state; both parameter values have strictly positive posterior at every finite horizon. Transition probabilities and weight comparisons are unchanged except that one may use \(\overline g=1\), \(\underline g=9/100\) on the realized data, which is all the filter requires for the following proof. The variance, as usual, is conditional on the observations.

More generally whenever the normalized future likelihoods have a common bound \(B\), a short martingale argument gives a uniform finite-\(N\) posterior MSE bound. Write \(Z_s=P(y_{1:s})\), \(\widehat Z_s=\prod_{j=1}^s \widehat m_j\) for the product of empirical mean weights, and \(M_s=\widehat Z_s\eta_s^N(Q_{s+1:T}f_T)/Z_T\). These form a martingale from \(\eta_T f_T\) to \(\widehat Z_T\eta_T^N(f_T)/Z_T\): given the old paths, the conditional expectation of \(\widehat m_s\eta_s^N h\) is \(\eta^N_{s-1}Q_s h\), exactly, by proposal weighting and conditionally unbiased multinomial resampling. The conditional variance of \(\widehat m_s\eta_s^N h\) is at most \(2\overline g^2\|h\|_\infty^2/N\), by bounding the two conditionally centered innovations separately. With \(h=Q_{s+1:T}f_T\), we have \(\|h\|_\infty\le B Z_T/Z_s\) for every \(\|f\|_\infty\le1\). It follows that each martingale increment has unconditional-over-particles variance at most \(D_0 a_{s-1}/N\), where \(a_s=\mathbb E[(\widehat Z_s/Z_s)^2]\) and \(D_0=2B^2(\overline g/\underline g)^2\). Applying this also to the test 1 for every horizon gives \(a_t\le1+(D_0/N)\sum_{s=1}^t a_{s-1}\), hence \(a_t\le(1+D_0/N)^t\) by induction.

Set \(v=(1+D_0/N)^T-1\). The unnormalized martingale estimates of the test and of 1 each have squared error at most \(v\) in expectation, after normalization by the true \(Z_T\). On the event \(\widehat Z_T/Z_T\ge1/2\), the squared error of their ratio is at most eight times the sum of the two squared errors. On the complementary event it is at most four, while that event's probability is at most \(4v\) by Chebyshev. Thus the normalized path-test estimate has MSE at most \(32v\). If \(N\ge T\), \(v\le D_0 e^{D_0}T/N\); if \(N<T\), use the direct MSE bound \(4\le4T/N\). Independent final Gibbs draws add at most \(1/N\) in MSE for a joint test. This proves \(O(T/N)\) for all \(N,T\), with a constant independent of the realized \(V\) data and of the normalized test in this submodel. It is an order bound, not a practically sharp numerical constant.

The first four sections address asymptotic variance as the horizon varies in an everywhere-positive, statistically identifiable model. Section 5 additionally gives a finite-particle result under bounded future amplification. Neither claims a result about unbounded growing test functions without normalization or the specific conditionally Gaussian benchmark plotted in Fig. 23.
