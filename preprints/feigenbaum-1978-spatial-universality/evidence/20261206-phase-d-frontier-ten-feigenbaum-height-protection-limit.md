# The height cutoff leaves too few pulses at its limiting order

December 6 Pacific. Test of the [regular-tip multiplicative construction](20261206-phase-d-frontier-ten-feigenbaum-anchored-multiplicative-cascade.md) for [Feigenbaum's published spatial prediction](20261206-phase-d-frontier-ten-feigenbaum-admission.md). The previous height test protected a particular quadratic parameter prefix. The bounds below give the limiting order of that protection, both necessary and sufficient for a fixed return discrepancy within this construction. They leave the first-new-root rule open.

## Height forces one residue class of phases

Use the logistic seed, affine coordinate \(P(x)=1/2+c x\), \(Q(x)=1-\mu_* x^2\), signed scales \(d_e=Q^{2^e}(0)\), bands \(I_{e,j}\), and gaps \(J_m\) of the [construction](20261206-phase-d-frontier-ten-feigenbaum-anchored-multiplicative-cascade.md#a-quadratic-family-seed-and-its-return-charts). Put \(a=1/\alpha\in(0,1)\). The established analytic spatial and parameter scaling gives, with constants bounded above and below independently of the indices,
\[
 |d_e|\asymp a^e,\qquad \lambda_*-\lambda_N^{\rm q}\asymp\delta^{-N}.
\]
The analytic inputs and bounds are cited in the [original height calculation](20261206-phase-d-frontier-ten-feigenbaum-pulse-parameter-tests.md#protect-a-larger-finite-parameter-prefix-by-height-alone); no renormalization assertion about the perturbed family is used here. Write \(\kappa=\log(a^{-2})/\log\delta\).

Take the pulse supports in \(Q^j(d_m J')\), where \(J'\) is a fixed compact subinterval inside all sufficiently deep \(J_m\), with endpoints not in the support and bounded away from zero. Call a pulse protected through order \(N\) *by height* if its entire physical support lies above \(\lambda_N^{\rm q}\). Every forward value up to that parameter is at most the parameter itself, since the shape has maximum one. This is a sufficient condition for invisibility; the test below is only about this condition.

At any nonzero support point with \(j\ge1\), write \(x=Q^{j-1}(d_m u)\), \(u\in J'\). The next phase has exact physical height
\[
 \lambda_*-P(Q(x))=c\mu_*x^2 .
\]
Thus protection through \(N\) implies \(|x|\le C\delta^{-N/2}\). The central band at depth \(e\) has endpoints \(d_e,d_{e+1}\), with opposite signs and smaller absolute value at least \(C_0a^e\). Consequently if \(e\le m\) and \(C\delta^{-N/2}<C_0a^e\), this predecessor lies in the interior of \(I_{e,0}\). The starting point \(d_m u\) also lies in \(I_{e,0}\) by refinement; its iterate at time \(j-1\) lies in the band with residue \(j-1\pmod{2^e}\). Distinct bands are disjoint, so \(j\equiv1\pmod{2^e}\). The phase \(j=0\) itself is near the critical point, hence cannot be protected for large \(N,m\).

In particular there is a constant \(C_1\) such that one can use \(e=\min\{m,\lfloor N/\kappa\rfloor-C_1\}\) whenever this is positive. In a return prefix of length \(2^{m-\ell}\) there are therefore at most
\[
 C_2\big(1+2^{m-\ell-N/\kappa}\big)
\]
available phases, regardless of the choice of supports inside the gap. For the case \(e=m\), the only possible phase is \(j=1\). There the predecessor \(d_m u\) has magnitude at least \(c_0 a^m\) since \(J'\) is separated from zero. Thus for \(N-\kappa m\) sufficiently large there is **no** admissible phase, including this last one. This check uses both the central-band scale and the exact height identity, not a bound on distortion of a perturbed orbit.

## A bounded number of protected pulses cannot produce a fixed return change

Allow any orientation-preserving pulse diffeomorphism \(h_j\) supported inside \(J'\); it need not be from the same flow or have a common sign. Write \(P_{m,j}(u)=Q^j(d_m u)\) and \(G(P_{m,j}u)=Q(P_{m,j}h_j(u))\) on its gap. For the protected phases \(P_{m,j}(J')\) lie uniformly close to \(1\) in old coordinates: at one support point this follows from its height and, for every point in that gap, it also follows from membership in \(I_{e,1}\). Set
\[
 \epsilon_m=\sup\{|G'(v)-Q'(v)|:v\in I_{e,1}\}.
\]
In a \(C^1\) gap modification \(G\) agrees with \(Q\) on the unmodified Cantor set, which accumulates at \(1\); the difference quotient gives \(G'(1)=Q'(1)\). Thus \(\epsilon_m\to0\) as \(e\to\infty\).

To measure the size of a single pulse, integrate \(G'-Q'\) from the unmodified image of one endpoint of \(J'\). The difference at any input in the gap is at most \(\epsilon_m\,|J'|\sup_{J'}|P_{m,j}'|\). On the other hand, the same difference is \(|Q(P_{m,j}h_j(u))-Q(P_{m,j}u)|\). Its absolute value is bounded *below* by \(c_3\inf_{J'}|P_{m,j}'|\,|h_j(u)-u|\), since \(|Q'|\) is bounded below throughout the protected top band. The uniform prefix distortion bound in the [construction](20261206-phase-d-frontier-ten-feigenbaum-anchored-multiplicative-cascade.md#uniform-distortion-for-long-prefixes-proved-from-schwarzian-bounds) bounds the ratio of the derivative extrema. Consequently \(\|h_j-\mathrm{id}\|_\infty\le C_4\epsilon_m\). This independent derivative check does not require a uniform pulse time or preservation of an individual critical orbit.

The return calculation telescopes in the gap coordinate. The successive changes of its current coordinate add in absolute value; there is no derivative product multiplying this sum. The discrepancy before the final analytic return is at most
\[
 C_5\epsilon_m\big(1+2^{m-\ell-N/\kappa}\big).
\]
For fixed \(\ell\), the final analytic rescaling and return are uniformly Lipschitz on the relevant compact chart. If \(N\ge\kappa(m-\ell)-O(1)\), the discrepancy therefore tends to zero. Conversely a discrepancy bounded below by a positive constant forces an unbounded number of phases and hence \(m-\ell-N/\kappa\to+\infty\) along the altered returns. This is necessary even with arbitrary pulse signs, amplitudes and phase schedules.

## The diverging deficit is sufficient in the same gap model

Suppose \(N\to\infty\) and \(m-\ell-N/\kappa\to+\infty\). This time choose \(e=\lceil N/\kappa\rceil+C_6\). The entire top band \(I_{e,1}\) has deficit at most \(c\mu_*\max(|d_e|,|d_{e+1}|)^2\) from \(\lambda_*\) in physical coordinates. By taking the fixed \(C_6\) large enough this deficit is less than \(\lambda_*-\lambda_N^{\rm q}\). Thus **all** phases with \(j\equiv1\pmod{2^e}\) are protected. There are \(L_m=2^{m-\ell-e}\to\infty\) of them in the return prefix. Insert the same fixed small supported flow for time \(1/L_m\) on each. Uniform log derivative distortion gives \(C^1\) size \(O(1/L_m)\), while the telescoped flow is exactly time one along the selected gap orbit. The target normalized discrepancy stays bounded below, as in the anchored proof. This supplies the matching bound for a block; disjoint depths can still be taken along a subsequence for the existing two-limit construction.

**Disposition.** Height protection through \(\kappa(m-\ell)\) minus a diverging deficit is feasible; within a bounded deficit it erases the fixed return discrepancy. Height alone therefore leaves a parameter interval in which the critical itinerary still needs to be compared. Reopen on an actual mechanism to control that itinerary or a different regular-tip design. No new disproof; the existing candidate remains provisional. Solo hand argument; no computational witness search, independent verification or priority conclusion.
