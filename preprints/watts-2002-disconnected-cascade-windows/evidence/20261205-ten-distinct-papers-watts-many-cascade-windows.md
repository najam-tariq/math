# Arbitrarily many cascade windows in Watts's Poisson random graph

December 5, 2026. Construction and pen-and-paper proof by the main research chat. Target: [Watts (2002), p. 5768 after Eq. (5)](20261205-ten-distinct-papers-watts-window-admission.md), the prediction of two positive transition points or none when the mean degree varies. An explicit fixed, smooth threshold density gives exactly four simple transition points. More generally, for each integer \(r\ge1\) there is a smooth threshold density, positive throughout \((0,1)\), giving exactly \(r\) disjoint cascade windows. All examples use the same ordinary one-layer \(G(n,z/n)\) model as the paper, a threshold law independent of the graph, \(n\), and \(z\), and a single uniformly random initiating vertex. No simulation or computational witness search is used.

## The criterion for a fixed threshold law

The limiting degree law for each fixed \(z>0\) is Poisson with mean \(z\). Divide Watts's Eq. (5) by \(z\), shift the Poisson index by two, and let \(Y_z\) be Poisson with mean \(z\):
\[
R_f(z):=\frac1z\sum_{k\ge2} k(k-1)p_k(z)\rho_k
=z\sum_{j\ge0}\rho_{j+2}e^{-z}\frac{z^j}{j!}
=z\,\mathbb E[\rho_{Y_z+2}],\qquad
\rho_k=\Pr_f(\phi\le1/k).
\]
The positive transition equation is \(R_f(z)=1\). Its strict supercritical set is \(R_f(z)>1\). For any integer \(K\ge2\), a smooth probability bump supported in \((1/(K+1),1/K)\) gives \(\rho_k={\bf1}_{k\le K}\) for positive degrees. Write \(B_K(z)=\Pr(Y_z\le K-2)\). A fixed mixture with positive weights \(w_i\) summing to one on these bumps therefore gives
\[
R(z)=z\sum_{i=1}^{r}w_i B_{K_i}(z),\qquad 2\le K_1<\cdots<K_r.
\]
In particular the \(\rho_k\) remain nonincreasing. Being inside the disjoint open threshold bands makes every integer cutoff strict; ties at fractional thresholds play no role.

## Five strict inequalities give four transition points

Put weight \(99/100\) on \(K=8\) and \(1/100\) on \(K=1000\). Optional full support, used in the concrete example below: give weight \(1-\beta\) to this mixture and weight \(\beta=1/100000\) to the density \(3\phi^2\) on \([0,1]\). That density contributes \(\rho_k=1/k^3\), so the final \(R_f(z)\) differs from \(R(z)\) by at most \(\beta z\). Both densities are fixed while \(z\) varies.

| Mean degree \(z\) | Hand check for \(R(z)\) before adding the background |
| --- | --- |
| \(1/2\) | \(R(z)\le z=1/2\), since the terms in the average are probabilities. |
| \(2\) | Markov gives \(\Pr(Y_2\ge7)\le2/7\), so \(R(2)\ge(99/100)\,2(1-2/7)=99/70>1\). |
| \(20\) | Markov applied to \(2^{-Y_{20}}\) gives \(B_8(20)\le 2^6 e^{-10}<1/64\), using \(e^{10}>2^{12}\), which follows from \(e>5/2\) and \((5/2)^5>2^6\). The other tail probability is at most one, so \(R(20)<20(1/64+1/100)=41/80<1\). |
| \(200\) | \(\Pr(Y_{200}\ge999)\le200/999\), so \(R(200)\ge(1/100)\,200(1-200/999)=1598/999>1\). |
| \(4000\) | Both lower tails are at most \(2^{998}e^{-2000}<2^{-1002}\), using \(e>2\); hence \(R(4000)<2^{-990}<1/2\). |

The change \(\beta z\) is at most \(1/25\) even at the largest test point; at all five points the signs persist for \(R_f-1\). By continuity the equation has at least four distinct positive roots. In particular there are cascade parameters near 2 and 200 separated by a non-cascade interval around 20. This is not a double root at a tangency or a change of the threshold law during the degree sweep.

## Exact number of windows, with no fixed upper bound

**Upper bound for \(r\) bands.** The positive roots are the zeros of \(e^z(R_f(z)-1)\), whose constant coefficient is \(-1\). For \(n\ge1\), its coefficient of \(z^n\) is \(1/n!\) times
\[
 n(1-\beta)\sum_{i:K_i\ge n+1}w_i+\frac{\beta n}{(n+1)^3}-1.
\]
Without a background take \(\beta=0\). With a background choose \(\beta>0\) so small that \((1-\beta)\min_i w_i>\beta\); the displayed concrete two-band example satisfies this. On each of the \(r\) integer plateaus where the sum is positive and constant, the expression is strictly increasing in \(n\): on \(x\ge1\) the absolute derivative of \(x/(x+1)^3\) is at most one, whereas the positive linear slope exceeds \(\beta\). After the last plateau the expression is negative, since \(\beta n/(n+1)^3<1\). There are at most \(r\) positive sign blocks after deleting zero coefficients, hence at most \(2r\) sign changes.

For completeness, the following elementary extension of Descartes' argument applies to the entire real power series here. A series whose nonzero coefficients have one sign has no positive root. Otherwise let \(j\) be the last index of the first sign block. If \(F(z)=\sum a_nz^n\), the coefficients of \(z^{j+1}(z^{-j}F(z))'\) are \((n-j)a_n\). This deletes the \(j\)-th coefficient, reverses the signs of the earlier ones and leaves the later signs unchanged, so it removes one sign change. Multiplication by powers of \(z\) is nonvanishing on the positive axis. Rolle's theorem, with multiplicity, then gives by induction that the number of positive zeros of \(F\) is at most its number of sign changes. The same argument applied to any finite collection of roots precludes an infinite collection. Thus there are at most \(2r\) positive roots, counting multiplicity. In the two-band example the four witnessed crossings are all the roots and all are simple.

**Attainment for every \(r\).** One band at \(K=8\) alone has tests with signs \(-,+,-\) at \(1/2,2\), and a sufficiently large final \(z\), because \(zB_8(z)\to0\). Suppose an \(r\)-band example (without a background) has \(2r+1\) strictly alternating sign tests, ending in a negative one. Give its entire density weight \(1-\epsilon\) and reserve weight \(\epsilon>0\) for an added bump at a higher \(K\). The difference at each previous test is at most \(\epsilon z\), uniformly in the added \(K\), so take \(\epsilon\) small enough to retain all signs and to put \(b=2/\epsilon\) beyond the last test. Choose the new \(K\) larger than the old ones and with \(K-1>4b\). Its contribution at \(b\) alone exceeds \(2(1-b/(K-1))>3/2\) by Markov; this gives a new positive test. Farther to the right the new finite mixture tends to zero again, giving a negative test. Induction gives \(2r\) distinct crossings for an \(r\)-band density. At the end, add a sufficiently small background \(\beta\) as above, preserving all \(2r+1\) signs and the coefficient upper bound. The result is a \(C^\infty\) density positive at every interior threshold and has exactly \(2r\) simple crossings, hence exactly \(r\) bounded open intervals of \(R_f>1\).

## The signs describe the actual single-seed random graph regimes

The equation counterexample itself does not require any result about finite-\(n\) dynamics. The interpretation in the original model can nevertheless be checked directly using [Lelarge, *Diffusion and cascading behavior in random networks*, Theorem 11, Eq. (7)](https://arxiv.org/pdf/1012.2062#page=22), published as [DOI 10.1016/j.geb.2012.03.009](https://doi.org/10.1016/j.geb.2012.03.009). In his convention the activation number is required to exceed the integer threshold \(K(d)\). For a positive degree \(d\) take \(K(d)=\lceil d\phi\rceil-1\), so \(\Pr(K(d)=0)=\rho_d\). The degree-zero convention does not affect propagation. Take his bond retention parameter equal to one; thresholds are independent conditional on degrees because the fractional thresholds are independent. His degree conditions hold for each fixed Poisson mean in \(G(n,z/n)\), by conditioning on the degrees as discussed after Conditions 1 and 2 of his paper. Thus if \(R_f(z)>1\) a positive fraction of vertices are pivotal with high probability, and starting from a uniform vertex gives a macroscopic cascade with probability bounded away from zero. If \(R_f(z)<1\) the same single-seed cascade is \(o_p(n)\). This confirms that the open supercritical intervals in the construction are physically different regimes of the mathematical model; no assertion at the critical points themselves is needed. The related vulnerable-cluster criterion is fully respected.

[Published source and citation receipt](20261205-ten-distinct-papers-watts-window-admission.md) · [Separate scope, prior-art and hand audit](20261205-ten-distinct-papers-watts-window-prior-art.md).
