# Kontsevich Conjecture 3.1 fails with a purely quintic potential

December 5, 2026. Solo hand counterexample to [the exact printed p. 12 prediction and 1,730-citation original](20261205-new-1001-kontsevich-airy-source.md). This uses the external variables as differential times and is distinct from Conjecture 3.2. In particular the witness uses no univalent or trivalent potential term.

Set \(s_2=u\ne0\) and every other \(s_j=0\); a concrete real choice is \(u=1\). Let \(p_j=\operatorname{tr}\Lambda^{-j}\). The hierarchy times are \(T_1=-p_1,T_3=-p_3/3,T_5=-p_5/5,\ldots\). By §3.3 the free energy \(F=\log Z\) comes from \(\log\mathbb E_\Lambda\exp(\mathrm i u\operatorname{tr}X^5/20)\). Odd Gaussian moments vanish. The term of external weight 5 (where \(T_j\) has weight \(j\)) is
\[
[F]_{5}=-\frac{u^2}{800}\,\mathbb E_\Lambda(\operatorname{tr}X^5)^2.
\]
There are no smaller weights; the next nonzero potential powers have external weight at least 10 by Gaussian scaling. By the original Theorem 1.3 and homogeneous scaling, the expectation in this formula is a homogeneous polynomial in the odd \(p_j\) of weight 5, hence a linear combination of \(p_1^5,p_1^2p_3,p_5\). To identify those three coefficients it suffices to set \(\Lambda=I_N\) at arbitrary \(N\): the monomials become the three distinct powers \(N^5,N^3,N\), respectively. This evaluation is for the homogeneous coefficient polynomial, not for the full asymptotic series at a finite value.

**Hand contraction at identity covariance.** Put \(P_k=\operatorname{tr} X^k\), \(P_0=N\), and \(M_k=\mathbb E P_k\) for the normalized Gaussian with \(\Lambda=I_N\). Rotating a trace until a fixed entry is first and pairing that entry by Wick's rule gives
\[
\mathbb E(P_r\prod_b P_b)=
\sum_{i=0}^{r-2}\mathbb E(P_iP_{r-2-i}\prod_b P_b)
+\sum_{b} b\,\mathbb E(P_{r+b-2}\prod_{c\ne b}P_c).
\]
The first sum splits the original cyclic trace; the second joins it to the selected *occurrence* of another trace and counts its \(b\) available entries. Equivalently use entrywise Gaussian integration by parts with covariance \(\mathbb E X_{ab}X_{cd}=\delta_{ad}\delta_{bc}\). Applying this identity by hand gives the following intermediate expressions (the entries in each row depend only on smaller total degree except reductions using \(P_1\) and \(P_2\)):

| Quantity | Value |
|---|---:|
| \(M_2,M_4,M_6,M_8\) | \(N^2,\;2N^3+N,\;5N^4+10N^2,\;14N^5+70N^3+21N\) |
| \(\mathbb E(P_1P_5)=5M_4\) | \(10N^3+5N\) |
| \(\mathbb E(P_2P_4)=(N^2+4)M_4\) | \(2N^5+9N^3+4N\) |
| \(\mathbb E(P_3P_5)=2N\mathbb E(P_1P_5)+5M_6\) | \(45N^4+60N^2\) |
| \(\mathbb E(P_1P_2P_5)=2\mathbb E(P_1P_5)+5\mathbb E(P_2P_4)\) | \(10N^5+65N^3+30N\) |

For the single moments, \(M_4=2NM_2+N\), \(M_6=2NM_4+2(3M_2)+(N^2+2)M_2\), and \(M_8=2NM_6+2(5M_4)+2(N^2+4)M_4+(6NM_2+3M_4)\). Finally
\[
\mathbb E P_5^2
=2N\mathbb E(P_3P_5)+2\mathbb E(P_1P_2P_5)+5M_8
=180N^5+600N^3+165N.
\]
At \(N=1\) the sum is \(945=9!!\), the scalar Gaussian tenth moment. Thus the relevant weight-5 polynomial in the external times is
\[
[F]_5=\frac{u^2}{800}(180T_1^5+1800T_1^2T_3+825T_5).
\]

**Necessary identity fails.** In \(F_{1111}+6F_{11}^2-4F_{13}\), the nonlinear term cannot contribute to weight one, since \(F_{11}\) starts at weight three. At weight one the two linear terms contribute \(+27u^2 T_1\) and \(-18u^2 T_1\), giving \(+9u^2T_1\ne0\). Higher external weights of \(F\) cannot affect this coefficient. In particular, at the explicit fixed potential \(s_2=1\) the formal series violates the hierarchy in its independent external times. Differentiating this residual in \(T_1\) gives a nonzero defect of the field equation itself.

**Second short coefficient check in a different slice.** With \(s_0=a,s_2=u\) and the other potential parameters zero, Gaussian tilting shifts by \(\mu=\mathrm i a\Lambda^{-1}\). In \(\mathbb E\operatorname{tr}(X+\mu)^5\), the three-\(\mu\) coefficient is the sum of five cyclic words each with consecutive and separated Gaussian factors. With \(x_i=\lambda_i^{-1}\), it is \(5(\mathrm i a)^3\sum_{i,j}(x_i^3+x_i^2x_j)2x_ix_j/(x_i+x_j)=10(\mathrm i a)^3p_1p_3\). This gives \([a^3u]F=p_1p_3/2\). The \(u=0\) free energy is \(-a^2p_1/2\), linear, so the same Hirota residual at \(T=0\) is \(-6a^3u\); no other potential monomials in \(a,u\) contribute to this weight. The principal witness above does not require this linear source.

Constructed and checked by hand in this native chat, with no independent verification. The original standard cubic-slice theorem is unaffected. See the [separate exact-claim and priority screen](20261205-new-1001-kontsevich-airy-prior-art.md).
