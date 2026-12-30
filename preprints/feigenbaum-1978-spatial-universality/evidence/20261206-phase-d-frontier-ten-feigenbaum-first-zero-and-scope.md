# First-new-zero cascades and the precritical slope condition

December 6, 2026 Pacific. Hand follow-up to the [finite parameter construction](20261206-phase-d-frontier-ten-feigenbaum-superstable-cascade.md). Both rational examples have cascades that obey the forward, first-new-zero rule from a sufficiently deep superstable seed. This closes the threshold recrossing issue. A fresh source check isolates a different issue: Feigenbaum's local analysis uses a nonzero derivative at an inverse image of the maximum. The stationary right inverse at our limiting maps cannot be removed while keeping the current quadratic contraction and exact return identity.

## No recrossing of the central threshold

Use the notation of the finite parameter proof: \(X\in[0,1]\), \(a\in[249/1000,1/4]\), \(\eta=1/16\), \(\epsilon=1-\sigma\), \(p=1/2\), \(b_n=-p\epsilon(-a)^{-n}\), and at a step with input \(v=v_n\), \(w=v-X\), \(m=v(0)\),
\[
Y=\sigma(1-v(a^2X)/a)+b_n,\quad
K=\sqrt{v(Y^2)},\qquad v_+(X)=(1-K)/a.
\]
On each controlled interval the earlier spatial cone gives \(0\le w\le m\), \(-3m/10\le w'\le0\), and \(\epsilon\le m/6\), \(|b_n|\le m/3\). The growth \(m_+>11m\) holds for \(\epsilon>0\), and the zero-parameter solution is \(v(X)=X\). The formulas are differentiable in \(\epsilon\) on these intervals, including a one-sided derivative at the endpoints: the square-root arguments remain strictly positive in the recurrence (\(K\ge Y\ge37/80\)). No derivative of the physical map at its stationary point is required in this recurrence.

First propagate the spatial second derivative bound \(\|v_n''\|_\infty\le m_n/10\) whenever \(m_n\le\eta\) on the controlled interval. It is exact at \(n=1\). If the output is still controlled then the input has \(m\le\eta/11\), hence \(Y\ge7/10\) by the previous estimates. Put \(L=Y/K=(1+w(Y^2)/Y^2)^{-1/2}\). The spatial derivative is \(v_+'=\sigma v'(a^2X)v'(Y^2)L\), and \(|Y'|\le a\). Differentiating bounds its second derivative by
\[
\|v_+''\|_\infty\le (a^2+2a)\|v''\|_\infty+
a\bigl(\|w'\|_\infty/(7/10)+m/(7/10)^3\bigr)
<\tfrac{11}{10}m\le m_+/10 .
\]
The bounds also hold at \(\epsilon=0\).

For the parameter derivative \(k=\partial_\epsilon v\), \(d=k(0)\), propagate the cone
\[
d\ge6,\qquad \|k'\|_\infty\le2d/5,\qquad |\partial_\epsilon b_n|\le d/3 .
\tag{A}
\]
At \(n=1\), \(k=(1+p)/a-X\), so all three conditions hold. Let \(E=-\partial_\epsilon Y=1-v(a^2X)/a+\sigma k(a^2X)/a-\partial_\epsilon b_n\). The old cone bounds \(k\) between \(3d/5\) and \(7d/5\). Since \(v(a^2X)\le1/8,\ \sigma\ge79/80,\ a\ge249/1000\), and \(a\le1/4\),
\[
0<E<19d/4\quad (0\le X\le1),\qquad E(0)>18d/5.
\]
For the lower bound for all \(X\), use \(k(a^2X)\ge(39/40)d\) and \(1-v(a^2X)/a\ge0\). For the upper bound use \(k(a^2X)\le(41/40)d,\ 1\le d/6\). The parameter derivative of the new central value is
\[
a\,\partial_\epsilon m_+
= L(0)v'(Y(0)^2)E(0)- k(Y(0)^2)/(2K(0)).
\]
Using \(Y(0)\ge57/80\) and \(m\le\eta\), we have \(L(0)\ge1-m/(2Y(0)^2)>15/16\), \(v'(Y(0)^2)\ge157/160>49/50\), and \(K(0)\ge57/80\). Thus \(\partial_\epsilon m_+>9d\); the rational check is
\[
4\left[\frac{15}{16}\frac{49}{50}\frac{18}{5}
-\frac{7}{5}\frac{40}{57}\right]>9.
\tag{B}
\]
This estimate concerns every output produced from the controlled input, even when the output central value exceeds the threshold.

To propagate (A) to an output still below threshold, \(m\le\eta/11,\ Y\ge7/10\) as above. Differentiate the spatial product for \(v_+'\) in \(\epsilon\), with all four undifferentiated factors of modulus at most 1. The factor derivatives from \(v'(a^2 X)\) and \(v'(Y^2)\) are bounded in total by \(4d/5+2(m/10)(19d/4)\). For the last factor,
\[
\partial_\epsilon L
=\frac{\partial_\epsilon Y}{K}
 \left(-\frac{Y^2v'(Y^2)\partial_\epsilon Y}{K^3}\right)
-\frac{Y k(Y^2)}{2K^3}.
\]
The combined first two terms are bounded by \((19d/4)m[(10/7)^2+3/10]/(7/10)\): use \(1-Y^2v'(Y^2)/K^2\) between 0 and \(m/K^2+3m/10\). The last term has modulus at most \((7d/5)/(2(7/10)^2)\). Including \(\partial_\epsilon\sigma=-1\), the sum is less than \(3d\) already using \(m\le1/176\). Consequently \(\|k_+'\|_\infty<3d<(2/5)\partial_\epsilon m_+\). The other two conditions in (A) follow from (B) and \(\partial_\epsilon b_{n+1}=\partial_\epsilon b_n/s\). This proves the induction. In particular every \(m_{n+1}\) is strictly increasing throughout \([0,\epsilon_n]\), not just before its first threshold.

## The forward first root after a deep seed

Let \(Q_j(\epsilon)\) be the zero of \(H_j(x)=\sigma F(x)+b_j\) on \([0,1]\). Uniformly for \(\epsilon\le\epsilon_{j-1}\) (also when \(j\) is replaced by \(j+1\) on the same interval), \(Q_j\to q\) since \(|b_j|\le p\,\epsilon_1/(a^j11^{j-2})\to0\). Choose all depths here beyond a fixed sufficiently large bound so the \(81/100,85/100\) bounds on \(Q_j\) and the \(1/100\) bound on \(|b_j|\) hold.

For \(\epsilon\in[\bar\epsilon_n,\epsilon_n]\), \(m_{n+1}\ge7/10\) by the monotonicity just proved. Even without the representation (2) at depth \(n+1\), its critical value is exactly
\[
R_{n+1}(0)=s^{-1}H_n(1-a m_{n+1}).
\]
This follows by evaluating the actual composition \(s^{-1}R_n^2(0)\) at the controlled depth \(n\), and using the definition of \(m_{n+1}\). Now \(1-am_{n+1}\le T(\sqrt{7/10})<q\). The final strict inequality follows from \(q^2<7/10\) and decrease of \(T\). Hence for large \(n\) the argument is below \(Q_n\) and \(R_{n+1}(0)<0\) on that whole parameter interval. All period-\(2^{n+1}\) roots in \([0,\epsilon_n]\) are therefore in \((\epsilon_{n+1},\bar\epsilon_n)\). Take the **largest** \(\epsilon\) among them as \(e_{n+1}\). It exists by the previous sign change and compactness; all these roots have the same correct itinerary by the earlier range proof.

We next rule out any new period-\(2^{n+2}\) root in \([\epsilon_{n+1},e_{n+1})\). There \(m=m_{n+1}\in[\eta,7/10]\). If \(x=\sqrt m<Q_{n+1}\), the [strict comparison (8)](20261206-phase-d-frontier-ten-feigenbaum-superstable-cascade.md#narrow-the-possible-interference-with-the-first-new-zero-convention) applies: with \(z=R_{n+1}(0)=H_{n+1}(x)\), it gives \(v_{n+1}(z^2)\le m+z^2<Q_{n+1}^2\), hence \(R_{n+1}(z)>0\). If \(x>Q_{n+1}\), \(z<0\). The bound \(|H'_{n+1}|<5\) on the intervening right branch and \(\sqrt{7/10}<84/100\) give \(|z|<3/20\). Then \(v_{n+1}(z^2)\le7/10+(3/20)^2<1\), so the return representation applies and its argument has square at least \(m>Q_{n+1}^2\), giving \(R_{n+1}(z)<0\). If \(x=Q_{n+1}\) this is an old-period zero, not a new one. This covers both signs, so no assumption of uniqueness of the old root is needed.

The largest remaining new root below \(e_{n+1}\) is \(e_{n+2}\) in \((\epsilon_{n+2},\bar\epsilon_{n+1})\) by the preceding construction. After conversion to \(\lambda\), this is precisely the first new zero **above** the preceding parameter. Thus, once seeded by a sufficiently deep superstable cycle, the proved tail follows Appendix B's ordering. It retains (7), the first-return spatial rate, since every chosen root is in the previous controlled interval. This establishes the forward rule on the whole infinite tail; it does not identify the choices a numerical procedure makes starting from the original period-one seed.

## Why the remaining scope issue matters

Source correction: [Feigenbaum, 1978, printed p. 31](https://sites.math.rutgers.edu/~zeilberg/Bio21/MF78.pdf#page=8) explicitly uses a nonvanishing derivative at the two inverse images of the maximum to keep their order of contact in the second iterate equal to \(z\). It is not separately listed in Appendix A, but it is an intended property of the analysis and cannot be ignored merely because our shapes meet the four printed conditions. At the accumulation map the right inverse of the maximum is \(q\), with \(F'(q)=0\). In fact
\[
1-F^2(q+h)=F(q+h)^2/a=o(h^2),
\]
where the inner image lies in the exact quadratic tip. Thus the second-iterate maximum at \(q\) is not of order two. At the finite parameters the right inverse moves off \(q\); that does not repair the missing nonvanishing property at the limit. The published low-regularity scope and the analytically regular case therefore must remain distinguished.

There is a short rigidity check against patching the same model while keeping \(T(x)=1-a x^2\) and \(F(Tx)=-aF(x)\). Differentiating at \(T(q)=q\) gives \((T'(q)+a)F'(q)=0\). Here \(|T'(q)|=2a q>a\), so any \(C^1\) realization of those exact identities has \(F'(q)=0\). Even allowing a freely tuned quadratic \(T(x)=1-Bx^2\) with \(T'(q)=-a\) would not repair it if the tip of \(F\) is kept exactly parabolic. For this check assume \(T\) contracts \([0,1]\) as in the model. Choose \(a<b<\sqrt a\) and a small complex disk around \(q\) where \(|T(q+y)-q|\le b|y|\). The increments of \((T^k(x)-q)/(-a)^k\) are bounded there by a constant times \((b^2/a)^k|x-q|^2\). Their sum gives an analytic coordinate \(h\) on the disk, with \(h(q)=0,\ h'(q)=1,\ h(Tx)=-a h(x)\). Extend it to neighborhoods of \([0,1]\) by iterating \(T\) into the disk and rescaling; the extensions agree. For real \(x\ne q\), strict monotonicity prevents an iterate from equaling \(q\). If \(F'(q)\ne0\), the ratio \(F(x)/h(x)\) is \(T\)-invariant and tends to \(F'(q)\), so \(F=F'(q)h\) is analytic on \([0,1]\). But \(F(Tx)=-aF(x)\) with exact parabolic \(F(x)\) near \(0\) makes \(F\) exactly affine near \(1\) because \(T(x)=1-Bx^2\). Analyticity would force it to be affine on the whole interval, a contradiction. Thus repairing this scope issue requires changing the transition or the exact local model, not just tuning the parameter or patching the stationary point.

**Disposition.** The first-new-zero tail and incompatible rates are proved by hand. Keep the disproof candidate provisional under the intended-scope rule because of the stationary inverse at the limit. Reopen with a genuinely quadratic, first-new-zero construction whose two inverse-image slopes stay nonzero at the limit, or with separate source evidence that the original assertion expressly includes stationary preimages despite the analysis on p. 31. No independent proof check, world priority or tally credit.
