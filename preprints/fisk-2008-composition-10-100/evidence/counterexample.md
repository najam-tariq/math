# Fisk's composition conjecture fails at the second coefficient

**Result.** A cubic input in four variables and three univariate substitutions disprove part 1 of Fisk's [Conjecture 10.100](https://arxiv.org/pdf/math/0612833v2#page=365). The same computation disproves the conjunction of parts 1 and 2. This is one campaign result. The [source and prior-art record](source-and-prior-art.md) gives the exact scope and eligibility; the [Lean receipt](lean-verification.json) records a check of the integer-coefficient example below.

Put
\[
f(x,u,v,w)=(10x+200+10u+v+w)(10x+u+10v+w)(10x+u+v+10w),
\qquad (g_1,g_2,g_3)=((1+y)^2,1+y,1+y).
\]
This uses \(d=1\), \(e=3\). To check Fisk's actual hypotheses, leave any one coordinate of \(f\) free and fix all three others at arbitrary real numbers. Each factor becomes a real affine linear polynomial of positive slope in that free coordinate. Its root is real; thus every required specialization of the product has all real roots. The degree-three homogeneous part is a product of three linear forms whose coefficients of all four variables are strictly positive, so **every** monomial of degree three has positive coefficient. This is Fisk's Definition 10.10 for \(f\in\mathcal P_4\), hence also \(f\in\widehat{\mathcal P}_4\). Each \(g_j\) has all positive coefficients and only the negative real root \(-1\), so each is in \(\mathcal P_{\rm pos}\subseteq\widehat{\mathcal P}_{\rm pos}\).

Write \(t=10x+12\). The composed polynomial is
\[
F=(t+200+22y+10y^2)(t+13y+y^2)^2.
\]
The coefficients of \(y^0,y^1,y^2\) in the square are \(t^2,26t,169+2t\). Consequently
\[
[y^2]F=10t^2+22\cdot26t+(t+200)(169+2t)=12t^2+1141t+33800.
\]
Its discriminant in \(t\) is \(1141^2-48\cdot33800=-320519\). Since \(t\) is a real affine change of \(x\) with nonzero slope, the coefficient is a genuine quadratic in \(x\) with two nonreal roots. Nor can it be a nonzero polynomial limit of real-rooted polynomials, by Hurwitz's theorem in the upper half-plane. Thus it lies outside \(\overline{\mathcal P}_1\), negating part 1 as printed.

**Smaller version in the stated analytic closure.** Use the same \(g_j\) and \(f_0=(x+7+u)(x+v)(x+w)\). To verify membership in \(\widehat{\mathcal P}_4\), add \(\epsilon>0\) times the sum of that factor's two missing variables to each of its linear factors. Each resulting factor has strictly positive slope in all four variables; the resulting polynomial is in \(\mathcal P_4\) by the same two checks, and it tends to \(f_0\) uniformly on compact sets. With \(s=x+1\) the composition is \((s+7+2y+y^2)(s+y)^2\), giving the coefficient \(s^2+5s+7=x^2+7x+13\). Its discriminant is \(-3\). This is a second witness for the same result, outside the tally as a separate item.

The construction was made by hand in the main research chat. A large constant in the factor receiving the quadratic substitution raises the constant term of the selected coefficient enough to destroy real-rootedness, while leaving each required real specialization real-rooted. The small version motivated the integer example that also passes the stricter \(\mathcal P_4\) input conditions. Lean was used after fixing that example, solely to verify it.
