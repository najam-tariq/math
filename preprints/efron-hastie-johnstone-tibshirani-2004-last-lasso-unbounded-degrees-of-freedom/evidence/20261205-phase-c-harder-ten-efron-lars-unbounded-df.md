# The last two-predictor Lasso fit can have arbitrarily large degrees of freedom

December 5, 2026 Pacific. Solo hand counterexample to the
[last-model approximation in Efron–Hastie–Johnstone–Tibshirani,
printed p. 426, §4](20261205-phase-c-harder-ten-efron-lars-last-model-admission.md).
The comparison is to the author's \(df(\widehat\mu_{\ell(k)})\doteq k\)
for the last Lasso model with exactly \(k\) nonzero predictors.
This example does not change the Lasso objective, use a
fixed penalty instead of the random knot, or use a
post-Lasso least-squares refit.

**Result.** There is a full-rank design of four centered
unit predictors and independent Gaussian errors for which
the last model with two nonzero predictors has covariance
degrees of freedom greater than 25,000. Indeed, for a
specified family of Gaussian means and positive noise
variances its degrees of freedom tends to \(+\infty\).
The lower bound holds on an open neighborhood of the
particular finite example. Simultaneous knot events have
probability zero in the actual Gaussian experiment.

## 1. The design and the definition at a random knot

Take an orthonormal basis \(e_1,e_2,e_3,e_4\) of the
orthogonal complement of \((1,1,1,1,1)\) in \(\mathbb R^5\).
Use columns
\[
 X_1=e_1,\quad X_2=e_2,\quad X_3=e_3,\qquad
 X_4=(3e_1+3e_2+e_3+\sqrt6\,e_4)/5 .
\tag{1}
\]
They are centered, have norm one, and are linearly
independent. Write \(t_i=X_i^{\mathsf T}y\) for the four
correlations. Let \(\beta(\lambda)\) be the unique minimizer of
\(\frac12\|y-X\beta\|^2+\lambda\|\beta\|_1\), \(\lambda\ge0\).
The factor \(1/2\) fixes the \(\lambda\) convention and has
no effect on the ordered fits. The original LARS–Lasso
sequence consists of its knots from large to small
\(\lambda\), hence its **last** two-predictor fit \(f(y)\)
is the **first** such knot when tracing the path backwards
from \(\lambda=0\).

The sign and support claims below use only the exact
optimality conditions. The residual correlations
\(X_i^{\mathsf T}(y-X\beta)\) equal
\(\lambda\operatorname{sign}\beta_i\) for
\(\beta_i\ne0\), and have absolute value at most \(\lambda\)
elsewhere. Strict convexity gives uniqueness.

For completeness, on any fixed support and sign cell
in \((t,\lambda)\)-space, use the coordinates
\(\beta_A\), inactive residual correlations \(r_{A^c}\)
and \(\lambda\). They are linear-affine coordinates because
\(t_A=G_{AA}\beta_A+\lambda s_A\),
\(t_{A^c}=G_{A^c,A}\beta_A+r_{A^c}\), and the principal
matrix \(G_{AA}\) of \(X^{\mathsf T}X\) is invertible.
Two distinct coordinate events (an active coefficient zero,
or an inactive residual correlation equal to \(\pm\lambda\))
are codimension two for \(\lambda>0\). Their projections
into \(t\)-space lie in a finite union of proper hyperplanes.
At zero penalty the generic least-squares solution has
full support. Thus for a nondegenerate Gaussian \(t\) all
knots are one change at a time and a model of every size
is attained. A convention on the measure-zero exception
cannot affect the covariance calculation. This is also
the generic regime covered by [Zou–Hastie–Tibshirani's
Lemma 7](https://pages.stat.wisc.edu/~wahba/stat860/pdf1/zou.hastie.tibshirani.lasso09.pdf#page=12).

## 2. Two exact paths near one mean

Let \(a=b=3/5,\ c=1/5,\ s=a+b+c=7/5\) and
\(r=1-a^2-b^2-c^2=6/25\). Define
\[
 \mu_0=3e_1+2e_2+e_3-\tfrac{2}{\sqrt6}e_4 .
\]
At this point the four correlations are
\((t_1,t_2,t_3,t_4)=(3,2,1,14/5)\). The following computations
apply throughout \(\|y-\mu_0\|<1/100\), except that we
need not decide ties on the switching plane itself.
Set
\[
 q=t_4-a t_1-b t_2-c t_3,\qquad
 \lambda_-=-q/(s+1),\qquad \lambda_+=-q/(s-1).
\]
At the central point \(q=-2/5,\lambda_-=1/6,\lambda_+=1\).
In the specified ball each \(t_i\) differs from its central
value by at most \(1/100\); hence \(q\) differs by at most
\((12/5)/100\), \(\lambda_-\) by at most \(1/100\) and
\(\lambda_+\) by at most \(6/100\).

For \(0\le\lambda<\lambda_-\), all four coefficients
are nonzero, with signs \((+,+,+,-)\) and
\[
 \beta_4=(q+(s+1)\lambda)/r,\qquad
 \beta_i=t_i-\lambda-a_i\beta_4\quad (i=1,2,3),
 \qquad(a_1,a_2,a_3)=(a,b,c).
\tag{2}
\]
The inequalities are strict on the interval: \(\beta_4<0\)
and \(t_i-\lambda>0\). At \(\lambda_-\) coefficient 4
becomes zero. Follow with active set \(\{1,2,3\}\);
there \(\beta_i=t_i-\lambda\) and the inactive fourth
correlation is \(q+s\lambda\). It is admissible for
\(\lambda_-\le\lambda\le\lambda_+\), meeting the lower
boundary \(-\lambda\) at \(\lambda_-\) and the upper
boundary \(+\lambda\) at \(\lambda_+\).

**Side \(t_3<\lambda_+\).** In this case column 3
leaves at \(t_3\) before column 4 can return. The first
two-predictor fit in the backwards path is at \(t_3\):
\[
 f_-(y)=(t_1-t_3)X_1+(t_2-t_3)X_2 .
\tag{3}
\]
No previous knot had size two: at \(\lambda_-\) the
first three coefficients were strictly positive.

**Side \(t_3>\lambda_+\).** Now column 4 first returns
with positive sign at \(\lambda_+\), while the other
three are still active. On the four-positive segment
the first formula in (2) instead has \(s-1\) in place
of \(s+1\), giving a growing positive \(\beta_4\).
Column 3 vanishes at
\[
 \lambda_c=\frac{r t_3+c(s-1)\lambda_+}{r+c(s-1)}
             \quad\text{strictly between }\lambda_+\ \text{and }t_3.
\]
This segment has \(\beta_1,\beta_2>0\) throughout:
\(\lambda\le1.06\) and
\(\beta_4\le(5/3)(t_3-\lambda_+)<0.12\).
Thus the support at \(\lambda_c\) is \(\{1,2,4\}\),
not size two. Set \(q'=t_4-a t_1-b t_2\).
Continuing on that support, the exact formulas are
\[
 \beta_4=\tfrac{25}{7}q'+\tfrac57\lambda,\qquad
 \beta_1=t_1-\lambda-a\beta_4,\qquad
 \beta_2=t_2-\lambda-b\beta_4 .
\tag{4}
\]
The fourth coefficient remains positive and grows.
The third residual correlation is \(t_3-c\beta_4\);
at \(\lambda_c\) it equals \(+\lambda_c\), and its
slope is \(-1/7\). Thus both inactive inequalities are
strict for all subsequent \(\lambda\) in this segment
(subtracting \(+\lambda\) gives negative slope,
adding \(+\lambda\) gives positive slope).
The second coefficient reaches zero first, at
\[
 \lambda_e=\tfrac7{10}t_2-\tfrac32q'.
\]
It equals \(17/10\) at \(\mu_0\), varies by at most
\(4/100\) in the ball, and is strictly later than
\(\lambda_c\). The first coefficient still exceeds it
by \(t_1-t_2>0\).
The first two-predictor fit in the backwards path is
therefore at \(\lambda_e\):
\[
 f_+(y)=(t_1-t_2)X_1+
          \big(\tfrac{25}{7}q'+\tfrac57\lambda_e\big)X_4 .
\tag{5}
\]
Equations (2)–(5) satisfy the optimality conditions on
each stated open segment and at their joining knots.
This verifies the entire portion of the path needed
to select the last two-predictor model; no later knot
in backwards order can change its selection.

## 3. Gaussian covariance across the switch

The switching plane is \(\langle g,y\rangle=0\), where
\[
 g=X_4-\tfrac35X_1-\tfrac35X_2+\tfrac15X_3
   =(2e_3+\sqrt6\,e_4)/5,\qquad \widehat g=g/\|g\|.
\]
Indeed \((s-1)(t_3-\lambda_+)=\langle g,y\rangle\).
At \(\mu_0\) it is zero. The two one-sided values
from (3) and (5) are
\[
 f_-^0=2X_1+X_2,\qquad f_+^0=X_1+\tfrac12X_4.
\]
Write \(J=f_+^0-f_-^0\). The switch has a nonzero
**normal** jump: \(g\perp X_1,X_2\) and
\(g^{\mathsf T}X_4=8/25\), so
\[
 J^{\mathsf T}\widehat g=\frac4{5\sqrt{10}}>0 .
\tag{6}
\]
This is needed: a merely tangential jump would not
give the following covariance divergence.

Take \(\mu_\sigma=\mu_0+\sigma\widehat g\) and
\(Y=\mu_\sigma+\sigma Z\), where \(Z\sim N(0,I_5)\).
The true mean \(\mu_\sigma\) is strictly off the
switch for every \(\sigma>0\); the data never require
a tie convention with positive probability. If the
response is centered before fitting, its intercept
component is irrelevant to \(X^{\mathsf T}Y\) and
to the centered fit \(f\). Adding a fitted intercept
to the prediction would add exactly one to its degrees
of freedom and does not alter the conclusion.
The prescribed covariance definition gives
\[
 \sigma\,df(f)=\mathbb E\big[f(\mu_\sigma+\sigma Z)
                                  ^{\mathsf T} Z\big].
\tag{7}
\]
Pointwise for almost all \(Z\), the integrand's fit
tends to \(f_+^0\) if \(Z^{\mathsf T}\widehat g>-1\)
and \(f_-^0\) otherwise. At every penalty the objective
comparison with zero gives \(\|f(y)-y\|\le\|y\|\),
so \(\|f(y)\|\le2\|y\|\) also at the selected knot.
This is a global integrable domination in (7).
Using the Gaussian truncated first moment therefore gives
\[
 \lim_{\sigma\downarrow0}\sigma\,df(f)
     =J^{\mathsf T}\widehat g\,\phi(1)
     =\frac4{5\sqrt{10}}\frac{e^{-1/2}}{\sqrt{2\pi}}>0 .
\tag{8}
\]
There is no use of a Stein differentiation identity
across the discontinuity.

## 4. One finite witness and robustness

One may take \(\sigma=10^{-6}\) with the stated
\(\mu_\sigma\). To bound (7) without a numerical
integration, the two affine fits (3) and (5) have
Lipschitz norm at most 13 as functions of \(y\).
For (3) the triangle inequality gives at most 4.
For (5) the two coefficient changes are at most
\(2\|y-\mu_0\|\) and \((75/7)\|y-\mu_0\|\);
use \(|q'-q'(\mu_0)|\le(11/5)\|y-\mu_0\|\) and the
\(4\|y-\mu_0\|\) bound for \(\lambda_e\).
So, on \(\|Y-\mu_0\|<1/100\), replacing the observed fit
by its one-sided value changes the expectation in (7)
in absolute value by at most
\[
 13\sigma\,\mathbb E[(\|Z\|+1)\|Z\|]
       \le 13\sigma(5+\sqrt 5) <100\sigma .
\]
On the complement \(\|Z\|>1000\) at this \(\sigma\).
We have \(\|\mu_0\|<4\), \(\|f_\pm^0\|<3\) and
\(\|f(Y)\|\le2\|Y\|\); the untruncated pointwise
absolute error before taking expectations is bounded
by \(12\|Z\|+2\sigma\|Z\|^2\).
The tail error is at most
\(12\cdot35/1000^3+2\sigma\cdot35/1000^2<10^{-6}\),
using the Gaussian fourth moment \(\mathbb E\|Z\|^4=35\).
The right side of (8) is greater than \(1/30\):
\(\sqrt{10}<4\), \(e^{-1/2}>1/2\), and \(\sqrt{2\pi}<3\).
Together these give \(\sigma\,df(f)>1/40\) at the finite
specified \(\sigma\), hence \(df(f)>25{,}000\).

At fixed positive \(\sigma\), the covariance is continuous
in the mean by Gaussian integration with the linear bound
on \(f\). It is also continuous at this full-rank design
under centered, normalized full-rank perturbations:
for almost every \(y\) the successive knot events have
strict comparisons with competing events, so they and
the final chosen knot fit vary continuously under small
design perturbations. The same global linear bound
allows dominated convergence. Thus, for example, the
inequality \(df(f)>10{,}000\) holds on an open neighborhood
of the example. Finally the positive homogeneity of the
entire path gives the same family at unit noise variance
by scaling the means by \(1/\sigma\). The gap is not a
choice of units, a tie rule, or a small discrepancy
in an approximation.
