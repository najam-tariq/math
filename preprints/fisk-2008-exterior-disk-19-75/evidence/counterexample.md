# Fisk Conjecture 19.75: a zero strictly outside the unit disks

Take the three strictly increasing positive coefficients \((a_1,a_2,a_3)=(18,36,145)\) and put \(t=\sqrt{5/6}\), \(w=-1/3+it\). Then \(|w|^2=17/18\). The point
\[
 (x,y)=(1/\bar w,1/w)=\left(\frac{-6+18it}{17},\frac{-6-18it}{17}\right)
\]
has **both** squared moduli equal to \(18/17\), so it is outside the closed unit region in [Fisk's Conjecture 19.75](https://arxiv.org/pdf/math/0612833v2#page=599).

Set \(A(z)=18+36z+145z^2\) and \(S(z)=1+z+z^2\). The bivariate polynomial in the conjecture is
\[
 \sum_{i,j=1}^{3}(a_i+a_j)x^iy^j
 =xy\big(A(x)S(y)+S(x)A(y)\big).
\]
If the exponents are indexed from zero instead, only the nonzero factor \(xy\) is omitted. Define the reversed polynomials \(B(z)=z^2 A(1/z)=145+36z+18z^2\) and \(T(z)=z^2 S(1/z)=1+z+z^2\). Multiplying \(A(x)S(y)+S(x)A(y)\) at the displayed point by the nonzero number \(|w|^4\) gives
\[
B(\bar w)T(w)+T(\bar w)B(w)=2\operatorname{Re}\big(B(w)\overline{T(w)}\big).
\]
The two values are \(B(w)=120+24it\) and \(T(w)=-1/18+it/3\), so this real part is \(-120/18+8t^2=0\). Thus Fisk's polynomial vanishes at \((x,y)\) despite both coordinates being strictly outside the unit disk. This does not rely on a boundary zero or on the distinction between the full complement of a closed polydisk and the smaller region with both coordinates exterior.

**Discovery and checks.** Constructed here by hand. Reversing the two variables makes the desired zero equivalent to a real part being zero; taking \(\Re w=-1/3\) and \((\Im w)^2=5/6\) makes \(\Re T(w)\) negative. The remaining equation for the largest coefficient is linear and gives 145 with the first two coefficients fixed at 18 and 36. [Original statement, citations and prior art](source-and-prior-art.md). The accompanying Lean file independently checks the displayed polynomial identity and witness.
