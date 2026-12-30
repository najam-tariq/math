# Autonomous strange nonchaos on a positive-measure set of smooth flows

December 5, 2026 Pacific. Solo pen-and-paper construction for the explicit
parameter-measure conjecture in Grebogi–Ott–Pelikan–Yorke, *Physica D* 13
(1984), printed p. 261. The definitions to be checked are on pp. 262–263.
See the separate source and scope audit. No computational witness search was
used.

**Claim.** There is a \(C^\infty\) family of complete autonomous vector
fields on \(\mathbb T^4\times\mathbb R\), indexed by an open set in
\(\mathbb R^4\), with these properties on a set of positive four-dimensional
Lebesgue measure:

1. A compact invariant set is the full forward limit set of every point in
   an open neighborhood.
2. The set is not a finite set, piecewise differentiable surface, or bounded
   volume. In local flow coordinates it is a continuous hypersurface graph
   with no locally Lipschitz open patch.
3. For Lebesgue almost every point in the basin the largest Lyapunov
   exponent exists and is zero. The physical invariant measure has full
   support on the attracting set and is weakly mixing in physical time.
   Consequently there is no measurable quasiperiodic factor, even a
   one-frequency factor, on the physical measure.

The four parameters vary the rotation of the first phase, the projective
anisotropy, the twist, and the amplitude of the variable return time. A
single auxiliary rotation and a single scalar response law are fixed for
the whole family. The assertion is about Lebesgue measure in that family.

## 1. A return map with physical contraction and minimal geometry

Use \(\mathbb T=\mathbb R/\mathbb Z\). Let \(p=(\alpha,a,\tau)\) and
\[
 F_p(\theta,x)=(\theta+\alpha,\ f_a(x)+\sin(2\pi\theta)+\tau),\qquad
 f_a(x)=\pi^{-1}\arctan(a^2\tan(\pi x))\pmod 1 .
\]
The angular formula has its smooth projective continuation across the
arctangent chart boundary. Specifically, represent the line \(x\) by
\((\cos\pi x,\sin\pi x)\), and use the determinant-one matrix
\[
 M_p(\theta)=
 \operatorname{Rot}\big(\pi(\sin(2\pi\theta)+\tau)\big)
       \operatorname{diag}(a^{-1},a).
\]
This verifies the formula directly, independently of angle conventions.

Fix \(\nu=2\) and \(\sigma>0\) small enough that the union of the
intervals \(\|n\alpha\|<\sigma |n|^{-\nu}\), \(n\ge1\), has length less
than \(1/2\) in \((0,1)\). The interval bound follows by summing
\(2\sigma n^{-2}\). Use [Jäger, Corollary 1.2, equation (1.1)](https://arxiv.org/html/1102.4443)
([journal version](https://www.cambridge.org/core/journals/ergodic-theory-and-dynamical-systems/article/abs/strange-nonchaotic-attractors-in-quasiperiodically-forced-circle-maps-diophantine-forcing/C693FD466A372FBC45A8C012B40E5A11)).
His condition on the derivative of the forcing holds for the displayed sine:
two distinct points having the same derivative have opposite phases; if
their sine values agree modulo one, twice either sine is integral. This
gives finitely many exceptional levels, as do the critical points. For
every \(\alpha\) in the above positive-measure Diophantine set and every
\(a\) in a fixed interval \((A,A+1)\) with \(A\) sufficiently large,
a positive-measure set of \(\tau\in(0,1)\) gives minimal \(F_p\) and
positive top matrix exponent \(L_p\). The exponent conclusion follows also
from Jäger's attracting graph: the projective derivative at a line with
unit vector \(v\) is \(\|Mv\|^{-2}\), so the negative fiber exponent gives
a positive vector exponent.

Write \(P\) for the set of these minimal and positive-exponent parameters,
restricted to the chosen Diophantine set. It is Borel. Minimality of a
homeomorphism of a compact space can be expressed by requiring that for each
set in a countable open basis, finitely many forward preimages cover the
space. The top exponent is the infimum, over \(n\ge1\), of the continuous
functions \(n^{-1}\int_{\mathbb T}\log\|M_p^{(n)}(\theta)\|\,d\theta\)
by subadditivity. Fubini gives \(|P|>0\).

For \(p\in P\), the two Oseledets lines of \(M_p\) have exponents
\(L_p,-L_p\). For almost every starting \(\theta\), every fiber line except
the stable line approaches the orbit of the unstable line at rate at least
\(\exp(-2L_p n+o(n))\). Decompose a representative vector in the two
Oseledets directions at the initial point: the ratio of the norm of its
stable part to that of its nonzero unstable part has this rate, which bounds
the angle to the unstable line. At each such starting line the derivative
product in the fiber has exponent \(-2L_p\), by
\(\partial_x f^{(n)}=\|M_p^{(n)}(\theta)v\|^{-2}\). Thus almost every
starting point in \(\mathbb T^2\) has the physical distribution of the
unstable-line graph, which is measurably isomorphic to the rotation by
\(\alpha\). For example, apply Birkhoff to a countable dense set of
continuous test functions on the graph; the exponentially approaching
orbits have the same empirical limits.

## 2. Make the compact attracting set geometrically strange

Over \(F_p\), add a real response \(u\mapsto \rho u+h(z)\), with
\(z=(\theta,x)\), a smooth real \(h\), and \(0<\rho<1\). The unique
continuous invariant graph over the full two-torus is
\[
 \psi_p(z)=\sum_{k\ge1}\rho^{k-1}h(F_p^{-k}z).
\]
The series converges uniformly, and the distance in \(u\) from this graph
at the current base point contracts exactly by \(\rho\). This graph is
different from the merely measurable angular Oseledets graph in §1.

For each \(p\in P\) choose rational \(e^{-2L_p}<\rho<1\). At a good
\(\theta\), choose distinct \(z,z'\) at that same phase with neither
line stable. For a smooth \(h\), subtraction in the invariance equation
gives
\[
 \rho^{-n}(\psi_p(F_p^n z)-\psi_p(F_p^n z'))
   \longrightarrow \sum_{j\in\mathbb Z}\rho^{-j-1}
          \big(h(F_p^jz)-h(F_p^jz')\big).
\]
The negative tail is bounded by a geometric series; the positive tail
converges by §1. Choose \(h(\theta,x)=b(\theta)w(x)\), with \(w\) one
of \(\sin(2\pi x),\cos(2\pi x)\) separating the pair, and with
\(0\le b\le1\). Beyond \(|j|>J\), the two tail bounds can be made
less than a quarter of the absolute \(j=0\) summand with \(b=1\),
uniformly in \(b\): the points in each difference have the same phase,
so the positive-tail bound uses only the Lipschitz constant of \(w\).
Then select a bump \(b\) with \(b(\theta)>1/2\) and supported away
from the finite set \(\theta+j\alpha\), \(0<|j|\le J\). The limit is
nonzero. A Lipschitz bound for \(\psi_p\) would make the left side tend
to zero. This proves failure of Lipschitz regularity.

Only countably many choices are needed: take rational \(\rho\), the two
choices of \(w\), and a fixed countable library of smooth unit-height
bumps with rational centers and support radii. For a fixed choice, the
graph is continuous in \(p\) in the sup norm, by uniform convergence
and continuous dependence of every finite iterate. Failure of a
Lipschitz bound is Borel, measured by unbounded ratios on a fixed dense
countable set of pairs. The union covers \(P\). Fix one \((\rho,h)\)
whose Borel set \(P_1\) of such parameters has positive measure. At
each \(p\in P_1\), the locally Lipschitz locus is open and invariant in
both directions under \(F_p\), by its smooth invertibility and the
graph equation. Minimality makes the locus empty or the entire torus;
compactness would make the latter globally Lipschitz. It is empty.

## 3. Choose a fixed second rotation without losing minimality

For a compact minimal system \(F\), there are at most countably many
circle-rotation numbers \(\beta\) for which \(F\times R_\beta\) is not
minimal. To see this, take a nonempty minimal closed subset \(D\) of
the product and translate it in the circle direction. Translates
that intersect coincide, since they are minimal sets. The
stabilizer \(H\le\mathbb T\) is closed. Each fiber of \(D\) over
the first system is a single coset of \(H\): it is nonempty by
minimality of \(F\), and if two members differ by \(\delta\), the
translate by \(\delta\) intersects \(D\). If \(D\) is proper, \(H\)
is a finite cyclic group of some order \(m\ge1\). Applying the
degree-\(m\) character to each coset gives a continuous function
from the first system to the unit circle (closed graph by
compactness), with eigenvalue \(e^{2\pi i m\beta}\). There are at
most countably many such eigenvalues: in \(L^2\) of any invariant
probability on the compact metrizable system, distinct eigenvalues
give orthogonal unit vectors. Each eigenvalue produces only finitely
many \(\beta\) for a fixed \(m\).

Take a nonatomic probability supported on a Cantor set of irrational
\(\beta\) whose continued fraction denominators satisfy
\(q_{j+1}>\exp(q_j^2)\), with one sufficiently large fixed initial
denominator \(q_1\). For instance, at stage \(j\) choose independently
and fairly one of the two partial quotients
\(\lceil\exp(q_j^2)\rceil\) and \(\lceil\exp(q_j^2)\rceil+1\);
the resulting irrationals are all distinct for distinct choices.
Product minimality is Borel by the same countable open-cover test.
The countability result for each \(p\in P_1\) and Fubini now allow
one fixed \(\beta\) for which a positive three-dimensional measure
set \(P_2\subseteq P_1\) has minimal product
\[
 B_p(z,\phi)=(F_pz,\phi+\beta).
\]
In fact this holds for almost every such \(\beta\) for almost every
\(p\in P_1\). Define the full section return
\[
 E_p(z,\phi,u)=(B_p(z,\phi),\rho u+h(z)).
\]
Its compact graph is \(\{(z,\phi,\psi_p(z))\}\). Every forward orbit
of \(E_p\) has this exact omega-limit by contraction in \(u\) and
minimality of \(B_p\). Almost every starting point has the section
physical distribution given by \(\theta\) and \(\phi\) Haar, the
unstable line at \(\theta\), and \(u=\psi_p(\theta,x)\).
Indeed \(R_{(\alpha,\beta)}\) is itself a minimal rotation as a
factor of \(B_p\), hence is ergodic for Haar. Apply the same
countable-observable argument as in §1 to that rotation and the
measurable unstable-line lift. Convergence of \(u\) to the
continuous graph gives the required matching empirical averages.

## 4. A smooth autonomous realization with a weakly mixing time law

For \(c\) in an open interval of positive values, use the roof
\[
 R_c(\phi)=1+c\sum_{j\ge1}e^{-q_j}\cos(2\pi q_j\phi).
\]
The series is real analytic in \(\phi\) (it converges normally in
any strip of imaginary width less than \(1/(2\pi)\)). Choose
\(q_1\) large or the interval for \(c\) small so that the roof is
positive and close enough to 1 for the realization below.

Suspend \(E_p\) under this roof on a fixed smooth manifold. Here is
an explicit realization to distinguish a smooth vector field from a
suspension with nonsmooth seams. A smooth isotopy \(H_s\) from the
identity to \(E_p\) is obtained by interpolating the phase shifts
\(s\alpha,s\beta\), the lifted fiber diffeomorphism
\((1-s)x+s(f_a(x)+\sin(2\pi\theta)+\tau)\) in the \(x\) coordinate,
and \(u\mapsto(1-s+s\rho)u+s h(z)\) in the response coordinate.
All simultaneous interpolations use initial section coordinates;
the triangular formula has a smooth inverse for every \(s\).
Replace \(s\) in this isotopy by a smooth nondecreasing cutoff
\(\eta(s)\) that is constant at 0 and 1 near the respective
endpoints. For phase \(s\in[0,1]\), move through
\((H_{\eta(s)}(z,\phi,u),s)\) with
\(dt/ds=1+b_0(s)(R_c(\phi)-1)\), where \(b_0\) is a nonnegative
smooth bump of integral one strictly inside \((0,1)\). Recover
the initial \(\phi\) from the current \(\phi-\eta(s)\beta\).
The speed is positive by the sup bound on \(R_c-1\). Near both
ends the section velocity is zero and phase velocity is 1,
so the formula defines one autonomous \(C^\infty\) vector field
on \(\mathbb T^3\times\mathbb R\times\mathbb T\), with \(s\)
the last circle variable. It is complete: on each bounded time
interval there are only finitely many passages, each with affine
response, and the same is true in negative time. The total
time between sections is \(R_c(\phi)\).

The natural flow measure is the suspension of the section physical
distribution with bounded positive roof, normalized by mean return time.
This follows by taking section empirical averages of the bounded continuous
integral of each flow observable over one passage, divided by the
empirical average of return times. It is measurably the special flow over
\((\theta,\phi)\mapsto(\theta+\alpha,\phi+\beta)\) with roof
\(R_c(\phi)\) and Haar section measure.

Here is a direct proof of weak mixing for that special flow. A nonzero
flow eigenfunction of frequency \(\lambda\) gives a section coefficient
\(v(\theta,\phi)\in L^2\) satisfying
\[
 v(\theta+\alpha,\phi+\beta)
    =e^{2\pi i\lambda R_c(\phi)}v(\theta,\phi).
\]
One obtains it by writing the eigenfunction as
\(e^{2\pi i\lambda t}v(\theta,\phi)\) between successive sections;
the identification at return gives the equation. Take a nonzero
\(k\)-th Fourier coefficient in \(\theta\). Its absolute value
is invariant under the irrational \(\phi\)-rotation, so normalize
that coefficient to a unit-modulus \(w(\phi)\). Then
\[
 w(\phi+\beta)/w(\phi)=
       e^{2\pi i(\lambda R_c(\phi)-k\alpha)}.
\]
Put \(N_j=q_j\lfloor e^{q_j}/q_j\rfloor\) and
\(\delta_j=\|q_j\beta\|\). Continued fraction estimates give
\(\delta_j<1/q_{j+1}\), \(\delta_i>1/(q_{i+1}+q_i)\), and
\[
 \|N_j\beta\|\le (N_j/q_j)\delta_j\longrightarrow0,\qquad
 \sum_{\ell=0}^{N_j-1} R_c(\phi+\ell\beta)
    =N_j+c\cos(2\pi q_j\phi)+o(1)
\]
uniformly in \(\phi\). For the last assertion, the \(j\)-th mode
has \(N_j e^{-q_j}\to1\) and \(N_j\delta_j\to0\), so replacing its
phase by the initial phase has error tending to zero. For \(i<j\),
the geometric sum has magnitude at most
\(2\pi q_i\|N_j\beta\|/(4\delta_i)\), and
\(\delta_i>1/(2q_j)\). The weighted sum of those errors is at most
\(C q_j\|N_j\beta\|\sum_i q_i e^{-q_i}=o(1)\).
The total tail \(i>j\) is at most \(N_j\sum_{i>j}e^{-q_i}=o(1)\).

By translation continuity in \(L^2(\mathbb T)\),
\(w(\phi+N_j\beta)/w(\phi)\to1\) in \(L^2\), so the integral
of the iterated right side must tend to 1. The absolute value of
that integral instead tends to
\[
 \left|\int_0^1 e^{2\pi i\lambda c\cos(2\pi u)}\,du\right|<1
       \quad\text{if }\lambda\ne0.
\]
The strict inequality is the equality criterion in the triangle
inequality for a continuous nonconstant unit-modulus integrand.
The constant phase from \(N_j\) has no effect on absolute value.
Frequency zero gives constants, by ergodicity of the base
rotation. Thus the measure is weakly mixing. Any nontrivial
quasiperiodic factor would provide a nonconstant eigenfunction by
pulling back a character. This rules out a rigid quasiperiodic
clock in physical time, despite the rotations visible at section
returns.

## 5. The full compact limit set and its Lyapunov exponent

The suspension of the compact graph in §3 is the full forward
limit set of every initial condition. At section times this follows from
the exact response contraction and minimality on the compact base.
Between returns the complete set of accumulation points is obtained
by following the bounded-length passages from that graph, by continuity
and compactness. Thus an open neighborhood is in the basin, and every
orbit on the graph is dense there. The invariant physical measure
has full support by minimality of the suspended flow.

In local smooth flow coordinates the set is the graph of
\(\psi_p(z)\) on a product of an open part of the \(z\)-torus,
the \(\phi\) coordinate and time. This describes the seam as well,
using a flow box through the section. No open part can be a
Lipschitz graph in these coordinates, since fixing the last two
base coordinates would give a locally Lipschitz patch in §2.
It is infinite and has empty ambient interior. To check the
piecewise differentiable surface alternative, a differentiable
surface patch of full base rank in the piecewise \(C^1\) sense
would, by the inverse function theorem applied to projection,
give just such a locally Lipschitz graph. If all charts of
dimension at most four were of deficient projection rank, their
projected images would be Lebesgue null by the area formula in
dimension four and by the dimension bound in lower dimensions;
they cannot cover the open base. A regular higher-dimensional
patch cannot lie in the graph either (the graph is
homeomorphic locally to an open set of \(\mathbb R^4\)).
Consequently it is not a piecewise differentiable surface or a
volume. In particular the smooth ambient torus of the projective
system alone is not being called strange.

For almost every section point, the derivative of \(E_p^n\)
has norm \(\exp(o(n))\). The phase derivatives are both 1;
the \(x\) derivative has products with log partial sums
\(S_n=-2L_p n+o(n)\); the \(u\) derivative is \(\rho^n\).
For \(0\le i\le j\le n\), each \(x\) segment product is bounded
by \(\exp(2\max_{m\le n}|S_m+2L_p m|)=\exp(o(n))\).
The bounded one-step off-diagonal coefficients, summed against
these segment products and \(\rho\)-powers, bound every entry
of the triangular derivative products by a polynomial in \(n\)
times \(\exp(o(n))\). The norm also stays at least 1 in the
section metric due to the phase block.

At time \(t_n\) of the \(n\)-th return from a fixed starting
point, the spatial derivative of the fixed-time flow differs
from the section derivative by the time shear from
\(D\sum_{\ell<n}R_c(\phi+\ell\beta)\), which is \(O(n)\)
because the derivative of the \(\phi\) rotation is 1. Include
the flow direction to span the ambient tangent space:
the derivative on the flow direction transports the vector
field itself. These norms are uniformly bounded along the
eventual compact region, and that vector has a uniform
positive lower bound from the positive phase speed. A bounded
last passage (and bounded smooth derivatives on that region)
gives the same estimates for arbitrary times. Since \(t_n\)
is bounded above and below by positive multiples of \(n\),
the largest exponent exists and equals zero. Almost-everywhere
statements on the section lift to ambient Lebesgue almost
everywhere by smooth flow boxes and Fubini.

The verified parameter set is \(P_2\) times the open interval for
\(c\), of positive four-dimensional measure. If Euclidean phase
space is desired, realize each of the four circles as the angular
coordinate of an annulus in a separate coordinate plane, add
radial equations \(\dot r_i=1-r_i\) on smaller annuli, and
use smooth cutoffs outside them and outside a trapping response
interval. Neither the local limit set nor its geometry or
physical distribution changes, and the additional exponents
are negative. The construction refutes a measure-zero conclusion
in controlled families of undriven autonomous flows. It does not
assert an open set of such attractors under arbitrary vector-field
perturbations or a frequency-measure statement in which the chosen
auxiliary \(\beta\) is also varied.
