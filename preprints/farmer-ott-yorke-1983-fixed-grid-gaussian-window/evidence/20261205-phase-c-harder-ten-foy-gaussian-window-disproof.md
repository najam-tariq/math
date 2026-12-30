# The prescribed Gaussian window fails in an open family of generalized bakers

December 5, 2026 Pacific. Solo pen-and-paper construction for
[Farmer–Ott–Yorke, Conjecture 4, printed p. 170](20261205-phase-c-harder-ten-foy-gaussian-window-admission.md).
The disproof concerns the relative Gaussian approximation in the
window they specify by Eq. (28), including its explicit moderate
deviations. It does not contradict a weak central limit theorem
when the number of standard deviations is held bounded.

**Claim.** In the authors' separated generalized baker
construction, on an open dense set of full Lebesgue measure in
the parameter space with independently variable stable contraction
factors, the following holds. For
the physical measure and a fixed Euclidean square grid of side
\(\epsilon\), let \(I_\epsilon\) be the negative logarithm of the
probability of the cell containing a point drawn from that measure,
and let \(G_\epsilon\) be the Gaussian having its actual mean and
variance. There are intervals \(J_\epsilon\) of a fixed positive
length with
\[
 \sup_{u\in J_\epsilon}\frac{(u-\mathbb E I_\epsilon)^2}
          {\operatorname{Var}(I_\epsilon)}
        =O\big(\log^{1/2}(1/\epsilon)\big)
        =o\big(\log(1/\epsilon)\big)
\]
but
\[
 \frac{\Pr(I_\epsilon\in J_\epsilon)}
      {G_\epsilon(J_\epsilon)}
        \ \ge\ \exp\big(c\log^{1/4}(1/\epsilon)\big)
\]
for all sufficiently small \(\epsilon\), with \(c>0\) depending on
the system. No alignment of the grid with the cylinders is used.

## 1. The invertible chaotic system and its natural measure

Let \(0<p<1\), \(p_1=p,\ p_0=1-p\). In the stable coordinate
take two increasing affine maps
\(f_i(x)=b_i+\lambda_i x\), with positive slopes less than one
and disjoint closed images of \([0,1]\) strictly inside \((0,1)\).
The gap between those images is \(\Delta>0\). In the expanding
coordinate \(y\in\mathbb R/\mathbb Z\), use the two full branches
of lengths \(p_i\) on the half-open interval \([0,1)\). On the
branch of symbol \(i\), act by \((x,y)\mapsto(f_i(x),T(y))\),
where \(T\) takes that branch increasingly and affinely onto the
whole phase circle in the half-open convention. This is the
generalized baker of the paper, with permitted affine
placements of its two stable images. Taking images against
the ends of the original unit interval would also work:
one can enclose them in a slightly larger trapping strip.

For a fixed Euclidean realization use polar coordinates with
radius \(1+x\) and angle \(2\pi y\), so \(0\le x<1\) is a
trapping annulus in \(\mathbb R^2\). There is an everywhere
invertible piecewise smooth extension on \(\mathbb R^2\):
the two branch images fill the two corresponding half-open
radial subannuli, and the complement radial intervals
\((-1,0),[1,\infty)\) can be mapped onto the remaining three
intervals by splitting \((-1,0)\) into two pieces and using an
increasing affine map on each piece to a bounded target piece,
and a translation from the outer ray to the outer ray.
Leave the angular coordinate fixed on these pieces, and fix
the origin. Use matching half-open endpoints (the open endpoint
at \(x=-1\) is always excluded). On the trap the stable image
determines the incoming branch and the inverse angular map.
This construction has the piecewise smooth invertibility of
the original baker example; there is no assumption of a globally
smooth map across cut lines.

Let \(\nu\) be the stable self-similar measure with weights \(p_i\)
and maps \(f_i\). The attractor is its compact support times
the phase circle. The natural measure in annular coordinates
is exactly \(\mu=\nu\otimes dy\). Indeed the expanding branch
sequence for Lebesgue-almost every phase is Bernoulli with
weights \(p_i\): a length-\(n\) forward itinerary has interval
length equal to the product of its branch widths. The stable
coordinate is determined by the corresponding backward
itinerary on the attractor and asymptotically by the last
iterations for any initial point of the trap. Finite windows
in the itinerary have their Bernoulli frequencies almost surely,
and the stable past and angular future approximations improve
uniformly as their window lengths grow. By applying this to
continuous observables, the time average converges to the
product law for almost every point of the open trap. This also
proves full support and almost-sure dense orbits on the
attractor. The angular Lyapunov exponent is
\(-\sum_i p_i\log p_i>0\); the stable one is
\(\sum_i p_i\log\lambda_i<0\). Almost every orbit avoids the
seams. The measure is one ergodic natural measure, not a
mixture of measures from different basins.

## 2. Stopping cylinders and actual fixed-grid cell masses

Let \(A_i=-\log\lambda_i>0\) and \(B_i=-\log p_i>0\). On an
i.i.d. stable address let \(S_k=\sum_{j=1}^k A_{i_j}\) and
\(J_k=\sum_{j=1}^k B_{i_j}\). Choose a fixed \(C>0\) with
\(\Delta C>\sqrt 2\). Put \(t=\log(1/(C\epsilon))\) and
\(\tau=\min\{k:S_k\ge t\}\). The stopped cylinders partition
the support; a cylinder of address \(i_1,\dots,i_\tau\) has
stable-interval length at most \(C\epsilon\) and exact
mass \(\exp(-J_\tau)\). Two distinct stopped cylinders have
a common prefix with interval length greater than \(C\epsilon\)
(otherwise both would already have stopped). Their separating
gap is therefore larger than \(\Delta C\epsilon\), also in
Euclidean distance because difference of radii bounds the
distance from below. A grid square meets at most one stopped
cylinder.

Fix such a cylinder of mass \(P\). Its full cylinder times
circle meets at most \(K_1/\epsilon\) squares, with \(K_1\)
independent of the cylinder and \(\epsilon\). To see this,
partition the angle into \(O(\epsilon^{-1})\) arcs of length
at most \(\epsilon\); the part above each arc has Euclidean
diameter \(O(\epsilon)\) because the stable interval has width
at most \(C\epsilon\) and the radius is bounded. A bounded-diameter
piece at that scale meets a bounded number of squares.
Also the cylinder-conditional probability \(q\) of any square
is at most \(K_0\epsilon\), since its angular projection lies
in an arc of length \(O(\epsilon)\) at radius at least one.
The constants can be taken positive and \(K_0\ge 1\).

Conditional on the cylinder, the observed information is exactly
\[
 I_\epsilon=\log(1/\epsilon)+J_\tau+E_\epsilon,\qquad
 E_\epsilon=-\log(q/\epsilon).
\tag{1}
\]
In (1) no mass of another cylinder is included in \(qP\).
The error is bounded below by \(-\log K_0\), and for \(u\ge0\)
its conditional upper tail is at most \(K_1e^{-u}\): there
are at most \(K_1/\epsilon\) cells with
\(q<\epsilon e^{-u}\). This bounds its first and second
moments uniformly, *conditionally on every cylinder*.
In particular, some fixed \(L>0\) has
\(\Pr(-\log K_0\le E_\epsilon\le L\mid\text{cylinder})\ge1/2\).
This last uniform assertion is needed at a rare event, where an
unconditional comparison of cell and cylinder would not suffice.

## 3. The actual centering and variance

Put
\[
 A=pA_1+(1-p)A_0,\quad B=pB_1+(1-p)B_0,\quad
 h=B/A,\quad v=p(1-p),\quad
 d=A_1-A_0,\quad K=B_1-B_0-hd .
\]
For now assume \(K\ne0\). The drift-centered random walk
\(M_k=J_k-h S_k\) has mean-zero increments of variance \(vK^2\).
The deterministic bounds on the positive increments make
\(\tau\) bounded for each \(t\) and \(0\le S_\tau-t<\max_i A_i\).
The stopped martingale identities (or direct expectation of the
stopped increments, and of their pair products) yield
\[
 \mathbb E\tau=t/A+O(1),\qquad
 \mathbb E M_\tau=0,\qquad
 \mathbb E M_\tau^2=vK^2\,\mathbb E\tau.
\]
In the last identity the cross terms vanish by conditioning on the
past before the later increment; the event that the later increment
is taken is measurable at that time. Therefore (1) and its
conditional moment bound give
\[
 m_\epsilon:=\mathbb E I_\epsilon=\log(1/\epsilon)+h t+O(1),\qquad
 s_\epsilon^2:=\operatorname{Var}(I_\epsilon)
      =\sigma^2t+O(\sqrt t),\qquad \sigma^2=vK^2/A.
\tag{2}
\]
For the variance error use Cauchy–Schwarz for \(M_\tau\) against
the overshoot term \(h(S_\tau-t)\) plus \(E_\epsilon\), whose
second moment is bounded. Thus the comparison uses the actual
mean and variance, with errors controlled at the moderate scale.

## 4. A rare bin inside the published range

Without loss of generality name the branches so that \(d\ge0\)
(this puts no restriction on the value of \(p\)). Write
write \(\bar A(q)=A+d(q-p)\),
\(\bar B(q)=B+(B_1-B_0)(q-p)\), and \(g(q)=\bar B(q)/\bar A(q)\).
For large \(t\) let \(q_*=p+\iota t^{-1/4}\), where
\(\iota\in\{-1,1\}\) is fixed and chosen below, and take
\[
 m=\left\lfloor t q_*/\bar A(q_*)\right\rfloor,\qquad
 k=\left\lceil(t-dm)/A_0\right\rceil,\qquad q=m/k.
\]
These give \(0<m<k\), \(q=q_*+O(1/t)\), and
\(t\le kA_0+dm<t+A_0\). Every word of length \(k\) with \(m\)
ones stops at exactly \(k\): its last step is at least \(A_0\).
Thus the union of those cylinders has measure exactly
\(\binom{k}{m}p^m(1-p)^{k-m}\), and every cylinder in the
union has the same \(J_k=k\bar B(q)=t g(q)+O(1)\).
Stirling's formula, with \(q\) in a fixed compact subinterval
of \((0,1)\), gives the log mass of the union as
\[
 -t\frac{D(q\Vert p)}{\bar A(q)}-\tfrac12\log t+O(1),\qquad
 D(q\Vert p)=q\log(q/p)+(1-q)\log((1-q)/(1-p)).
\tag{3}
\]
Define \(J_\epsilon\) to be the interval with endpoints
\(\log(1/\epsilon)+k\bar B(q)-\log K_0\) and
\(\log(1/\epsilon)+k\bar B(q)+L\). At least half of that
union contributes to the actual probability of \(J_\epsilon\)
by (1). The Gaussian with moments (2) has log mass on the
same interval
\[
 -t\frac{(g(q)-h)^2}{2\sigma^2}-\tfrac12\log t+O(1).
\tag{4}
\]
Here the displacement is \(O(t^{3/4})\); the \(O(1)\)
in the mean and within the interval changes the exponent by
\(O(t^{-1/4})\), while the \(O(\sqrt t)\) variance error
changes it by \(O(1)\). The interval lies wholly within the
original Eq. (28) since its squared standardized displacement
is \(O(t^{1/2})\).

Let \(x=q-p\). The difference of the two rate expressions is
\[
 \frac{D(p+x\Vert p)}{A+dx}
 -\frac{(g(p+x)-h)^2}{2\sigma^2}
 =\left(\frac{2p-1}{6v^2 A}+\frac{d}{2v A^2}\right)x^3
     +O(x^4).
\tag{5}
\]
Indeed \(g(p+x)-h=Kx/(A+dx)\),
\(D''(p)=1/v\), and \(D'''(p)=(2p-1)/v^2\).
The two quadratic terms agree. The contribution from the
denominators to the cubic difference is
\(-d/(2vA^2)+d/(vA^2)=d/(2vA^2)\).

Let \(\Gamma\) denote the cubic coefficient in (5). For
\(\Gamma\ne0\), take \(\iota=-\operatorname{sign}(\Gamma)\).
Then \(\Gamma t x^3=-|\Gamma|t^{1/4}+o(1)\) and
\(t x^4=O(1)\). Combining (3), (4), and (5) gives a lower
bound \(c t^{1/4}\), \(c>0\), on the log ratio. This proves
the stated strict failure.

For \(p=1/3\), \(\Gamma\) is strictly negative
at \(d=0\) and remains so in an open neighborhood; also
\(K=\log 2\ne0\) at the equal widths. For example, start
at \(\lambda_0=\lambda_1=1/8\) and stable offsets \(b_0=1/8\),
\(b_1=3/4\), and then take an open neighborhood with these
strict conditions and \(\lambda_1<\lambda_0\). This is a
nonempty open set in the cutting fraction, the two widths and
the offsets. More generally the failures cover the complement
of the two exceptional equations \(K=0\) and \(\Gamma=0\),
and one can also omit \(d=0\). To see that these equations
are negligible, fix \(p\) and \(A_0\) and vary \(d\).
\(AK=A_0(B_1-B_0)-B_0d\), with \(B_0>0\).
The numerator of \(\Gamma\), after multiplication by
\(6v^2 A^2\), is \((2p-1)A_0+p(2-p)d\).
Hence each equation removes at most one \(d\) for each
\(p,A_0\), and neither removes an open set. Off those
equations the conditions are open. Fubini gives full
Lebesgue measure, also for the original \(\lambda_i\)
coordinates by smooth changes of variables. Offsets need
only keep the strips separated. The selection of the sign
of the deviation is allowed in the original two-sided band.

Finally one may enlarge \(J_\epsilon\) to a bin of length
\(t^{1/8}\), still centered within \(O(t^{1/8})\) of the
same value. The lower bound from the smaller interval is
unchanged. The Gaussian has a prefactor larger by at most a
power of \(t\) and its exponent changes by
\(O(t^{3/4} t^{1/8}/t)=o(1)\) across the enlarged bin.
The ratio still diverges exponentially in \(t^{1/4}\),
so the failure is not caused by a lattice-spacing bin.

The simple equal-width calculation explains where the original
estimate goes wrong: it dropped a nonzero cubic term in
Stirling's exponent. A displacement of order \(n^{3/4}\)
still satisfies the paper's \(m/n-p\to0\), but the dropped
term is of order \(n^{1/4}\) in the log probability. The
actual-cell argument above establishes the result in an open
unequal-width family and with the Gaussian matched to the
observed, rather than cylinder, mean and variance. The
relative errors grow without bound even though the absolute
masses in that part of the window tend to zero.
