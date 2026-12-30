# Verification and priority screen: Farmer–Ott–Yorke's Gaussian window

December 5, 2026 Pacific. Separate same-author check of the
[pen-and-paper disproof](20261205-phase-c-harder-ten-foy-gaussian-window-disproof.md).
[Source and citation receipt](20261205-phase-c-harder-ten-foy-gaussian-window-admission.md).

## Match to the published claim

The published [Conjecture 4, p. 170](https://courses.physics.ucsd.edu/2017/Spring/physics221a/Farmer_Dimension_Chaotic_Attractors.pdf#page=18)
is for one natural measure on a chaotic attractor of an invertible
system, sampled through a fixed grid of cubes. It refers to the
[specific window and density, p. 169, Eqs. (26)–(28)](https://courses.physics.ucsd.edu/2017/Spring/physics221a/Farmer_Dimension_Chaotic_Attractors.pdf#page=17).
The density is the Gaussian formula for the total probability
contained in an interval of information values; locally, that is
a relative approximation, not merely a weak distributional limit.
The tested standardized displacements are of order
\(\log^{1/4}(1/\epsilon)\), much smaller than the stated
\(\log^{1/2}(1/\epsilon)\) upper scale, and even growing-width bins
there get exponentially more probability than the formula predicts.
The precise negation is of the Gaussian approximation over that
published interval. No alternative centering, lattice alignment
or convention about atoms is required.

The authors use the generalized baker family as their typical
example. On that family the two stable widths and the expanding
cutting fraction are already parameters of the original equation
(12). The new witness holds off two explicit hypersurfaces and
the optional equal-width locus, in the open set of separated
strips. This is a full-measure, open dense failure in the authors'
benchmark family and is not a single delicately tuned map. This
is not a claim about a Baire quantifier over all smooth ambient
diffeomorphisms. A requirement of global smoothness would also
exclude their original piecewise affine benchmark, and is not
part of Conjecture 4's published statement.

## Checks of the construction

- The trapping annulus maps injectively into two strips. The
  one-to-one angular rescaling on each branch and the disjoint
  stable images reconstruct the preimage. The unused radial
  bands admit the explicit piecewise affine bijection from the
  remaining radial coordinates, with the origin fixed. The
  attractor is compact inside the open trap, and the physical
  measure is the product of the stable Bernoulli measure with
  the uniform angular measure. The symbolic process is one
  mixing Bernoulli system, and its angular Lyapunov exponent is
  strictly positive.
- Separating two stopped cylinders by the original normalized
  gap times the last shared interval proves that a Euclidean
  grid cell meets at most one. The circular geometry bounds the
  number of cells and each angular shadow uniformly, giving a
  conditional exponential tail for the information correction,
  including inside the selected rare event.
- The overshoot is bounded. The stopped sum has mean zero and
  variance equal to its increment variance times the expected
  stopping index. The full observed variance differs by
  \(O(\sqrt t)\) from its linear term. At displacement
  \(O(t^{3/4})\) this changes the Gaussian exponent by at
  most \(O(1)\). It cannot absorb a nonzero \(t^{1/4}\)
  correction from the binomial probability.
- Rounding the word counts keeps the total contraction in
  \([t,t+\min(A_0,A_1))\), so each word in the selected
  composition class stops exactly at the claimed index. No
  frequency class is treated as a grid cell without the
  conditional transfer. The two quadratic rate functions
  cancel, leaving a cubic with sign controllable by which
  side of the mean is used. The remaining \(O(t x^4)\) term is
  bounded at \(x=\pm t^{-1/4}+O(1/t)\).

As a positive cross-check of scope, the same family does have
the ordinary weak central limit theorem when \(K\ne0\).
Indeed \(\tau/t\to 1/A\) almost surely by the law of large
numbers and bounded overshoot. The difference between the
centered random walk at \(\tau\) and at \(\lfloor t/A\rfloor\)
is \(o_{\Pr}(\sqrt t)\): with high probability the two times
are within \(\delta t\); bound the maximum increments in the
two deterministic windows by the Kolmogorov maximal inequality
and then send \(\delta\to0\). The deterministic-time central
limit theorem, the bounded second moment of the remaining
terms, and the verified moments give the claimed weak limit.
This shows why standard central limit results cannot settle
the stronger Eq. (28) comparison either way.

## Earlier work and what is new

- [Cramér's 1938 theorem (English translation)](https://arxiv.org/abs/1802.05988)
  and ordinary Stirling asymptotics are prior art for nonzero
  higher-order exponent corrections in independent sums.
  In particular the elementary equal-width binomial check
  alone is not a new probability theorem. The original
  authors already give the exact binomial count before
  making their Gaussian approximation.
- [Guckenheimer (1984), printed p. 363](https://pi.math.cornell.edu/~gucken/PDF/Guckenheimer_DimensionEstimates_1984.pdf#page=9)
  discusses the exact log-normal prediction for ball masses,
  with Bernoulli and dimension computations in a restricted
  class. [Leplaideur–Saussol (2012)](https://doi.org/10.1142/S0219493712003675)
  prove a weak central result at bounded standardized
  distance for specified Gibbs systems. Neither supplies
  the negative growing-window conclusion for fixed cells
  on the separated unequal-width family.
- Exact-title, conjecture-number, “log-normal,”
  “moderate deviations,” “fixed grid,” “counterexample,”
  and erratum searches did not locate an earlier direct
  resolution of that comparison for this scope. These
  searches do not prove world priority.

The work done in this chat is the stopped-cylinder choice
for independently varying contractions, the conditional
fixed-grid comparison that survives rare-event conditioning,
and the rate/variance calculation showing generic failure
on the very benchmark family. It is different from the
historical unscored bounded-variance smooth solenoid and
countable-renewal examples. No earlier notes are rescored.
The proof and recheck were by the same author in this chat;
there is no independent or kernel verification and no
computational witness search or publication.
