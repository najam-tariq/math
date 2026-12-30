# Autonomous strange nonchaos: hand verification, provenance, prior art

December 5, 2026 Pacific. Scope is the original 1984 p. 261
parameter-measure assertion, under the published pp. 262–263
definitions. See the [source receipt](20261205-phase-c-harder-ten-gopy-autonomous-admission.md)
and [full argument](20261205-phase-c-harder-ten-gopy-autonomous-weak-mixing.md).

## Separate same-author check

- **Autonomous and no clock factor.** The suspension is realized
  explicitly as a smooth vector field in fixed state coordinates;
  time never enters the right-hand side. In the physical measure,
  every nonzero spectral frequency would produce a nonzero Fourier
  mode on the section and a twisted rotation coboundary. Along
  \(N_j\), the left side of that coboundary tends to one in \(L^2\)
  independently of the twist. The dominant accumulated roof mode
  gives a modulus strictly below one on the right. Thus the added
  rotation cannot put back either a single or two-frequency rigid
  clock in physical time. The phases at the section do have rigid
  rotations; applying a constant roof to them would not pass this
  stronger test.
- **Genuine parameter measure.** Start from positive section
  measure in \(\tau\) for each large \(a\) and for a positive
  measure set of \(\alpha\). Borel measurability allows Fubini.
  The countable response selection retains positive measure in
  all three parameters. A proper minimal section product obstructs
  minimality only at countably many auxiliary angles for each of
  those parameters; integrating over a fixed nonatomic arithmetic
  set selects one auxiliary angle without taking a null slice in
  the three parameters being tested. A full interval of roof
  amplitudes adds a fourth genuine parameter. The proof neither
  claims a positive-measure set in a five-parameter model that
  varies the auxiliary angle, nor makes a prevalence or
  Baire-category claim about arbitrary smooth vector fields.
- **Attraction and geometry.** Minimality is applied to the
  topological section map, not inferred from the physical
  measure alone. The invariant filled-torus projection is not
  claimed to be strange. In the added scalar coordinate a pair of
  exponentially approaching orbits has a nonzero limiting
  response difference after division by \(\rho^n\); the actual
  distance between the section points decays strictly faster.
  Scaling and invariance force lack of locally Lipschitz graph
  patches throughout the basin limit set. Smooth coordinates,
  the projection rank test and empty interior rule out the
  geometric exceptions in the original definition. Every point
  of a neighborhood has the full compact set as its forward limit.
- **Asymptotic exponent.** Projective angle separation and
  projective derivative use the same positive matrix exponent but
  are checked separately. Smooth triangular products only have
  bounded-feed-through sums of segment products; a fixed negative
  fiber exponent hence gives subexponential growth of the full
  section derivative on a full-volume set. The return-time
  derivative is \(O(n)\); the nonsingular flow direction gives
  the matching lower bound for the largest exponent. This is the
  asymptotic largest exponent in physical time, not a negative
  finite-time estimator or just a conditional fiber exponent.
- **Scope.** The p. 261 prediction is stated in terms of external
  forcing and Lebesgue measure in parameter space, and p. 262
  motivates it by finite ranges in specific families. The
  counterexample contradicts that parameter-measure conclusion:
  several independent system parameters vary in an open box
  and positive Lebesgue measure survives. The original
  also motivates it by numerical feedback perturbations of a
  specific forced map; the proof does not dispute those numerical
  outcomes or generalize to an arbitrary perturbation of that map.

## Prior art and provenance

The targeted searches covered exact published wording, the original
DOI and autonomous positive-measure SNA, weakly mixing return-time
suspensions of strange nonchaos, and the source trail of proposed
unforced examples. The closest resolved neighboring results are:

- [Anishchenko et al. (1996)](https://journals.aps.org/pre/abstract/10.1103/PhysRevE.54.3231)
  and [Pikovsky–Feudel (1997)](https://journals.aps.org/pre/abstract/10.1103/PhysRevE.56.7320):
  the latter found a positive largest exponent in the former's
  autonomous case. This is a failed earlier attempt, not evidence
  that every autonomous example has positive exponent.
- [Cassol–Veiga–Tragtenberg (2000)](https://arxiv.org/abs/cond-mat/0002329)
  and [Negi–Ramaswamy (2001), §§III–IV](https://arxiv.org/pdf/nlin/0105011):
  related numerical or heuristic discrete maps. Negi–Ramaswamy
  ask about quasiperiodic driving and use polynomial phase
  iterations, but do not show a smooth autonomous flow with
  the claimed parameter measure and the original full basin.
- [Jalnine–Kuznetsov (2016)](https://arxiv.org/abs/1607.04000) and
  [Jalnine–Kuznetsov (2017)](https://rcd.ics.org.ru/S1560354717030029/):
  independent, directly relevant autonomous mechanical models
  with constant torque and an irrational geometric ratio. The
  later article explicitly lists numerical Lyapunov, dimension,
  spectral and sensitivity checks. It is prior evidence for
  the same phenomenon, not a proof of the asymptotic exponent
  and strict measure claim.
- [Danca (2021)](https://www.mdpi.com/2227-7390/9/6/652) reports
  autonomous hidden attractors with numerical diagnostics over
  a parameter range; [Thonti et al. (2024)](https://doi.org/10.1063/5.0233819)
  provide unforced physical experiments. The present result
  does not claim discovery of the phenomenon in those systems.
- [Lai et al. (2004)](https://journals.aps.org/prl/abstract/10.1103/PhysRevLett.92.074102)
  use small noise. The deterministic claim remains distinct.
  [Kim–Kim–Hunt–Ott](https://arxiv.org/pdf/nlin/0209033)
  give rigorous fractal estimates in externally forced maps.
- [Jäger](https://arxiv.org/html/1102.4443) supplies the
  positive-measure minimal projective map input, not the
  geometric or continuous-time pieces. His §1 expressly
  distinguishes the later invariant-graph usage of SNA from
  the original geometric usage when the closure is a smooth
  torus. [Fayad](https://webusers.imj-prg.fr/~bassam.fayad/etds1.pdf)
  is prior art for weak mixing in rotation suspensions. It
  does not give an attracting rough hypersurface. The direct
  one-mode-in-a-sum argument here treats the extra rotation
  and its twist rather than assuming that adjoining a
  rotation keeps weak mixing.

The constructed pieces are the scalar-response roughness and
countable parameter selection, the fixed auxiliary-angle
selection preserving minimality, and their use together with a
return time that destroys all spectral clocks on the resulting
physical attractor. The section-map theorem and standard
ergodic results are attributed explicitly. The overall argument
was developed here by hand and rechecked here; the earlier
authors did not review this construction. No earlier rigorous
resolution with this scope was identified. World priority
remains unknown. No independent or kernel verification is
claimed; no computational witness search or publication.
