/- Frozen reference for family 022. Keep separate from the candidate import graph. -/
import NT.QuantumInformation.LocalRanks.SpecialUnitaryKernelUniform
import NT.QuantumInformation.LocalRanks.GrowingFactorizations
import NT.QuantumInformation.LocalRanks.PPTProbability
import NT.QuantumInformation.LocalRanks.SpectralEventMeasurable
import Mathlib.Analysis.SpecialFunctions.Log.ENNRealLog
import Mathlib.Topology.Instances.EReal.Lemmas

open Filter MeasureTheory
open scoped ENNReal Topology

namespace SeparableVolume
noncomputable section

/-- The archived Haar estimate, now supplied for every finite label type in
the spectrum integral, with the original Hilbert–Schmidt normalization. -/
theorem finiteOrbitConcentration : FiniteOrbitConcentration := by
  apply finiteOrbitConcentration_of_special_entropy
  intro J _ _ hJ
  letI := hJ
  exact specialUnitaryExpEntropy_of_positive_poly_approx (suPositivePolynomialApprox J)

/-- Extended-real negative log rate; at zero probability the value is `⊤`.
Only positive local dimensions contribute to the asymptotic theorem. -/
def balancedNegativeLogRate (d : ℕ) : EReal :=
  if hd : 0 < d then -ENNReal.log (balancedSepVolume d hd) / (((d^2 : ℕ) : ℝ) : EReal) else 0

/-- The balanced law has no finite exponential rate in the total Hilbert
space dimension, on the original product probability measure. -/
theorem balanced_negative_log_rate_tendsto_top : Tendsto balancedNegativeLogRate atTop (𝓝 ⊤) := by
  apply EReal.tendsto_nhds_top_iff_real.2
  intro C
  filter_upwards [balanced_volume_below_every_exponential finiteOrbitConcentration C] with d hdC
  obtain ⟨hd,h⟩ := hdC
  let N : ℝ := ((d^2 : ℕ) : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr (pow_pos hd _)
  have hlog := ENNReal.log_lt_log h
  rw [ENNReal.log_ofReal_of_pos (Real.exp_pos _), Real.log_exp] at hlog
  have ht : (((C*N : ℝ)) : EReal) < -ENNReal.log (balancedSepVolume d hd) := by
    apply EReal.lt_neg_comm.mpr
    simpa only [← EReal.coe_neg, neg_mul, N] using hlog
  unfold balancedNegativeLogRate
  rw [dif_pos hd]
  change (C : EReal) < -ENNReal.log (balancedSepVolume d hd) / (N : EReal)
  apply (EReal.lt_div_iff (EReal.coe_pos.mpr hN) (EReal.coe_ne_top N)).mpr
  simpa only [EReal.coe_mul] using ht

/-- The proved clauses of the archived disproof. Here `balancedSepVolume`,
`qubitSepVolume`, `powerTwoPartnerVolume` and `balancedPPTVolume` refer to
the normalized uniform spectral simplex and an independent full Haar basis.
The original qualitative conjecture is tested as a finite exponential law;
there is no claim that an exponential upper bound alone fails. -/
structure ArchiveResult : Prop where
  balanced_rate : Tendsto balancedNegativeLogRate atTop (𝓝 ⊤)
  balanced_upper : ∀ᶠ d : ℕ in atTop, ∃ hd : 0<d,
    balancedSepVolume d hd ≤ ENNReal.ofReal (Real.exp (-((d^2:ℕ):ℝ)*Real.log ((d^2:ℕ):ℝ)/256))
  qubit_lower : ∀ (b : ℕ) (hb : 3≤b), ENNReal.ofReal (Real.exp (-(2:ℝ)*(b:ℝ)*(2+2*Real.log 2))) ≤
    qubitSepVolume b (by omega)
  balanced_power_two_lower : ∀ (k : ℕ) (hk : 2≤k),
    let d := 2^k
    let hd : 0<d := pow_pos (by decide) _
    (balancedSepVolume d hd).toReal ≥ Real.exp (-((d^2:ℕ):ℝ)*(2+Real.log ((d^2:ℕ):ℝ)))
  qubit_comparison : ∀ᶠ k : ℕ in atTop, ∃ (b : ℕ) (hd : 0<(2:ℕ)^k) (hb : 0<b),
    2*b=((2:ℕ)^k)^2 ∧ balancedSepVolume ((2:ℕ)^k) hd < qubitSepVolume b hb
  uneven_lower : ∀ (k b : ℕ) (hb : 0<b), 5≤2^k*b →
    ENNReal.ofReal (Real.exp (-((2^k*b:ℕ):ℝ)*(2+2*(k:ℝ)*Real.log 2))) ≤ powerTwoPartnerVolume k b hb
  growing_factor_comparison : ∀ᶠ k : ℕ in atTop, ∃ (hd : 0<matchedBalanced k) (hb : 0<unevenLarge k),
    balancedSepVolume (matchedBalanced k) hd < powerTwoPartnerVolume k (unevenLarge k) hb
  growing_factor_total : ∀ k, unevenSmall k*unevenLarge k=(matchedBalanced k)^2
  small_factor_grows : Tendsto unevenSmall atTop atTop
  large_factor_grows : Tendsto unevenLarge atTop atTop
  ppt_lower : ∀ (d : ℕ) (hd : 3≤d),
    ENNReal.ofReal (Real.exp (-((d^2:ℕ):ℝ)*(3+2*Real.log 10))) ≤ balancedPPTVolume d (by omega)
  ppt_deviation : ∀ C : ℝ, ∀ᶠ d : ℕ in atTop, ∃ hd : 0<d,
    balancedSepVolume d hd < ENNReal.ofReal (Real.exp (-C*((d^2:ℕ):ℝ)))*balancedPPTVolume d hd

/-- All proved clauses with the actual original sampling law and no
unproved concentration premise. -/
theorem complete_result : ArchiveResult where
  balanced_rate := balanced_negative_log_rate_tendsto_top
  balanced_upper := balanced_volume_superexponential finiteOrbitConcentration
  qubit_lower := qubitSepVolume_lower
  balanced_power_two_lower := balanced_power_two_volume_lower
  qubit_comparison := balanced_vs_qubit_same_total finiteOrbitConcentration
  uneven_lower := powerTwoPartner_volume_lower
  growing_factor_comparison := growing_uneven_vs_balanced finiteOrbitConcentration
  growing_factor_total := uneven_total_eq
  small_factor_grows := unevenSmall_grows
  large_factor_grows := unevenLarge_grows
  ppt_lower := balanced_ppt_exponential_lower finiteOrbitConcentration
  ppt_deviation := ppt_vs_separable_exponential_gap finiteOrbitConcentration

#print axioms finiteOrbitConcentration
#print axioms balanced_negative_log_rate_tendsto_top
#print axioms complete_result

end
end SeparableVolume
