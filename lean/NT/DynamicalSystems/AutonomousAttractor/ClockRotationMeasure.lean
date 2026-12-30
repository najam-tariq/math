import NT.DynamicalSystems.AutonomousAttractor.ClockRotationConstruction
import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Distributions.Uniform

namespace AutonomousStrange.ClockConvergents

open Filter Function Set MeasureTheory
open scoped Topology ENNReal BigOperators
noncomputable section

/-- The independent fair binary choices for the two next digits. -/
def coin : Measure Bool := (PMF.uniformOfFintype Bool).toMeasure

instance : IsProbabilityMeasure coin := by
  unfold coin
  infer_instance

theorem coin_singleton (b : Bool) : coin {b} = (2:ℝ≥0∞)⁻¹ := by
  rw [coin,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),PMF.uniformOfFintype_apply]
  rfl

def coinSequences : Measure (ℕ→Bool) := Measure.infinitePi (fun _ : ℕ => coin)

instance : IsProbabilityMeasure coinSequences := by
  unfold coinSequences
  infer_instance

theorem coinSequences_singleton (bits : ℕ→Bool) : coinSequences {bits} = 0 := by
  rw [coinSequences,Measure.infinitePi_singleton]
  simp only [coin_singleton]
  rw [ENNReal.tprod_eq_iInf_prod (fun _ => by norm_num)]
  refine le_antisymm (ge_of_tendsto (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one
    (show (2:ℝ≥0∞)⁻¹<1 by norm_num)) ?_) (zero_le _)
  apply Eventually.of_forall
  intro n
  exact (iInf_le (fun s : Finset ℕ => ∏ _ ∈ s, (2:ℝ≥0∞)⁻¹) (Finset.range n)).trans (by simp)

def rotationLaw (initial : ℕ) : Measure ℝ :=
  coinSequences.map (limit initial)

instance (initial : ℕ) : IsProbabilityMeasure (rotationLaw initial) := by
  constructor
  rw [rotationLaw,Measure.map_apply (continuous_limit initial).measurable MeasurableSet.univ,
    preimage_univ,measure_univ]

theorem rotationLaw_singleton (initial : ℕ) (β : ℝ) :
    rotationLaw initial {β} = 0 := by
  rw [rotationLaw,Measure.map_apply (continuous_limit initial).measurable (measurableSet_singleton _)]
  by_cases h : β ∈ range (limit initial)
  · rcases h with ⟨bits,rfl⟩
    have hs : (limit initial) ⁻¹' {limit initial bits} = {bits} := by
      ext ys
      simp only [mem_preimage,mem_singleton_iff]
      exact (injective_limit initial).eq_iff
    rw [hs,coinSequences_singleton]
  · have hs : (limit initial) ⁻¹' {β} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro bits hb
      exact h ⟨bits,hb⟩
    rw [hs,measure_empty]

instance (initial : ℕ) : NoAtoms (rotationLaw initial) := ⟨rotationLaw_singleton initial⟩

/-- A compact family of eligible rotations carries all of the probability mass.
Every member has an actual clock with the same prescribed initial denominator. -/
theorem rotationLaw_compact (initial : ℕ) :
    ∃ K : Set ℝ, IsCompact K ∧ rotationLaw initial K = 1 ∧
      ∀ β ∈ K, ∃ d : ClockDenominators,
        d.beta = β ∧ d.q 0 = initial+2 ∧ Irrational β := by
  let K := range (limit initial)
  have hK : IsCompact K := isCompact_range (continuous_limit initial)
  refine ⟨K,hK,?_,?_⟩
  · rw [rotationLaw,Measure.map_apply (continuous_limit initial).measurable hK.isClosed.measurableSet]
    have h : limit initial ⁻¹' K = univ := by ext bits; simp [K]
    rw [h,measure_univ]
  · rintro β ⟨bits,rfl⟩
    exact ⟨clock initial bits,rfl,rfl,(clock initial bits).irrational⟩

/-- Fubini selects one eligible rotation simultaneously for almost every parameter.
The input is the countability of the bad rotations for almost every parameter
and joint measurability of the bad set. -/
theorem select_clock {X : Type*} [MeasurableSpace X] (μ : Measure X) [SFinite μ]
    (initial : ℕ) {bad : Set (X × ℝ)} (hm : MeasurableSet bad)
    (hbad : ∀ᵐ x ∂μ, (Prod.mk x ⁻¹' bad).Countable) :
    ∃ d : ClockDenominators, d.q 0=initial+2 ∧ Irrational d.beta ∧
      ∀ᵐ x ∂μ, (x,d.beta) ∉ bad := by
  have hgoodSet : MeasurableSet {z : X × ℝ | z ∉ bad} := hm.compl
  have h := (Measure.ae_ae_comm (μ := μ) (ν := rotationLaw initial)
    (p := fun x β => (x,β) ∉ bad) hgoodSet).mp
    (hbad.mono (fun x hx => ae_iff.mpr (by
      change rotationLaw initial {β | ¬ (x,β) ∉ bad} = 0
      simpa only [not_not] using hx.measure_zero (rotationLaw initial))))
  obtain ⟨K,hK,hKmass,hD⟩ := rotationLaw_compact initial
  have hKae : ∀ᵐ β ∂rotationLaw initial, β ∈ K := by
    exact (mem_ae_iff_prob_eq_one hK.isClosed.measurableSet).mpr hKmass
  obtain ⟨β,hβ,hgood⟩ := (hKae.and h).exists
  obtain ⟨d,hd,hq,hirr⟩ := hD β hβ
  exact ⟨d,hq,hd.symm ▸ hirr,hd.symm ▸ hgood⟩

#print axioms coinSequences_singleton
#print axioms rotationLaw_singleton
#print axioms rotationLaw_compact
#print axioms select_clock

end
end AutonomousStrange.ClockConvergents
