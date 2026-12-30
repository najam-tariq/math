import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveOrbitReciprocity
import Mathlib.MeasureTheory.Integral.Indicator

namespace AutonomousStrange.BaseProjective

open Filter Function Set MeasureTheory
open scoped Topology
noncomputable section

/-- If a sequence of events has probability tending to zero, the
eventual intersection along any tail has measure zero. -/
theorem ae_not_eventually_mem_of_measure_tendsto_zero {X : Type*} [MeasurableSpace X]
    {μ : Measure X} {D : ℕ→Set X} (hD : Tendsto (fun n => μ (D n)) atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, ¬ ∀ᶠ n in atTop, x∈D n := by
  let J (N : ℕ) := ⋂ n : ℕ, D (n+N)
  have hJ (N : ℕ) : μ (J N)=0 := by
    have ht := (tendsto_add_atTop_iff_nat N).mpr hD
    refine nonpos_iff_eq_zero.mp (ge_of_tendsto ht (Eventually.of_forall fun n => ?_))
    exact measure_mono (iInter_subset (fun k : ℕ => D (k+N)) n)
  have hU : μ (⋃ N : ℕ, J N)=0 := measure_iUnion_null_iff.2 hJ
  filter_upwards [compl_mem_ae_iff.2 hU] with x hx
  intro he
  apply hx
  obtain ⟨N,hN⟩ := eventually_atTop.mp he
  refine mem_iUnion.2 ⟨N,mem_iInter.2 fun n => ?_⟩
  exact hN (n+N) (by omega)

variable (p : Parameter)

/-- A measurable forward-contracting covariant line cannot also contract
backward on any set of positive measure. For each finite product, a
backward norm at most one corresponds to a forward norm at least one
after the measure-preserving shift to the initial phase. -/
theorem ae_not_backward_decay_of_forward_decay (s : UnitAddCircle→UnitAddCircle)
    (hs : Measurable s)
    (hCov : ∀ᵐ θ ∂(volume : Measure UnitAddCircle),
      s (θ+(p.1:UnitAddCircle))=(baseReturn p (θ,s θ)).2)
    (hForward : ∀ᵐ θ ∂(volume : Measure UnitAddCircle), DecayingLine (planeOrbit p) θ (s θ)) :
    ∀ᵐ θ ∂(volume : Measure UnitAddCircle), ¬ DecayingLine (planeBackOrbit p) θ (s θ) := by
  let μ : Measure UnitAddCircle := volume
  let f (n : ℕ) (θ : UnitAddCircle) := ‖planeOrbit p θ (representativeVector (s θ)) n‖
  let b (n : ℕ) (θ : UnitAddCircle) := ‖planeBackOrbit p θ (representativeVector (s θ)) n‖
  let A (n : ℕ) := {θ | 1≤f n θ}
  let D (n : ℕ) := {θ | b n θ≤1}
  have hm (n : ℕ) : Measurable (f n) :=
    (continuous_planeOrbit p n).norm.measurable.comp
      (measurable_id.prodMk (measurable_representativeVector.comp hs))
  have hm' (n : ℕ) : Measurable (b n) :=
    (continuous_planeBackOrbit p n).norm.measurable.comp
      (measurable_id.prodMk (measurable_representativeVector.comp hs))
  have hA (n : ℕ) : MeasurableSet (A n) := measurableSet_le measurable_const (hm n)
  have hD (n : ℕ) : MeasurableSet (D n) := measurableSet_le (hm' n) measurable_const
  have hALim : Tendsto (fun n : ℕ => μ (A n)) atTop (𝓝 0) := by
    rw [← measure_empty (μ := μ)]
    apply tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty hA
    filter_upwards [hForward] with θ hθ
    have he : ∀ᶠ n : ℕ in atTop, f n θ<1 := hθ.eventually (gt_mem_nhds zero_lt_one)
    filter_upwards [he] with n hn
    change (1≤f n θ) ↔ θ∈(∅ : Set UnitAddCircle)
    simp [not_le.mpr hn]
  have hEq (n : ℕ) : μ (D n)=μ (A n) := by
    let τ := fun θ => phaseOrbit p θ n
    rw [← (phaseOrbit_measurePreserving p n).measure_preimage (hD n).nullMeasurableSet]
    apply measure_congr
    filter_upwards [ae_covariant_norm_reciprocal p s hCov] with θ hθ
    have he : f n θ*b n (τ θ)=1 := hθ n
    change (b n (τ θ)≤1)=(1≤f n θ)
    apply propext
    constructor
    · intro h
      have hle : f n θ*b n (τ θ)≤f n θ*1 :=
        mul_le_mul_of_nonneg_left h (show 0≤f n θ from norm_nonneg _)
      rw [he,mul_one] at hle
      exact hle
    · intro h
      have hle : 1*b n (τ θ)≤f n θ*b n (τ θ) :=
        mul_le_mul_of_nonneg_right h (show 0≤b n (τ θ) from norm_nonneg _)
      rw [he,one_mul] at hle
      exact hle
  have hDLim : Tendsto (fun n : ℕ => μ (D n)) atTop (𝓝 0) :=
    hALim.congr (fun n => (hEq n).symm)
  filter_upwards [ae_not_eventually_mem_of_measure_tendsto_zero hDLim] with θ hθ
  intro h
  have he : ∀ᶠ n : ℕ in atTop, b n θ∈Iio 1 :=
    h.eventually (gt_mem_nhds zero_lt_one)
  apply hθ
  filter_upwards [he] with n hn
  exact (show b n θ<1 from hn).le

/-- In particular the forward- and backward-contracting lines are
distinct almost everywhere whenever both exist almost everywhere. -/
theorem ae_contracting_lines_distinct (stable unstable : UnitAddCircle→UnitAddCircle)
    (hs : Measurable stable)
    (hCov : ∀ᵐ θ ∂(volume : Measure UnitAddCircle),
      stable (θ+(p.1:UnitAddCircle))=(baseReturn p (θ,stable θ)).2)
    (hForward : ∀ᵐ θ ∂(volume : Measure UnitAddCircle), DecayingLine (planeOrbit p) θ (stable θ))
    (hBackward : ∀ᵐ θ ∂(volume : Measure UnitAddCircle), DecayingLine (planeBackOrbit p) θ (unstable θ)) :
    ∀ᵐ θ ∂(volume : Measure UnitAddCircle), unstable θ≠stable θ := by
  filter_upwards [ae_not_backward_decay_of_forward_decay p stable hs hCov hForward,hBackward]
    with θ hNot hBack hEq
  exact hNot (hEq ▸ hBack)

#print axioms ae_not_backward_decay_of_forward_decay
#print axioms ae_contracting_lines_distinct

end
end AutonomousStrange.BaseProjective
