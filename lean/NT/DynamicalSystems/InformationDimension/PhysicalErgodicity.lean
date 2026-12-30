import NT.DynamicalSystems.InformationDimension.PhysicalBasin

open Set Filter Real MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal

namespace FOY
noncomputable section

theorem measurable_finiteAverage_orbit {Ω : Type*} [MeasurableSpace Ω] {T : Ω → Ω}
    (hT : Measurable T) {F : Ω → ℝ} (hF : Measurable F) (n : ℕ) :
    Measurable (fun x => finiteAverage (fun j => F ((T^[j]) x)) n) :=
  (Finset.measurable_sum _ (fun i _ => hF.comp (hT.iterate i))).div_const _

theorem finiteAverage_orbit_integral {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    {F : Ω → ℝ} (hF : Measurable F) (hFi : Integrable F μ) {n : ℕ} (hn : 0<n) :
    (∫ x, finiteAverage (fun j => F ((T^[j]) x)) n ∂μ) = ∫ x, F x ∂μ := by
  have hi (j : ℕ) : Integrable (fun x => F ((T^[j]) x)) μ :=
    ((hT.iterate j).map_eq.symm ▸ hFi).comp_measurable (hT.iterate j).measurable
  have he (j : ℕ) : (∫ x, F ((T^[j]) x) ∂μ) = ∫ x, F x ∂μ := by
    have h := integral_map ((hT.iterate j).measurable.aemeasurable)
      hF.aestronglyMeasurable (μ := μ)
    rw [(hT.iterate j).map_eq] at h
    exact h.symm
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  change (∫ x, (∑ j ∈ Finset.range n, F ((T^[j]) x))/(n:ℝ) ∂μ) = _
  rw [integral_div,integral_finset_sum _ (fun j _ => hi j)]
  simp [he,nsmul_eq_mul,hn',mul_comm]

/-- A stationary probability for which almost every point is generic
for all bounded continuous tests is ergodic. Test the time averages
against the measure restricted to an invariant set; bounded convergence
then identifies that restriction with a scalar copy of the full measure. -/
theorem ergodic_of_boundedContinuous_basin {Ω : Type*} [MeasurableSpace Ω]
    [PseudoMetricSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {T : Ω → Ω} (hT : MeasurePreserving T μ μ)
    (hBasin : ∀ F : BoundedContinuousFunction Ω ℝ, ∀ᵐ x ∂μ, Tendsto
      (finiteAverage (fun j => F ((T^[j]) x))) atTop (𝓝 (∫ x, F x ∂μ))) :
    Ergodic T μ := by
  refine ⟨hT, ⟨fun s hs hInv => ?_⟩⟩
  apply eventuallyConst_set.mpr
  by_cases h0 : μ s=0
  · exact Or.inr (measure_eq_zero_iff_ae_notMem.mp h0)
  let ρ := μ.restrict s
  have hρ : MeasurePreserving T ρ ρ := by
    simpa only [ρ,hInv] using hT.restrict_preimage hs
  letI : IsFiniteMeasure (μ s • μ) := ⟨by
    rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    exact measure_lt_top _ _⟩
  have he : ρ = μ s • μ := by
    apply ext_of_forall_integral_eq_of_IsFiniteMeasure
    intro F
    let A (n : ℕ) (x : Ω) := finiteAverage (fun j => F ((T^[j]) x)) n
    have hb (n : ℕ) (x : Ω) : ‖A n x‖ ≤ ‖F‖ := by
      have h := finiteAverage_abs_sub_le (f := fun j => F ((T^[j]) x)) (g := fun _ => 0)
        (norm_nonneg F) (fun i => by
          simpa only [sub_zero,← Real.norm_eq_abs] using F.norm_coe_le_norm ((T^[i]) x)) n
      have hz : finiteAverage (fun _ => (0:ℝ)) n = 0 := by simp [finiteAverage]
      rw [hz,sub_zero] at h
      change ‖finiteAverage (fun j => F ((T^[j]) x)) n‖ ≤ ‖F‖
      rw [Real.norm_eq_abs]
      exact h
    have hlim : ∀ᵐ x ∂ρ, Tendsto (fun n => A n x) atTop (𝓝 (∫ x, F x ∂μ)) :=
      ae_restrict_le (hBasin F)
    have h₁ := tendsto_integral_of_dominated_convergence (μ := ρ) (F := A)
      (f := fun _ => ∫ x, F x ∂μ) (fun _ => ‖F‖)
      (fun n => (measurable_finiteAverage_orbit hT.measurable F.continuous.measurable n).aestronglyMeasurable)
      (integrable_const _) (fun n => Eventually.of_forall (hb n)) hlim
    have h₂ : Tendsto (fun n => ∫ x, A n x ∂ρ) atTop (𝓝 (∫ x, F x ∂ρ)) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      exact (finiteAverage_orbit_integral hρ F.continuous.measurable (F.integrable ρ) hn).symm
    have he := tendsto_nhds_unique h₂ h₁
    rw [integral_const] at he
    have hr : ρ.real univ = (μ s).toReal := by simp [ρ,measureReal_def]
    rw [hr] at he
    rw [integral_smul_measure]
    exact he
  have hz : (μ s)*μ sᶜ = 0 := by
    have hh := congrArg (fun ν : Measure Ω => ν sᶜ) he
    change μ.restrict s sᶜ = (μ s • μ) sᶜ at hh
    rw [Measure.restrict_apply hs.compl,compl_inter_self,measure_empty,
      Measure.smul_apply,smul_eq_mul] at hh
    exact hh.symm
  have hc : sᶜᶜ ∈ ae μ := compl_mem_ae_iff.mpr ((mul_eq_zero.mp hz).resolve_left h0)
  exact Or.inl (by simpa only [compl_compl] using hc)

#print axioms ergodic_of_boundedContinuous_basin

end
end FOY
