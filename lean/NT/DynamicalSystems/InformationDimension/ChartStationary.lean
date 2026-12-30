import NT.DynamicalSystems.InformationDimension.PhysicalBasin

open Set Filter Real MeasureTheory MeasureTheory.Measure
open scoped Topology BigOperators ENNReal

namespace FOY
noncomputable section
namespace Strips

variable (B : Strips)

def codedAdvance (z : Address × ℝ) : Address × ℝ :=
  (prependDigit (B.param.phaseBranch z.2) z.1,B.param.phaseAdvance z.2)

theorem codedAdvance_position (z : Address × ℝ) :
    B.addressPhasePoint (B.codedAdvance z) = B.chartStep (B.addressPhasePoint z) :=
  (B.chartStep_coding z.1 z.2).symm

theorem codedAdvance_phase_mem (z : Address × ℝ) (hz : z.2∈Ico (0:ℝ) 1) :
    (B.codedAdvance z).2 ∈ Ico (0:ℝ) 1 := B.param.phaseAdvance_mem hz

theorem codedAdvance_cylinder (u v : List Bool) (hu : u ≠ []) :
    B.codedAdvance ⁻¹' B.pairCylinder (u,v) =
      addressCylinder u.tail ×ˢ (B.param.phaseAddress ⁻¹' addressCylinder (u.headD false::v)) := by
  cases u with
  | nil => exact (hu rfl).elim
  | cons a u =>
    ext z
    change
      (prefixWord (u.length+1) (prependDigit (B.param.phaseBranch z.2) z.1) = a::u ∧
        prefixWord v.length (B.param.phaseAddress (B.param.phaseAdvance z.2)) = v) ↔
      (prefixWord u.length z.1=u ∧
        prefixWord (v.length+1) (B.param.phaseAddress z.2)=a::v)
    simp only [prefixWord,tail_prependDigit,prependDigit,List.cons.injEq,B.param.phaseAddress_tail]
    change ((B.param.phaseBranch z.2 = a ∧ prefixWord u.length z.1=u) ∧
      prefixWord v.length (B.param.phaseAddress (B.param.phaseAdvance z.2))=v) ↔ _
    tauto

theorem codedAdvance_preserves_pair_mass (u v : List Bool) (hu : u ≠ []) :
    B.chartLaw.real (B.codedAdvance ⁻¹' B.pairCylinder (u,v)) =
      B.chartLaw.real (B.pairCylinder (u,v)) := by
  cases u with
  | nil => exact (hu rfl).elim
  | cons a u =>
    rw [B.codedAdvance_cylinder _ _ (by simp)]
    change B.chartLaw.real (B.pairCylinder (u,a::v)) = B.chartLaw.real (B.pairCylinder (a::u,v))
    rw [B.pairCylinder_mass,B.pairCylinder_mass]
    simp only [wordPairConcat,B.param.cylinderMass_append,B.param.cylinderMass_reverse]
    have h (w : List Bool) : B.param.addressLaw.real (addressCylinder (a::w)) =
        B.param.addressLaw.real (addressCylinder [a])*B.param.addressLaw.real (addressCylinder w) :=
      B.param.cylinderMass_append [a] w
    rw [h u,h v]
    ring

theorem codedAdvance_truncated_integral (m : ℕ) (hm : 0 < m) (F : ℝ × ℝ → ℝ) :
    (∫ z, F (B.truncatedPoint m (B.codedAdvance z)) ∂B.chartLaw) =
      ∫ z, F (B.truncatedPoint m z) ∂B.chartLaw := by
  simp_rw [B.truncated_readout_sum m F]
  have he (uv : List Bool × List Bool) :
      (fun z => (B.pairCylinder uv).indicator (fun _ => F (B.pairRepresentative uv))
          (B.codedAdvance z)) =
        (B.codedAdvance ⁻¹' B.pairCylinder uv).indicator (fun _ => F (B.pairRepresentative uv)) := by
    funext z
    rfl
  have measurable_old (uv : List Bool × List Bool) (huv : uv ∈ wordPairs m) :
      MeasurableSet (B.codedAdvance ⁻¹' B.pairCylinder uv) := by
    have h : uv.1 ≠ [] := List.length_pos_iff.mp (by rw [(wordPairs_lengths huv).1]; exact hm)
    change MeasurableSet (B.codedAdvance ⁻¹' B.pairCylinder (uv.1,uv.2))
    rw [B.codedAdvance_cylinder _ _ h]
    exact B.pairCylinder_measurable (uv.1.tail,uv.1.headD false::uv.2)
  simp_rw [fun uv z => congrFun (he uv) z]
  rw [integral_finset_sum _ (fun uv huv => (integrable_const _).indicator (measurable_old uv huv)),
    integral_finset_sum _ (fun uv _ => (integrable_const _).indicator (B.pairCylinder_measurable uv))]
  apply Finset.sum_congr rfl
  intro uv huv
  rw [integral_indicator (measurable_old uv huv), integral_indicator (B.pairCylinder_measurable uv),
    setIntegral_const,setIntegral_const]
  have h : uv.1 ≠ [] := List.length_pos_iff.mp (by rw [(wordPairs_lengths huv).1]; exact hm)
  rw [B.codedAdvance_preserves_pair_mass uv.1 uv.2 h]

def positionLaw : Measure (ℝ × ℝ) := B.chartLaw.map B.addressPhasePoint

instance : IsProbabilityMeasure B.positionLaw :=
  isProbabilityMeasure_map B.addressPhasePoint_measurable.aemeasurable

theorem codedAdvance_measurable : Measurable B.codedAdvance := by
  unfold codedAdvance
  apply Measurable.prodMk _ (B.param.phaseAdvance_measurable.comp measurable_snd)
  apply measurable_pi_iff.mpr
  intro n
  cases n with
  | zero =>
    exact B.param.phaseBranch_measurable.comp measurable_snd
  | succ n =>
    exact (measurable_pi_apply n).comp measurable_fst

theorem chart_truncated_integral_close (F : ℝ × ℝ → ℝ) (hF : Continuous F)
    {δ η : ℝ}
    (hU : ∀ x∈trapClosure, ∀ y∈trapClosure, dist x y≤δ → dist (F x) (F y)≤η)
    (m : ℕ) (hm : max (B.ratio^m) (B.param.phaseRatio^m) ≤ δ)
    (g : Address × ℝ → Address × ℝ) (hg : Measurable g)
    (hθ : ∀ᵐ z ∂B.chartLaw, (g z).2∈Ico (0:ℝ) 1) :
    |(∫ z, F (B.addressPhasePoint (g z)) ∂B.chartLaw) -
      (∫ z, F (B.truncatedPoint m (g z)) ∂B.chartLaw)| ≤ η := by
  obtain ⟨M,hM⟩ := (trapClosure_compact.image hF.norm).bddAbove
  have hb (x : ℝ × ℝ) (hx : x∈trap) : ‖F x‖ ≤ M :=
    hM ⟨x,trap_subset_trapClosure hx,rfl⟩
  have hFi : Integrable (fun z => F (B.addressPhasePoint (g z))) B.chartLaw := by
    apply (integrable_const M).mono'
      ((hF.measurable.comp (B.addressPhasePoint_measurable.comp hg)).aestronglyMeasurable)
    exact hθ.mono (fun _ hz => hb _ (B.addressPhasePoint_mem hz))
  have hGi : Integrable (fun z => F (B.truncatedPoint m (g z))) B.chartLaw := by
    apply (integrable_const M).mono' (((B.truncated_readout_measurable m F).comp hg).aestronglyMeasurable)
    exact hθ.mono (fun z hz => hb _ (B.truncatedPoint_mem m (g z) hz))
  rw [← integral_sub hFi hGi]
  refine abs_integral_le_integral_abs.trans ?_
  have hf : ∀ᵐ z ∂B.chartLaw, |F (B.addressPhasePoint (g z))-F (B.truncatedPoint m (g z))|≤η := by
    filter_upwards [hθ] with z hz
    rw [← Real.dist_eq]
    exact hU _ (trap_subset_trapClosure (B.addressPhasePoint_mem hz)) _
      (trap_subset_trapClosure (B.truncatedPoint_mem m (g z) hz))
      ((B.truncatedPoint_error m (g z) hz).trans hm)
  simpa [integral_const,probReal_univ] using
    (integral_mono_ae (hFi.sub hGi).abs (integrable_const η) hf)

theorem positionLaw_preserving : MeasurePreserving B.chartStep B.positionLaw B.positionLaw := by
  refine ⟨B.chartStep_measurable,?_⟩
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro F
  have hF : Continuous (fun z => F z) := F.continuous
  have he₁ : (∫ z, F z ∂B.positionLaw.map B.chartStep) =
      ∫ z, F (B.addressPhasePoint (B.codedAdvance z)) ∂B.chartLaw := by
    rw [positionLaw,Measure.map_map B.chartStep_measurable B.addressPhasePoint_measurable,
      integral_map (B.chartStep_measurable.comp B.addressPhasePoint_measurable).aemeasurable
        hF.measurable.aestronglyMeasurable]
    simp only [Function.comp_apply,B.codedAdvance_position]
  have he₂ : (∫ z, F z ∂B.positionLaw) = ∫ z, F (B.addressPhasePoint z) ∂B.chartLaw :=
    integral_map B.addressPhasePoint_measurable.aemeasurable hF.measurable.aestronglyMeasurable
  rw [he₁,he₂]
  apply sub_eq_zero.mp
  apply abs_eq_zero.mp
  apply le_antisymm _ (abs_nonneg _)
  by_contra! hpos
  let η : ℝ := |(∫ z, F (B.addressPhasePoint (B.codedAdvance z)) ∂B.chartLaw) -
    (∫ z, F (B.addressPhasePoint z) ∂B.chartLaw)|/3
  have hη : 0<η := by dsimp [η]; positivity
  obtain ⟨δ,hδ,hU⟩ := (Metric.uniformContinuousOn_iff_le.mp
    (trapClosure_compact.uniformContinuousOn_of_continuous hF.continuousOn)) η hη
  obtain ⟨m,hm,herr⟩ := ((eventually_gt_atTop (0:ℕ)).and
    (B.orbitUniformError_tendsto.eventually (gt_mem_nhds hδ))).exists
  have hmax : max (B.ratio^m) (B.param.phaseRatio^m) ≤ δ := by
    have hz : 0≤B.ratio^m := pow_nonneg B.ratio_pos.le _
    exact (le_add_of_nonneg_left hz).trans herr.le
  have h₁ := B.chart_truncated_integral_close _ hF hU m hmax B.codedAdvance
    B.codedAdvance_measurable (B.chartMeasure_phase_ae.mono B.codedAdvance_phase_mem)
  have h₂ := B.chart_truncated_integral_close _ hF hU m hmax id measurable_id B.chartMeasure_phase_ae
  change |(∫ z, F (B.addressPhasePoint z) ∂B.chartLaw)-
    (∫ z, F (B.truncatedPoint m z) ∂B.chartLaw)| ≤ η at h₂
  rw [B.codedAdvance_truncated_integral m hm] at h₁
  have he := dist_triangle (∫ z, F (B.addressPhasePoint (B.codedAdvance z)) ∂B.chartLaw)
    (∫ z, F (B.truncatedPoint m z) ∂B.chartLaw) (∫ z, F (B.addressPhasePoint z) ∂B.chartLaw)
  simp only [Real.dist_eq] at he
  rw [abs_sub_comm] at h₂
  dsimp [η] at h₁ h₂
  linarith only [he,h₁,h₂,hpos]

#print axioms Strips.positionLaw_preserving

end Strips
end
end FOY
