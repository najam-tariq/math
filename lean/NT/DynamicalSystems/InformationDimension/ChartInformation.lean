import NT.DynamicalSystems.InformationDimension.StoppedPartition
import NT.DynamicalSystems.InformationDimension.MomentTransfer

open Set Filter Real MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory

namespace FOY
noncomputable section

/-- For a countable readout, zero-mass labels occur with probability zero. -/
theorem ae_readout_mass_pos {Ω J : Type*} [MeasurableSpace Ω] [Countable J]
    (μ : Measure Ω) [IsFiniteMeasure μ] (label : Ω → J) :
    ∀ᵐ x ∂μ, 0 < μ.real (fiber label (label x)) := by
  let S (j : J) : Set Ω := if μ (fiber label j) = 0 then fiber label j else ∅
  have hS (j : J) : μ (S j) = 0 := by
    by_cases h : μ (fiber label j) = 0 <;> simp [S,h]
  apply ae_iff.mpr
  refine measure_mono_null ?_ (measure_iUnion_null hS)
  intro x hx
  have hx' : ¬ 0 < μ.real (fiber label (label x)) := hx
  have hz : μ (fiber label (label x)) = 0 := by
    by_contra hn
    exact hx' (ENNReal.toReal_pos hn (measure_ne_top _ _))
  apply Set.mem_iUnion.mpr
  refine ⟨label x,?_⟩
  change x ∈ (if μ (fiber label (label x)) = 0 then fiber label (label x) else ∅)
  rw [if_pos hz]
  rfl

namespace Strips

variable (B : Strips)

def labelInformation (ε : ℝ) (j : ℤ × ℤ) : ℝ :=
  -log (B.chartLaw.real (fiber (B.label ε) j))

def chartInformation (ε : ℝ) : Address × ℝ → ℝ := B.labelInformation ε ∘ B.label ε

theorem chartInformation_measurable (ε : ℝ) : Measurable (B.chartInformation ε) :=
  Measurable.of_discrete.comp (B.label_measurable ε)

theorem chart_phase_ae : ∀ᵐ z ∂B.chartLaw, z.2 ∈ Ico (0:ℝ) 1 :=
  (measurePreserving_snd (μ := B.param.addressLaw) (ν := phaseLaw)).quasiMeasurePreserving.ae
    ae_phaseLaw

theorem chartInformation_memLp {ε : ℝ} (hε : 0<ε) (he : ε≤1) :
    MemLp (B.chartInformation ε) 2 B.chartLaw := by
  let C := 1/ε
  obtain ⟨K,hK⟩ := annular_cell_count (C := C) (by dsimp [C]; positivity)
  have hdiam (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) :
      |x-y| ≤ C*ε := by
    rw [show C*ε=1 by dsimp [C]; field_simp]
    exact abs_le.mpr ⟨by linarith only [hx.1,hy.2],by linarith only [hx.2,hy.1]⟩
  obtain ⟨T,hT,_⟩ := hK hε he (Icc (0:ℝ) 1) Subset.rfl hdiam
  let M := ∑ j ∈ T, |B.labelInformation ε j|
  apply MemLp.of_bound (B.chartInformation_measurable ε).aestronglyMeasurable M
  filter_upwards [B.chart_phase_ae] with z hz
  have hj : B.label ε z ∈ T := hT
    ⟨B.codedPoint z,⟨B.stableCode z.1,B.stableCode_mem _,z.2,hz,rfl⟩,rfl⟩
  change ‖B.labelInformation ε (B.label ε z)‖ ≤ M
  rw [Real.norm_eq_abs]
  exact Finset.single_le_sum (fun j _ => abs_nonneg (B.labelInformation ε j)) hj

def chartJ (t : ℝ) (z : Address × ℝ) : ℝ :=
  Params.walk B.param.info z.1 (B.param.stopTime t z.1)

def chartX (t : ℝ) : Address × ℝ → ℝ := B.param.stoppedCentered t ∘ Prod.fst

def chartS (t : ℝ) : Address × ℝ → ℝ := B.param.stoppedCost t ∘ Prod.fst

theorem chart_fst_preserving : MeasurePreserving Prod.fst B.chartLaw B.param.addressLaw :=
  measurePreserving_fst (μ := B.param.addressLaw) (ν := phaseLaw)

theorem chartJ_memLp (t : ℝ) : MemLp (B.chartJ t) 2 B.chartLaw := by
  obtain ⟨N,hN⟩ := B.param.hit_bound t
  have he : B.chartJ t = (fun x => B.param.stopped t B.param.info x N) ∘ Prod.fst :=
    funext (fun z => (B.param.stopped_eq_firstHit hN B.param.info z.1).symm)
  rw [he]
  exact ((B.param.stopped_past t B.param.info N).memLp _ 2).comp_measurePreserving
    B.chart_fst_preserving

theorem chartX_memLp (t : ℝ) : MemLp (B.chartX t) 2 B.chartLaw :=
  (B.param.stoppedCentered_memLp t).comp_measurePreserving B.chart_fst_preserving

theorem chartX_mean (t : ℝ) : (∫ z, B.chartX t z ∂B.chartLaw) = 0 := by
  have hm := B.param.stoppedCentered_memLp t
  have hh := integral_map B.chart_fst_preserving.measurable.aemeasurable
    (show AEStronglyMeasurable (B.param.stoppedCentered t)
      (B.chartLaw.map Prod.fst) from B.chart_fst_preserving.map_eq.symm ▸ hm.aestronglyMeasurable)
  rw [B.chart_fst_preserving.map_eq,(B.param.firstHit_moments t).2.1] at hh
  exact hh.symm

theorem chartX_var {t : ℝ} (ht : 0<t) :
    |Var[B.chartX t; B.chartLaw] - B.param.varianceRate*t| ≤
      B.param.varianceRate*max B.param.a₀ B.param.a₁ := by
  have hm := B.param.stoppedCentered_memLp t
  have hh := variance_map
    (show AEMeasurable (B.param.stoppedCentered t) (B.chartLaw.map Prod.fst) from
      B.chart_fst_preserving.map_eq.symm ▸ hm.aemeasurable)
    B.chart_fst_preserving.measurable.aemeasurable
  rw [B.chart_fst_preserving.map_eq] at hh
  change variance (B.param.stoppedCentered t) B.param.addressLaw =
    variance (B.chartX t) B.chartLaw at hh
  rw [← hh]
  exact B.param.firstHit_variance_rate ht

def chartCellError (C ε : ℝ) (z : Address × ℝ) : ℝ :=
  B.chartInformation ε z - (log (1/ε) + B.chartJ (stoppedScale C ε) z)

set_option maxHeartbeats 800000 in
theorem chartCellError_memLp {C ε : ℝ} (hε : 0<ε) (he : ε≤1) :
    MemLp (B.chartCellError C ε) 2 B.chartLaw := by
  change MemLp (B.chartInformation ε - ((fun _ : Address × ℝ => log (1/ε)) +
    B.chartJ (stoppedScale C ε))) 2 B.chartLaw
  exact (B.chartInformation_memLp hε he).sub
    ((memLp_const (log (1/ε))).add (B.chartJ_memLp (stoppedScale C ε)))

theorem chartCellError_ae_conditional {C ε : ℝ} (hC : 0<C) (hε : 0<ε)
    (hGap : sqrt 2 ≤ B.gap*C) {w : List Bool} (hw : B.Stops (stoppedScale C ε) w) :
    B.chartCellError C ε =ᵐ[B.cylinderLaw (addressCylinder w)]
      B.conditionalError (addressCylinder w) ε ∘ B.label ε := by
  letI := B.chartPart_conditional_probability w
  filter_upwards [B.cylinderLaw_ae (addressCylinder_measurable w),
    ae_readout_mass_pos (B.cylinderLaw (addressCylinder w)) (B.label ε)] with z hz hp
  have he := B.observed_information_eq hC hε hGap hw hz.1 hz.2 hp
  change B.chartInformation ε z = _ at he
  change B.chartInformation ε z - (log (1/ε) + B.chartJ (stoppedScale C ε) z) =
    -log ((B.cylinderLaw (addressCylinder w)).real (fiber (B.label ε) (B.label ε z))/ε)
  change B.chartInformation ε z =
    log (1/ε) + B.chartJ (stoppedScale C ε) z -
      log ((B.cylinderLaw (addressCylinder w)).real (fiber (B.label ε) (B.label ε z))/ε) at he
  rw [he]
  ring

theorem chartCellError_square {C : ℝ} (hC : 0<C) (hGap : sqrt 2 ≤ B.gap*C) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ {ε : ℝ}, 0<ε → ε≤1 →
      (∫ z, (B.chartCellError C ε z)^2 ∂B.chartLaw) ≤ V := by
  obtain ⟨L,V,hL,hV,hE⟩ := B.actual_cylinder_error hC
  refine ⟨V,hV,fun {ε} hε he => ?_⟩
  obtain ⟨N,hN⟩ := B.param.hit_bound (stoppedScale C ε)
  rw [B.chartLaw_conditional_integral hN (B.chartCellError_memLp hε he).integrable_sq]
  calc
    _ ≤ ∑ w ∈ B.stoppedWords (stoppedScale C ε) N, B.chartLaw.real (chartPart w)*V := by
      apply Finset.sum_le_sum
      intro w hw
      apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
      have hstop := B.stops_of_mem_stoppedWords hw
      rw [integral_congr_ae ((B.chartCellError_ae_conditional hC hε hGap hstop).mono
        fun z hz => congrArg (·^2) hz)]
      exact (hE hε he hstop).2.1
    _ = V := by rw [← Finset.sum_mul,B.chartPart_real_sum hN,one_mul]

#print axioms Strips.chartX_var
#print axioms Strips.chartCellError_square

end Strips
end
end FOY
