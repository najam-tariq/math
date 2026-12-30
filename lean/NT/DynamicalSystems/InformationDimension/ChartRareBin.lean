import NT.DynamicalSystems.InformationDimension.ChartInformation
import NT.DynamicalSystems.InformationDimension.RoundedAddress

open Set Filter Real MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators ENNReal

namespace FOY
noncomputable section
namespace Strips

variable (B : Strips)

theorem chartJ_constant_on_part {t : ℝ} {w : List Bool}
    (hw : B.Stops t w) {u v : Address × ℝ} (hu : u ∈ chartPart w) (hv : v ∈ chartPart w) :
    B.chartJ t u = B.chartJ t v := by
  dsimp only [chartJ]
  rw [B.stopTime_of_addressCylinder hw hu.1, B.stopTime_of_addressCylinder hw hv.1]
  apply Params.walk_past B.param.info w.length
  intro i hi
  have hu' : prefixWord w.length u.1 = w := hu.1
  have hv' : prefixWord w.length v.1 = w := hv.1
  have hgu := prefixWord_getElem w.length u.1 i ((prefixWord_length _ _).symm ▸ hi)
  have hgv := prefixWord_getElem w.length v.1 i ((prefixWord_length _ _).symm ▸ hi)
  rw [← hgu, ← hgv]
  congr 1
  exact hu'.trans hv'.symm

/-- If the stopping statistic equals (J) on an address event, then the
actual grid information hits the (J)-centred bin with at least half of
the mass of that event. No assumption is made about the probability of
the bin in the unconditioned grid law. -/
theorem chart_bin_lower_of_event {C : ℝ} (hC : 0<C) (hGap : sqrt 2 ≤ B.gap*C) :
    ∃ L : ℝ, 0 < L ∧ ∀ {ε : ℝ}, 0<ε → ε≤1 → ∀ (A : Set Address) (J : ℝ),
      (∀ x ∈ A, Params.walk B.param.info x (B.param.stopTime (stoppedScale C ε) x)=J) →
      B.chartLaw.real (A ×ˢ (Set.univ : Set ℝ))/2 ≤
        B.chartLaw.real (B.chartInformation ε ⁻¹'
          Icc (log (1/ε)+J-log (3*sqrt 2)) (log (1/ε)+J+L)) := by
  obtain ⟨L,V,hL,hV,hE⟩ := B.actual_cylinder_error hC
  refine ⟨L,hL,fun {ε} hε hε₁ A J hJ => ?_⟩
  let t := stoppedScale C ε
  let E : Set (Address × ℝ) := A ×ˢ univ
  let D := B.chartInformation ε ⁻¹' Icc (log (1/ε)+J-log (3*sqrt 2)) (log (1/ε)+J+L)
  change B.chartLaw.real E / 2 ≤ B.chartLaw.real D
  obtain ⟨N,hN⟩ := B.param.hit_bound t
  rw [B.chartLaw_conditional_mass E hN,B.chartLaw_conditional_mass D hN,Finset.sum_div]
  apply Finset.sum_le_sum
  intro w hw
  let μ := B.cylinderLaw (addressCylinder w)
  letI : IsProbabilityMeasure μ := B.chartPart_conditional_probability w
  have hstop := B.stops_of_mem_stoppedWords hw
  have hμ : ∀ᵐ z ∂μ, z ∈ chartPart w :=
    (B.cylinderLaw_ae (addressCylinder_measurable w)).mono (fun _ hz => ⟨hz.1,mem_univ _⟩)
  rw [mul_div_assoc]
  apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
  by_cases hs : (E ∩ chartPart w).Nonempty
  · obtain ⟨v,hvA,hvw⟩ := hs
    have hval : B.chartJ t v = J := hJ v.1 hvA.1
    have heq := B.chartCellError_ae_conditional hC hε hGap hstop
    have hlocal := (hE hε hε₁ hstop).1
    let good := (B.conditionalError (addressCylinder w) ε ∘ B.label ε) ⁻¹'
      Icc (-log (3*sqrt 2)) L
    have hmono : good ≤ᵐ[μ] D := by
      filter_upwards [hμ,heq] with z hz he
      intro hg
      have ha := B.chartJ_constant_on_part hstop hz hvw
      rw [hval] at ha
      change B.chartInformation ε z - (log (1/ε)+B.chartJ t z) =
        B.conditionalError (addressCylinder w) ε (B.label ε z) at he
      have hlo : -log (3*sqrt 2) ≤ B.conditionalError (addressCylinder w) ε (B.label ε z) := hg.1
      have hhi : B.conditionalError (addressCylinder w) ε (B.label ε z) ≤ L := hg.2
      change B.chartInformation ε z ∈ Icc _ _
      exact ⟨by linarith only [ha,he,hlo],by linarith only [ha,he,hhi]⟩
    have hle : μ.real good ≤ μ.real D := (ENNReal.toReal_le_toReal
      (measure_ne_top _ _) (measure_ne_top _ _)).mpr (measure_mono_ae hmono)
    have hle' : μ.real E ≤ 1 := measureReal_le_one
    exact (div_le_div_of_nonneg_right hle' (by norm_num)).trans (hlocal.trans hle)
  · have he : μ E = 0 := measure_eq_zero_iff_ae_notMem.mpr
      (hμ.mono (fun z hz hz' => hs ⟨z,hz',hz⟩))
    have hz : μ.real E = 0 := by simp [measureReal_def,he]
    change μ.real E / 2 ≤ μ.real D
    rw [hz,zero_div]
    exact measureReal_nonneg

#print axioms Strips.chart_bin_lower_of_event

end Strips
end
end FOY
