import NT.DynamicalSystems.InformationDimension.ChartStationary
import NT.DynamicalSystems.InformationDimension.PhysicalErgodicity
import NT.DynamicalSystems.InformationDimension.GeometricBaker

open Set Filter Real MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal

namespace FOY
noncomputable section
namespace Strips

variable (B : Strips)

theorem positionLaw_integral_chart (F : ℝ × ℝ → ℝ) (hF : Continuous F) :
    (∫ y, F y ∂B.positionLaw) = ∫ z, F (B.addressPhasePoint z) ∂B.chartLaw :=
  integral_map B.addressPhasePoint_measurable.aemeasurable hF.measurable.aestronglyMeasurable

theorem positionLaw_ae_orbit (F : ℝ × ℝ → ℝ) (hF : Continuous F) :
    ∀ᵐ y ∂B.positionLaw, Tendsto (finiteAverage (fun n => F ((B.chartStep^[n]) y))) atTop
      (𝓝 (∫ y, F y ∂B.positionLaw)) := by
  rw [B.positionLaw_integral_chart F hF,positionLaw,
    ae_map_iff B.addressPhasePoint_measurable.aemeasurable
      (measurableSet_tendsto _ (measurable_finiteAverage_orbit B.chartStep_measurable hF.measurable))]
  have h := (measurePreserving_snd (μ := B.param.addressLaw) (ν := phaseLaw)).quasiMeasurePreserving.ae
    B.physical_chart_basin
  exact h.mono (fun z hz => hz (B.stableCode z.1) (B.stableCode_mem z.1) F hF)

theorem positionLaw_ergodic : Ergodic B.chartStep B.positionLaw :=
  ergodic_of_boundedContinuous_basin B.positionLaw_preserving
    (fun F => B.positionLaw_ae_orbit F F.continuous)

theorem annularLaw_position : B.annularLaw = B.positionLaw.map polarPoint := by
  rw [positionLaw,Measure.map_map polarPoint_continuous.measurable B.addressPhasePoint_measurable]
  exact B.annularLaw_eq_chart_push

namespace InteriorPlacement

variable {B}

theorem upper_strict (H : B.InteriorPlacement) (b : Bool) : B.offset b+B.scale b<1 := by
  have h := H.between
  have ht := H.cd.trans H.upper
  change B.offset (!H.left) < 1 at ht
  have hu : B.offset H.left+B.scale H.left<1 := h.trans ht
  cases b <;> cases he : H.left <;> first
    | simpa [he] using hu
    | simpa [he] using H.upper

theorem codedStable_halfOpen (H : B.InteriorPlacement) (a : Address) :
    B.stableCode a ∈ Ico (0:ℝ) 1 := by
  refine ⟨(B.stableCode_mem _).1,?_⟩
  rw [B.stableCode_decomp 1]
  change B.offset (a 0)+B.scale (a 0)*B.stableCode (tailAddress 1 a) < 1
  exact (add_le_add le_rfl (mul_le_of_le_one_right (B.scale_pos _).le
    (B.stableCode_mem _).2)).trans_lt (H.upper_strict _)

theorem positionLaw_ae_halfOpenTrap (H : B.InteriorPlacement) :
    ∀ᵐ z ∂B.positionLaw, z∈halfOpenTrap := by
  have hs : MeasurableSet halfOpenTrap := measurableSet_Ico.prod measurableSet_Ico
  rw [positionLaw,ae_map_iff (p := fun z => z ∈ halfOpenTrap) B.addressPhasePoint_measurable.aemeasurable hs]
  exact B.chartMeasure_phase_ae.mono (fun z hz => ⟨H.codedStable_halfOpen z.1,hz⟩)

theorem planarBaker_preserving (H : B.InteriorPlacement) :
    MeasurePreserving H.planarBaker B.annularLaw B.annularLaw := by
  refine ⟨H.planarBaker_measurable,?_⟩
  rw [B.annularLaw_position,Measure.map_map H.planarBaker_measurable polarPoint_continuous.measurable]
  have he : (H.planarBaker ∘ polarPoint) =ᵐ[B.positionLaw] (polarPoint ∘ B.chartStep) :=
    H.positionLaw_ae_halfOpenTrap.mono (fun _ hz => H.planarBaker_on_trap hz)
  rw [Measure.map_congr he,← Measure.map_map polarPoint_continuous.measurable B.chartStep_measurable,
    B.positionLaw_preserving.map_eq]

theorem annularLaw_ae_orbit (H : B.InteriorPlacement) (F : ℂ → ℝ) (hF : Continuous F) :
    ∀ᵐ z ∂B.annularLaw, Tendsto
      (finiteAverage (fun n => F ((H.planarBaker^[n]) z))) atTop (𝓝 (∫ z, F z ∂B.annularLaw)) := by
  have hI : (∫ z, F z ∂B.annularLaw) = ∫ x, (F ∘ polarPoint) x ∂B.positionLaw := by
    rw [B.annularLaw_position]
    exact integral_map polarPoint_continuous.measurable.aemeasurable hF.measurable.aestronglyMeasurable
  rw [hI,B.annularLaw_position,
    ae_map_iff polarPoint_continuous.measurable.aemeasurable
      (measurableSet_tendsto _ (measurable_finiteAverage_orbit H.planarBaker_measurable hF.measurable))]
  filter_upwards [H.positionLaw_ae_halfOpenTrap,
    B.positionLaw_ae_orbit (F ∘ polarPoint) (hF.comp polarPoint_continuous)] with y hy h
  apply h.congr
  intro n
  unfold finiteAverage
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change F (polarPoint ((B.chartStep^[j]) y)) = F ((H.planarBaker^[j]) (polarPoint y))
  rw [H.planarBaker_iterate_on_trap hy]

theorem planarBaker_ergodic (H : B.InteriorPlacement) :
    Ergodic H.planarBaker B.annularLaw :=
  ergodic_of_boundedContinuous_basin H.planarBaker_preserving
    (fun F => H.annularLaw_ae_orbit F F.continuous)

#print axioms planarBaker_ergodic

end InteriorPlacement
end Strips
end
end FOY
