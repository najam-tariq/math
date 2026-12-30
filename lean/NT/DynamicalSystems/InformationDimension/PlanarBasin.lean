import NT.DynamicalSystems.InformationDimension.PhysicalBasin
import NT.DynamicalSystems.InformationDimension.PlanarBaker

open Set Filter Real MeasureTheory MeasureTheory.Measure
open scoped Topology ENNReal NNReal MeasureTheory

namespace FOY
noncomputable section

def polarPoint (z : ℝ × ℝ) : ℂ := annularPoint z.1 z.2

theorem polarPoint_continuous : Continuous polarPoint := by
  unfold polarPoint annularPoint ray
  fun_prop

theorem polarPoint_lipschitzOn_trap :
    LipschitzOnWith (⟨1+8*π,by positivity⟩ : ℝ≥0) polarPoint Strips.trap := by
  apply lipschitzOnWith_iff_dist_le_mul.mpr
  intro z hz w hw
  rw [dist_eq_norm,Prod.dist_eq,Real.dist_eq,Real.dist_eq]
  change ‖annularPoint z.1 z.2-annularPoint w.1 w.2‖ ≤
    (1+8*π)*max |z.1-w.1| |z.2-w.2|
  apply (annular_diameter hw.1 _ _).trans
  have h₁ := le_max_left |z.1-w.1| |z.2-w.2|
  have h₂ := le_max_right |z.1-w.1| |z.2-w.2|
  rw [add_mul,one_mul]
  exact add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by positivity))

theorem polarImage_null_of_chart_null {S : Set (ℝ × ℝ)} (hS : S ⊆ Strips.trap)
    (hNull : volume S = 0) : volume (polarPoint '' S) = 0 := by
  have hLip := Complex.lipschitz_equivRealProd.comp_lipschitzOnWith
    (polarPoint_lipschitzOn_trap.mono hS)
  have h := hLip.hausdorffMeasure_image_le (by norm_num : (0:ℝ) ≤ 2)
  simp only [hausdorffMeasure_prod_real,hNull,mul_zero] at h
  have he : Complex.equivRealProd '' (polarPoint '' S) =
      (Complex.equivRealProd ∘ polarPoint) '' S := by rw [Set.image_comp]
  rw [← he] at h
  let e := Complex.equivRealProdCLM.toHomeomorph.toMeasurableEquiv
  have hE : Measure.map e (volume : Measure ℂ) = volume :=
    Complex.volume_preserving_equiv_real_prod.map_eq
  have hQ : volume (Complex.equivRealProd '' (polarPoint '' S)) = volume (polarPoint '' S) := by
    change volume (e '' (polarPoint '' S)) = _
    rw [← hE,e.map_apply,Set.preimage_image_eq _ e.injective]
  rw [hQ] at h
  exact nonpos_iff_eq_zero.mp h

def openAnnulus : Set ℂ := {z | 1<‖z‖ ∧ ‖z‖<2}

theorem openAnnulus_open : IsOpen openAnnulus :=
  (isOpen_lt continuous_const continuous_norm).inter
    (isOpen_lt continuous_norm continuous_const)

theorem openAnnulus_volume_pos : 0 < volume openAnnulus := by
  refine openAnnulus_open.measure_pos volume ⟨(3/2:ℝ),?_⟩
  simp [openAnnulus,Complex.norm_real,Real.norm_eq_abs]
  <;> norm_num

namespace Strips

variable (B : Strips)

theorem annularLaw_eq_chart_push :
    B.annularLaw = B.chartLaw.map (polarPoint ∘ B.addressPhasePoint) :=
  B.annularLaw_from_addressLaw

theorem annularLaw_integral_eq_chart (F : ℂ → ℝ) (hF : Continuous F) :
    (∫ z, F z ∂B.annularLaw) =
      ∫ z, F (polarPoint (B.addressPhasePoint z)) ∂B.chartLaw := by
  rw [B.annularLaw_eq_chart_push]
  exact integral_map
    (polarPoint_continuous.measurable.comp B.addressPhasePoint_measurable).aemeasurable
    hF.measurable.aestronglyMeasurable

namespace InteriorPlacement

variable {B}

theorem planarBaker_iterate_on_trap (H : B.InteriorPlacement) {z : ℝ × ℝ}
    (hz : z ∈ halfOpenTrap) (n : ℕ) :
    (H.planarBaker^[n]) (polarPoint z) = polarPoint ((B.chartStep^[n]) z) := by
  have hm (n : ℕ) : (B.chartStep^[n]) z ∈ halfOpenTrap := by
    induction n with
    | zero => exact hz
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact B.chartStep_halfOpen_mem ih
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih]
    exact H.planarBaker_on_trap (hm n)

/-- The coded annular measure is attained by continuous time averages
from Lebesgue-almost every initial point of a positive-area open annulus. -/
theorem planar_physical_basin (H : B.InteriorPlacement) :
    ∀ᵐ z ∂(volume : Measure ℂ).restrict openAnnulus, ∀ F : ℂ → ℝ, Continuous F →
      Tendsto (finiteAverage (fun n => F ((H.planarBaker^[n]) z))) atTop
        (𝓝 (∫ w, F w ∂B.annularLaw)) := by
  let Good (θ : ℝ) := ∀ x ∈ Icc (0:ℝ) 1, ∀ F : ℝ × ℝ → ℝ, Continuous F →
    Tendsto (finiteAverage (fun n => F ((B.chartStep^[n]) (x,θ)))) atTop
      (𝓝 (∫ z, F (B.addressPhasePoint z) ∂B.chartLaw))
  let S := Icc (0:ℝ) 1 ×ˢ ({θ | ¬ Good θ} ∩ Ico 0 1)
  have hphase : phaseLaw {θ | ¬ Good θ} = 0 := ae_iff.mp B.physical_chart_basin
  have hzero : volume ({θ | ¬ Good θ} ∩ Ico 0 1) = 0 := by
    rw [phaseLaw,Measure.restrict_apply' measurableSet_Ico] at hphase
    exact hphase
  have hprod : (volume : Measure (ℝ × ℝ)) S = 0 := by
    change ((volume : Measure ℝ).prod volume) (Icc (0:ℝ) 1 ×ˢ _) = 0
    rw [prod_prod,hzero,mul_zero]
  have hS : S ⊆ trap := fun _ hz => ⟨hz.1,hz.2.2⟩
  have hN := polarImage_null_of_chart_null hS hprod
  have hN' : (volume : Measure ℂ).restrict openAnnulus (polarPoint '' S) = 0 :=
    nonpos_iff_eq_zero.mp ((Measure.restrict_le_self (μ := (volume : Measure ℂ))
      (s := openAnnulus) (polarPoint '' S)).trans_eq hN)
  have hgood : ∀ᵐ z ∂(volume : Measure ℂ).restrict openAnnulus, z ∉ polarPoint '' S :=
    measure_eq_zero_iff_ae_notMem.mp hN'
  filter_upwards [ae_restrict_mem openAnnulus_open.measurableSet,hgood] with z hz hz' F hF
  have hr : polarRead z ∈ halfOpenTrap := by
    have h₁ : 1<‖z‖ := hz.1
    have h₂ : ‖z‖<2 := hz.2
    exact ⟨⟨by change 0≤‖z‖-1; linarith only [h₁],by change ‖z‖-1<1; linarith only [h₂]⟩,
      normalizedAngle_mem z⟩
  have hθ : Good (polarRead z).2 := by
    by_contra hn
    exact hz' ⟨polarRead z,⟨⟨hr.1.1, hr.1.2.le⟩, hn, hr.2⟩,polarRead_right z⟩
  have ht := hθ (polarRead z).1 ⟨hr.1.1,hr.1.2.le⟩ (F ∘ polarPoint)
    (hF.comp polarPoint_continuous)
  rw [B.annularLaw_integral_eq_chart F hF]
  apply ht.congr
  intro n
  unfold finiteAverage
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change F (polarPoint ((B.chartStep^[j]) (polarRead z))) = F ((H.planarBaker^[j]) z)
  rw [← H.planarBaker_iterate_on_trap hr,show polarPoint (polarRead z)=z from polarRead_right z]

#print axioms planar_physical_basin

end InteriorPlacement
end Strips
end
end FOY
