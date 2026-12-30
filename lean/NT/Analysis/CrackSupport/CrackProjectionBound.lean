import NT.Analysis.CrackSupport.CrackLength

open Set Filter MeasureTheory
open scoped ENNReal Topology ContDiff Function

namespace MumfordShah
noncomputable section

private theorem horizontal_le_young (z : Plane) {r : ℝ} (hr : 0 < r) :
    |coordCLM 0 z| ≤ r*‖z‖ + (1/(2*r))*(‖z‖ - |coordCLM 1 z|) := by
  let u := ‖z‖
  let v := ‖z‖ - |coordCLM 1 z|
  have hv : 0 ≤ v := sub_nonneg.mpr (coord_abs_le_norm _ _)
  have hu : 0 ≤ u := norm_nonneg _
  have hC : 0 ≤ r*u + (1/(2*r))*v := by positivity
  apply (sq_le_sq₀ (abs_nonneg _) hC).mp
  apply (horizontal_sq_le_vertical_deficit z).trans
  change 2*u*v ≤ (r*u + (1/(2*r))*v)^2
  have h := sq_nonneg (r*u - (1/(2*r))*v)
  have he : (r*u + (1/(2*r))*v)^2 - 2*u*v = (r*u - (1/(2*r))*v)^2 := by
    field_simp [hr.ne']
    ring
  linarith only [h,he]

private theorem Arc.aemeasurable_speed_in_patch (γ : Arc) {A : Set Plane} (hA : MeasurableSet A) :
    AEMeasurable γ.speed (volume.restrict (γ.patchParameters A)) := by
  classical
  let D : Set ℝ := Ioo 0 1
  let g := D.piecewise (deriv γ.map) (fun _ => (0 : Plane))
  have hg : Measurable g := (γ.smoothInterior.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).measurable_piecewise
    continuousOn_const measurableSet_Ioo
  apply hg.norm.ennreal_ofReal.aemeasurable.congr
  filter_upwards [ae_restrict_mem (γ.patchParameters_measurable hA)] with t ht
  have he : g t = deriv γ.map t := by simp [g,show t ∈ D from ht.1]
  simp only [Arc.speed,he]

private theorem Arc.patch_horizontal_young (γ : Arc) {A : Set Plane} (hA : MeasurableSet A)
    {r : ℝ} (hr : 0<r) :
    (∫⁻ t in γ.patchParameters A, ENNReal.ofReal |coordCLM 0 (deriv γ.map t)|) ≤
      ENNReal.ofReal r * (∫⁻ t in γ.patchParameters A, γ.speed t) +
      ENNReal.ofReal (1/(2*r)) * ∫⁻ t in γ.patchParameters A, γ.projectionLoss 1 t := by
  have he (t : ℝ) : ENNReal.ofReal |coordCLM 0 (deriv γ.map t)| ≤
      ENNReal.ofReal r * γ.speed t + ENNReal.ofReal (1/(2*r)) * γ.projectionLoss 1 t := by
    unfold Arc.speed Arc.projectionLoss
    have hC : 0 ≤ (1 : ℝ)/(2*r) := by positivity
    rw [← ENNReal.ofReal_mul hr.le, ← ENNReal.ofReal_mul hC,
      ← ENNReal.ofReal_add (mul_nonneg hr.le (norm_nonneg _))
        (mul_nonneg hC (sub_nonneg.mpr (coord_abs_le_norm _ _)))]
    exact ENNReal.ofReal_le_ofReal (horizontal_le_young _ hr)
  have hm : AEMeasurable (fun t => ENNReal.ofReal r * γ.speed t) (volume.restrict (γ.patchParameters A)) :=
    (γ.aemeasurable_speed_in_patch hA).const_mul _
  calc
    _ ≤ ∫⁻ t in γ.patchParameters A, ENNReal.ofReal r * γ.speed t +
        ENNReal.ofReal (1/(2*r)) * γ.projectionLoss 1 t := lintegral_mono he
    _ = _ := by
      rw [lintegral_add_left' hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

/-- Quantitative control of the horizontal projection of the actual cracks
from their Euclidean length and their vertical tilt deficit, with any
positive Young parameter. Taking the parameter of order √Δ gives the
crack contribution to the paper's slice-transport estimate. -/
theorem CrackSystem.patch_horizontal_projection_bound (S : CrackSystem) {A : Set Plane}
    (hA : MeasurableSet A) (hAsq : A ⊆ unitSquare) {r : ℝ} (hr : 0<r) :
    (∫⁻ x, S.patchSectionCount A 0 x) ≤
      ENNReal.ofReal r * μH[1] (A ∩ S.cut) + ENNReal.ofReal (1/(2*r)) * S.patchTilt A 1 := by
  have h := (S.patch_coarea hA hAsq 0 (fun _ => 1) measurable_const).2
  simp only [one_mul,mul_one] at h
  rw [h]
  calc
    _ ≤ ∑' j, (ENNReal.ofReal r * (∫⁻ t in (S.arc j).patchParameters A, (S.arc j).speed t) +
        ENNReal.ofReal (1/(2*r)) * (∫⁻ t in (S.arc j).patchParameters A, (S.arc j).projectionLoss 1 t)) :=
      ENNReal.tsum_le_tsum fun j => (S.arc j).patch_horizontal_young hA hr
    _ = _ := by
      rw [ENNReal.tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ←S.patch_hausdorff_length hA hAsq]
      rfl

#print axioms CrackSystem.patch_horizontal_projection_bound

end
end MumfordShah
