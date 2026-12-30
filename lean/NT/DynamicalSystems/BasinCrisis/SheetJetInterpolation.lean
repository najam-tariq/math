import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Basic

namespace BasinCrisis

open Set

section

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A finite-difference interpolation estimate. Uniformly small
functions with controlled derivative Lipschitz constant have small
first derivatives, with an explicit free step length. -/
theorem sheet_jet_interpolate {f : E → F} {Df : E → E →L[ℝ] F} {δ L r : ℝ}
    (hf : ∀ x, HasFDerivAt f (Df x) x) (hδ : ∀ x, ‖f x‖ ≤ δ)
    (hL : ∀ x y, ‖Df x-Df y‖ ≤ L*‖x-y‖) (hL₀ : 0 ≤ L) (hr : 0 < r) (x : E) :
    ‖Df x‖ ≤ 2*δ/r+L*r := by
  have hδ₀ := (norm_nonneg (f x)).trans (hδ x)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro u hu
  let g (t : ℝ) := f (x+t • u)-t • Df x u
  let dg (t : ℝ) := (Df (x+t • u)-Df x) u
  have hg (t : ℝ) : HasDerivAt g (dg t) t := by
    have hline : HasDerivAt (fun a : ℝ => x+a • u) u t := by
      simpa only [id_eq,one_smul] using (((hasDerivAt_id t).smul_const u).const_add x)
    have hsec : HasDerivAt (fun a : ℝ => a • Df x u) (Df x u) t := by
      simpa only [id_eq,one_smul] using (hasDerivAt_id t).smul_const (Df x u)
    exact ((hf (x+t • u)).comp_hasDerivAt t hline).sub hsec
  have hdg (t : ℝ) (ht : t ∈ Icc 0 r) : ‖dg t‖ ≤ L*r := by
    have hb := (Df (x+t • u)-Df x).le_opNorm u
    rw [hu,mul_one] at hb
    refine (hb.trans (hL (x+t • u) x)).trans ?_
    rw [add_sub_cancel_left,norm_smul,hu,mul_one,Real.norm_eq_abs,abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_left ht.2 hL₀
  have hM := (convex_Icc (0:ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun t _ => (hg t).hasDerivWithinAt) hdg (show (0:ℝ) ∈ Icc 0 r from ⟨le_rfl,hr.le⟩)
    (show r ∈ Icc 0 r from ⟨hr.le,le_rfl⟩)
  have hW : ‖f (x+r • u)-f x-r • Df x u‖ ≤ (L*r)*r := by
    have he : g r-g 0=f (x+r • u)-f x-r • Df x u := by unfold g; simp only [zero_smul,add_zero,sub_zero]; abel
    rwa [he,sub_zero,Real.norm_of_nonneg hr.le] at hM
  have hF : ‖f (x+r • u)-f x‖ ≤ 2*δ := ((norm_sub_le _ _).trans (add_le_add (hδ _) (hδ _))).trans_eq (by ring)
  have hV₀ : ‖r • Df x u‖ ≤ 2*δ+(L*r)*r := by
    have he : r • Df x u =
        (f (x+r • u)-f x)-(f (x+r • u)-f x-r • Df x u) := by abel
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add hF hW)
  have hV : r*‖Df x u‖ ≤ 2*δ+(L*r)*r := by
    simpa only [norm_smul,Real.norm_of_nonneg hr.le] using hV₀
  calc
    _ ≤ (2*δ+(L*r)*r)/r := (le_div_iff₀ hr).2 (by simpa only [mul_comm ‖Df x u‖ r] using hV)
    _ = _ := by field_simp

end

#print axioms sheet_jet_interpolate

end BasinCrisis
