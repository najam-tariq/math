import NT.GeometryAndTopology.LengthContinuation.LengthChart
import Mathlib.Analysis.Complex.UpperHalfPlane.Metric

namespace FGLength

open Matrix Complex Set
open scoped MatrixGroups UpperHalfPlane

noncomputable section

def diagReal (a : ℝ) (ha : a≠0) : SL(2,ℝ) :=
  ⟨!![a,0;0,a⁻¹], by simp [det_fin_two_of,ha]⟩

def positiveSquare (a : ℝ) (ha : 0<a) : {x : ℝ // 0<x} :=
  ⟨a^2,pow_pos ha _⟩

theorem real_diag_action {a : ℝ} (ha : 0<a) (z : ℍ) :
    diagReal a ha.ne' • z = positiveSquare a ha • z := by
  apply UpperHalfPlane.coe_injective
  rw [UpperHalfPlane.coe_specialLinearGroup_apply, UpperHalfPlane.coe_pos_real_smul]
  have hc : (a:ℂ) ≠ 0 := by exact_mod_cast ha.ne'
  simp [diagReal,positiveSquare,Algebra.algebraMap_self,
    Complex.ofReal_inv,Complex.real_smul,div_inv_eq_mul,pow_two,mul_comm,mul_left_comm]

theorem log_im_displacement {a : ℝ} (ha : 1<a) (z : ℍ) :
    dist (Real.log z.im) (Real.log ((diagReal a (by linarith : 0<a).ne') • z).im) =
      2*Real.log a := by
  have ha₀ : 0<a := by linarith
  rw [real_diag_action ha₀,UpperHalfPlane.pos_real_im]
  change dist (Real.log z.im) (Real.log (a^2*z.im))=2*Real.log a
  rw [Real.log_mul ((pow_pos ha₀ 2).ne') z.im_pos.ne',Real.log_pow,Real.dist_eq]
  push_cast
  have hp : 0≤Real.log a := Real.log_nonneg ha.le
  rw [show Real.log z.im - (2*Real.log a+Real.log z.im)= -(2*Real.log a) by ring,
    abs_neg,abs_of_nonneg (by positivity)]

/-- The continued logarithm agrees with the actual minimal displacement
of the starting diagonal isometry on the hyperbolic plane. The minimum
is attained on the vertical axis, not merely inferred from its trace. -/
theorem hyperbolic_length {a : ℝ} (ha : 1<a) :
    let A := diagReal a (by linarith : 0<a).ne'
    (∀ z : ℍ, 2*Real.log a ≤ dist z (A • z)) ∧
      dist UpperHalfPlane.I (A • UpperHalfPlane.I)=2*Real.log a := by
  dsimp only
  constructor
  · intro z
    rw [←log_im_displacement ha z]
    exact UpperHalfPlane.dist_log_im_le _ _
  · have h : UpperHalfPlane.I.re =
        ((diagReal a (by linarith : 0<a).ne') • UpperHalfPlane.I).re := by
      rw [real_diag_action (by linarith : 0<a),UpperHalfPlane.pos_real_re]
      simp
    rw [UpperHalfPlane.dist_of_re_eq h]
    exact log_im_displacement ha _

#print axioms hyperbolic_length

end
end FGLength
