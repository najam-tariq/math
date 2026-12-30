import NT.DynamicalSystems.BasinCrisis.NewtonMixedTaylor
import NT.DynamicalSystems.BasinCrisis.SlowLogResponse
import Mathlib.Analysis.Calculus.Deriv.Inv

namespace BasinCrisis

open Metric Set

noncomputable section

/-- The Taylor remainder of the actual principal logarithm, compared
at two nearby multiplier bases and increments. -/
theorem mixed_near_one_log_taylor {x y w v : ℂ} {M : ℝ}
    (hx : ‖x-1‖ ≤ 1/2-M) (hy : ‖y-1‖ ≤ 1/2-M) (hw : ‖w‖ ≤ M) (hv : ‖v‖ ≤ M) :
    ‖(Complex.log (x+w)-Complex.log x-w/x)-
      (Complex.log (y+v)-Complex.log y-v/y)‖ ≤
      4*M*‖w-v‖+16*‖v‖^2*‖x-y‖ := by
  let J := ContinuousLinearMap.id ℂ ℂ
  let D := fun z : ℂ => z⁻¹ • J
  let a := fun z : ℂ => -(z^2)⁻¹
  let H := fun z : ℂ => J.smulRight (a z • J)
  have hJ : ‖J‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hnear {z : ℂ} (hz : z ∈ closedBall (1:ℂ) (1/2)) : ‖z-1‖ ≤ 1/2 := by
    simpa only [mem_closedBall,dist_eq_norm] using hz
  have hlower {z : ℂ} (hz : z ∈ closedBall (1:ℂ) (1/2)) : (1/2:ℝ) ≤ ‖z‖ := by
    have h := norm_sub_norm_le (1:ℂ) z
    rw [norm_one,norm_sub_rev] at h
    linarith [hnear hz]
  have hinv {z : ℂ} (hz : z ∈ closedBall (1:ℂ) (1/2)) : ‖z⁻¹‖ ≤ 2 := by
    rw [norm_inv]
    exact (inv_anti₀ (by norm_num) (hlower hz)).trans_eq (by norm_num)
  have hInvDiff {z z' : ℂ} (hz : z ∈ closedBall (1:ℂ) (1/2))
      (hz' : z' ∈ closedBall (1:ℂ) (1/2)) : ‖z⁻¹-z'⁻¹‖ ≤ 4*‖z-z'‖ := by
    have he := norm_quotient_variation (x:=(1:ℂ)) (y:=1)
      (by norm_num : (0:ℝ)<1/2) (hlower hz) (hlower hz')
    rw [norm_sub_rev z' z] at he
    norm_num at he
    calc
      _ ≤ ‖z-z'‖/(1/4) := by simpa [one_div] using he
      _ = _ := by ring
  have hD (z : ℂ) (hz : z ∈ closedBall (1:ℂ) (1/2)) : HasFDerivAt Complex.log (D z) z := by
    have hzS : z ∈ Complex.slitPlane := Or.inl (positive_re_of_near_one ((hnear hz).trans_lt (by norm_num)))
    convert (Complex.hasDerivAt_log hzS).hasFDerivAt using 1
    apply ContinuousLinearMap.ext
    intro b
    change z⁻¹*b = b*z⁻¹
    ring
  have hH (z : ℂ) (hz : z ∈ closedBall (1:ℂ) (1/2)) : HasFDerivAt D (H z) z := by
    have hz₀ := norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans_le (hlower hz))
    exact ((hasDerivAt_inv hz₀).smul_const J).hasFDerivAt
  have ha (z : ℂ) (hz : z ∈ closedBall (1:ℂ) (1/2)) : ‖a z‖ ≤ 4 := by
    unfold a
    rw [norm_neg,← inv_pow,norm_pow]
    nlinarith [sq_nonneg (‖z⁻¹‖-2),mul_nonneg (norm_nonneg z⁻¹) (show 0 ≤ 2-‖z⁻¹‖ by linarith [hinv hz])]
  have hNorm (b : ℂ) : ‖J.smulRight (b • J)‖ ≤ ‖b‖ := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    have hn := (norm_smul_le b J).trans
      (mul_le_of_le_one_right (norm_nonneg _) hJ)
    exact (mul_le_mul hJ hn (norm_nonneg _) (by norm_num)).trans_eq (one_mul _)
  have hB (z : ℂ) (hz : z ∈ closedBall (1:ℂ) (1/2)) : ‖H z‖ ≤ 4 := (hNorm (a z)).trans (ha z hz)
  have hHL (z : ℂ) (hz : z ∈ closedBall (1:ℂ) (1/2)) (z' : ℂ) (hz' : z' ∈ closedBall (1:ℂ) (1/2)) :
      ‖H z-H z'‖ ≤ 16*‖z-z'‖ := by
    have he : H z-H z' = J.smulRight ((a z-a z') • J) := by
      ext
      simp only [H,ContinuousLinearMap.sub_apply,ContinuousLinearMap.smulRight_apply,
        ContinuousLinearMap.coe_smul',Pi.smul_apply,smul_eq_mul]
      ring
    rw [he]
    refine (hNorm _).trans ?_
    unfold a
    rw [← inv_pow,← inv_pow,
      show -(z⁻¹)^2- -(z'⁻¹)^2 = -((z⁻¹-z'⁻¹)*(z⁻¹+z'⁻¹)) by ring,norm_neg]
    exact ((norm_mul_le _ _).trans (mul_le_mul (hInvDiff hz hz')
      ((norm_add_le _ _).trans (add_le_add (hinv hz) (hinv hz')))
      (norm_nonneg _) (by positivity))).trans_eq (by ring)
  have h := newton_mixed_taylor_bound (F:=Complex.log) (D:=D) (H:=H)
    (c:=1) (r:=1/2) (by norm_num : (0:ℝ) ≤ 4) (by norm_num : (0:ℝ) ≤ 16)
    (by simpa only [mem_closedBall,dist_eq_norm] using hx)
    (by simpa only [mem_closedBall,dist_eq_norm] using hy) hw hv hD hH hB hHL
  change ‖(Complex.log (x+w)-Complex.log x-x⁻¹*w)-
    (Complex.log (y+v)-Complex.log y-y⁻¹*v)‖ ≤ _ at h
  simpa only [div_eq_mul_inv,mul_comm w x⁻¹,mul_comm v y⁻¹] using h

#print axioms mixed_near_one_log_taylor

end
end BasinCrisis
