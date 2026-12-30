import NT.DynamicalSystems.BasinCrisis.SheetChartJetBounds
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.ContDiff.Deriv

namespace BasinCrisis

open Function
noncomputable section

/-- The inverse phase displacement is small through order three.
The estimate is global on the real lift: it does not bound the
unwrapped phase itself. -/
theorem inverse_phase_displacement_jets (φ : ℝ ≃ₜ ℝ) {d : ℝ}
    (hd : 0 ≤ d) (hd₁ : d ≤ 1/2)
    (hc : ContDiff ℝ 3 ((φ:ℝ→ℝ)-id)) (hJ : UniformChartJets ((φ:ℝ→ℝ)-id) 3 d) :
    ContDiff ℝ 3 ((φ.symm:ℝ→ℝ)-id) ∧
      UniformChartJets ((φ.symm:ℝ→ℝ)-id) 3 (64*d) := by
  let a : ℝ→ℝ := (φ:ℝ→ℝ)-id
  let r : ℝ→ℝ := φ.symm
  let a₁ := deriv a
  let a₂ := deriv a₁
  let a₃ := deriv a₂
  let m := fun y => 1+a₁ (r y)
  let q := fun y => (m y)⁻¹
  have h0 (y : ℝ) : |a y| ≤ d := by
    simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using hJ y 0 (by decide)
  have h1 (y : ℝ) : |a₁ y| ≤ d := by
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_succ,iteratedDeriv_zero,
      Real.norm_eq_abs] using hJ y 1 (by decide)
  have h2 (y : ℝ) : |a₂ y| ≤ d := by
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_succ,iteratedDeriv_zero,
      Real.norm_eq_abs] using hJ y 2 (by decide)
  have h3 (y : ℝ) : |a₃ y| ≤ d := by
    simpa only [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_succ,iteratedDeriv_zero,
      Real.norm_eq_abs] using hJ y 3 (by decide)
  have ha : ContDiff ℝ 3 a := hc
  have ha₁ : ContDiff ℝ 2 a₁ := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (2+1) a from ha)).2.2
  have ha₂ : ContDiff ℝ 1 a₂ := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1+1) a₁ from ha₁)).2.2
  have hφ : (φ:ℝ→ℝ)=id+a := by
    funext y
    change φ y=y+(φ y-y)
    ring
  have hφ' (y : ℝ) : HasDerivAt φ (1+a₁ y) y := by
    rw [hφ]
    exact (hasDerivAt_id y).add ((ha.differentiable (by norm_num) y).hasDerivAt)
  have hm (y : ℝ) : 1/2 ≤ 1+a₁ y := by linarith [(abs_le.mp (h1 y)).1]
  have hr : ContDiff ℝ 3 r := φ.contDiff_symm_deriv
    (fun y => ne_of_gt ((by norm_num : (0:ℝ)<1/2).trans_le (hm y))) hφ'
    (hφ ▸ contDiff_id.add ha)
  have hq (y : ℝ) : 0 ≤ q y ∧ q y ≤ 2 := by
    have hm' : 0 < m y := (by norm_num : (0:ℝ)<1/2).trans_le (hm (r y))
    refine ⟨inv_nonneg.mpr hm'.le,?_⟩
    change (m y)⁻¹ ≤ 2
    rw [inv_eq_one_div,div_le_iff₀ hm']
    linarith only [hm (r y)]
  have hr₁ (y : ℝ) : HasDerivAt r (q y) y :=
    HasDerivAt.of_local_left_inverse φ.symm.continuous.continuousAt (hφ' (r y))
      (ne_of_gt ((by norm_num : (0:ℝ)<1/2).trans_le (hm (r y))))
      (Filter.Eventually.of_forall φ.apply_symm_apply)
  have hq' (y : ℝ) : HasDerivAt q (-(a₂ (r y))*(q y)^3) y := by
    have h := (((ha₁.differentiable (by norm_num) (r y)).hasDerivAt.comp y (hr₁ y)).const_add 1)
    have hm' : m y ≠ 0 := ne_of_gt ((by norm_num : (0:ℝ)<1/2).trans_le (hm (r y)))
    change HasDerivAt m (a₂ (r y)*q y) y at h
    apply (h.inv hm').congr_deriv
    dsimp only [q]
    field_simp
  have hr₃ (y : ℝ) : HasDerivAt (fun x => -(a₂ (r x))*q x^3)
      (3*(a₂ (r y))^2*(q y)^5-a₃ (r y)*(q y)^4) y := by
    have h := (((ha₂.differentiable_one (r y)).hasDerivAt.comp y (hr₁ y)).neg).mul ((hq' y).pow 3)
    apply h.congr_deriv
    change -(a₃ (r y)*q y) * q y^3 + -a₂ (r y) * (3*q y^2*(-a₂ (r y)*q y^3)) = _
    ring
  have hb₀ (y : ℝ) : |r y-y| ≤ d := by
    have h : r y-y= -a (r y) := by
      have e := φ.apply_symm_apply y
      change φ (r y)=y at e
      change r y-y=-(φ (r y)-r y)
      rw [e]
      ring
    rw [h,abs_neg]
    exact h0 _
  have hb₁ (y : ℝ) : |q y-1| ≤ 2*d := by
    have hm' : m y ≠ 0 := ne_of_gt ((by norm_num : (0:ℝ)<1/2).trans_le (hm (r y)))
    have he : q y-1 = -a₁ (r y)*q y := by
      have hmq : m y*q y=1 := mul_inv_cancel₀ hm'
      change (1+a₁ (r y))*q y=1 at hmq
      linarith
    rw [he,abs_mul,abs_neg,abs_of_nonneg (hq y).1]
    exact (mul_le_mul (h1 _) (hq y).2 (hq y).1 hd).trans_eq (by ring)
  have hp (y : ℝ) (k : ℕ) : |q y|^k ≤ (2:ℝ)^k := by
    rw [abs_of_nonneg (hq y).1]
    exact pow_le_pow_left₀ (hq y).1 (hq y).2 _
  have hb₂ (y : ℝ) : |-(a₂ (r y))*q y^3| ≤ 8*d := by
    rw [abs_mul,abs_neg,abs_pow]
    exact (mul_le_mul (h2 _) (hp y 3) (by positivity) hd).trans_eq (by ring)
  have hb₃ (y : ℝ) : |3*(a₂ (r y))^2*q y^5-a₃ (r y)*q y^4| ≤ 64*d := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_pow,abs_pow,abs_mul,abs_pow,abs_of_nonneg (by norm_num : (0:ℝ)≤3)]
    have hh₁ := mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (h2 (r y)) 2)
      (by norm_num : (0:ℝ)≤3)) (hp y 5) (by positivity) (by positivity)
    have hh₂ := mul_le_mul (h3 (r y)) (hp y 4) (by positivity) hd
    have hSq := mul_le_mul_of_nonneg_right hd₁ hd
    exact (add_le_add hh₁ hh₂).trans (by nlinarith only [hSq])
  have e₁ : deriv (r-id)=q-fun _ => 1 := by
    funext y
    exact ((hr₁ y).sub (hasDerivAt_id y)).deriv
  have e₂ : deriv (q-fun _ => (1:ℝ))=fun x => -(a₂ (r x))*q x^3 := by
    funext y
    exact ((hq' y).sub_const 1).deriv
  have e₃ : deriv (fun x => -(a₂ (r x))*q x^3) =
      fun x => 3*(a₂ (r x))^2*q x^5-a₃ (r x)*q x^4 := funext fun x => (hr₃ x).deriv
  change ContDiff ℝ 3 (r-id) ∧ _
  refine ⟨hr.sub contDiff_id,fun y j hj => ?_⟩
  rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,Real.norm_eq_abs]
  interval_cases j
  · rw [iteratedDeriv_zero]
    exact (hb₀ y).trans (by linarith)
  · rw [iteratedDeriv_succ,iteratedDeriv_zero,e₁]
    exact (hb₁ y).trans (by linarith)
  · rw [iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_zero,e₁,e₂]
    exact (hb₂ y).trans (by linarith)
  · rw [iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_succ,iteratedDeriv_zero,e₁,e₂,e₃]
    exact hb₃ y

#print axioms inverse_phase_displacement_jets

end
end BasinCrisis
