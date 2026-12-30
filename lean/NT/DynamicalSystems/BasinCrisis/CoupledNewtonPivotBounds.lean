import NT.DynamicalSystems.BasinCrisis.CoupledNewtonStrip

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- Every bounded solution of the exact expanding equation obeys the
same norm estimate, including responses used in the scalar pivots. -/
theorem newtonFast_solution_bound {s α : ℝ} {Λ f u : NewtonAnalytic s}
    (hΛ : ∀ z, (5/2 : ℝ) ≤ ‖Λ.val z‖) (he : newtonFast α Λ u = f) :
    ‖u.val‖ ≤ (2/3) * ‖f.val‖ := by
  have hp z : (5/2 : ℝ) * ‖u.val z‖ ≤ ‖u.val‖ + ‖f.val‖ := by
    have h0 := congrArg (fun g : NewtonAnalytic s => g.val z) he
    change Λ.val z * u.val z - u.val (stripTranslation s α z) = f.val z at h0
    have h1 : Λ.val z * u.val z = u.val (stripTranslation s α z) + f.val z := by
      linear_combination h0
    calc
      _ ≤ ‖Λ.val z‖ * ‖u.val z‖ := mul_le_mul_of_nonneg_right (hΛ z) (norm_nonneg _)
      _ = ‖u.val (stripTranslation s α z) + f.val z‖ := by rw [← norm_mul, h1]
      _ ≤ _ := (norm_add_le _ _).trans (add_le_add (u.val.norm_coe_le_norm _) (f.val.norm_coe_le_norm _))
  have h : ‖u.val‖ ≤ (‖u.val‖ + ‖f.val‖) / (5/2) := by
    apply (BoundedContinuousFunction.norm_le (by positivity)).2
    intro z
    exact (le_div_iff₀ (by norm_num)).2 (by linarith [hp z])
  linarith

set_option maxHeartbeats 1200000 in
/-- A supremum bound for the two actual contributions to the slow
pivot gives its lower bound away from zero in the perturbed regime. -/
theorem analytic_slow_pivot_bound {s α ε : ℝ} (hs : 0 < s) (hε : 0 < ε)
    (B : CoupledNewtonData (NewtonAnalytic s)) (Λ xm : NewtonAnalytic s)
    (hΛ : ∀ z, (5/2 : ℝ) ≤ ‖Λ.val z‖) (hxm : newtonFast α Λ xm = -B.fm)
    (hsmall : ‖(B.sm + (ε : ℂ) • (1 : NewtonAnalytic s)).val‖ +
      ‖B.D.val‖ * ((2/3) * ‖B.fm.val‖) ≤ ε/2) :
    ε/2 ≤ ‖newtonMean hs (B.slowColumnM xm)‖ := by
  let m := newtonMean hs
  let c := (ε : ℂ) • (1 : NewtonAnalytic s)
  let p := B.slowColumnM xm
  have hc : m c = (ε : ℂ) := by
    change newtonMean hs ((ε : ℂ) • (1 : NewtonAnalytic s)) = _
    rw [map_smul, newtonMean_one hs, smul_eq_mul, mul_one]
  have hX := newtonFast_solution_bound hΛ hxm
  change ‖xm.val‖ ≤ (2/3) * ‖-B.fm.val‖ at hX
  rw [norm_neg] at hX
  have he : (p + c).val = (B.sm + c).val + B.D.val * xm.val := by
    change (B.sm.val + B.D.val * xm.val) + c.val = (B.sm.val + c.val) + B.D.val * xm.val
    abel
  have hprod : ‖B.D.val * xm.val‖ ≤ ‖B.D.val‖ * ((2/3) * ‖B.fm.val‖) :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left hX (norm_nonneg _))
  have hsum : ‖(p+c).val‖ ≤ ε/2 := by
    rw [he]
    calc
      _ ≤ ‖(B.sm+c).val‖ + ‖B.D.val * xm.val‖ := norm_add_le _ _
      _ ≤ ‖(B.sm+c).val‖ + ‖B.D.val‖ * ((2/3) * ‖B.fm.val‖) := add_le_add le_rfl hprod
      _ ≤ _ := hsmall
  have hnorm : ‖m p - (-(ε : ℂ))‖ ≤ ε/2 := by
    rw [sub_neg_eq_add, ← hc, ← map_add]
    exact (norm_stripMean_le hs (p+c).val).trans hsum
  have hh := norm_sub_norm_le (-(ε : ℂ)) (m p)
  rw [norm_sub_rev, norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hε] at hh
  change ε/2 ≤ ‖m p‖
  linarith

/-- Direct sufficient bound for the tangent pivot; this keeps the
two actual responses and the height-parameter correction visible. -/
theorem analytic_tangent_pivot_bound {s : ℝ} (hs : 0 < s)
    (B : CoupledNewtonData (NewtonAnalytic s)) (K : NewtonSlowReduction (NewtonAnalytic s))
    (yv : NewtonAnalytic s)
    (hsmall : ‖(B.tv - 1).val‖ + ‖B.U.val‖ * ‖K.fastv.val‖ +
      ‖B.T.val‖ * ‖yv.val‖ + ‖K.mv‖ * ‖B.tm.val‖ ≤ 1/2) :
    (1/2 : ℝ) ≤ ‖newtonMean hs (B.tangentColumn K yv)‖ := by
  let m := newtonMean hs
  let p := B.tangentColumn K yv
  have he : (p - 1).val = (B.tv - 1).val +
      B.U.val * K.fastv.val + B.T.val * yv.val + K.mv • B.tm.val := by
    change B.U.val * K.fastv.val + B.T.val * yv.val + K.mv • B.tm.val + B.tv.val - 1 = _
    change _ = B.tv.val - 1 + B.U.val * K.fastv.val + B.T.val * yv.val + K.mv • B.tm.val
    abel
  have hnorm : ‖m p - 1‖ ≤ 1/2 := by
    have h1 : m 1 = 1 := newtonMean_one hs
    rw [← h1, ← map_sub]
    apply (norm_stripMean_le hs (p-1).val).trans
    rw [he]
    have hsmul : ‖K.mv • B.tm.val‖ ≤ ‖K.mv‖ * ‖B.tm.val‖ := norm_smul_le _ _
    exact (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans
      (add_le_add ((norm_add_le _ _).trans (add_le_add le_rfl (norm_mul_le _ _)))
        (norm_mul_le _ _))) hsmul).trans hsmall)
  have hh := norm_sub_norm_le (1 : ℂ) (m p)
  rw [norm_sub_rev, norm_one] at hh
  change (1/2 : ℝ) ≤ ‖m p‖
  linarith

#print axioms newtonFast_solution_bound
#print axioms analytic_slow_pivot_bound
#print axioms analytic_tangent_pivot_bound

end
end CoupledNewtonData
end BasinCrisis
