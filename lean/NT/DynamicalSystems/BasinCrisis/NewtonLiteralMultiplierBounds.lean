import NT.DynamicalSystems.BasinCrisis.NewtonMultiplierPredictionMixedBound

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

private theorem multiplier_strip_mul {s a b : ℝ} {x y : StripFunction s}
    (hx : ‖x‖ ≤ a) (hy : ‖y‖ ≤ b) : ‖x*y‖ ≤ a*b :=
  (norm_mul_le _ _).trans (mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx))

private theorem multiplier_increment_identity {s α : ℝ} (F G : NewtonSlowOperatorFrame s α) :
    G.nSlow-F.nSlow = (G.N.a-F.N.a)+(G.N.c-F.N.c)*F.P+G.N.c*(G.P-F.P) := by
  unfold NewtonSlowOperatorFrame.nSlow
  ring

theorem slow_multiplier_finite_size {s α d : ℝ} (F G : NewtonSlowOperatorFrame s α)
    (h : NormalBlockBound (newtonIncrementBlock (slowExactIncrement F G)) d) :
    ‖(G.nSlow-F.nSlow).val‖ ≤ 2*d := by
  have hd := (norm_nonneg _).trans h.a
  have h₁ := multiplier_strip_mul h.c F.small
  have h₂ := multiplier_strip_mul (NewtonSlowOperatorFrame_c_bound G) (slow_graph_finite_size F G h)
  rw [multiplier_increment_identity]
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h.a h₁)) h₂)).trans
    (by linarith)

set_option maxHeartbeats 1250000 in
/-- The mixed change in the actual unnormalized multiplier. A
rotation of the old frame is charged only against the old block
increment, not against the full multiplier. -/
theorem slow_multiplier_finite_rotation {R s α β V d E : ℝ}
    (h : s < R) {F G : NewtonSlowOperatorFrame R α} {F' G' : NewtonSlowOperatorFrame R β}
    (hF : NewtonLogRotationInputs F F' V) (hG : NewtonLogRotationInputs G G' V)
    (hd : NormalBlockBound (newtonIncrementBlock (slowExactIncrement F' G')) d)
    (he : NormalBlockBound (newtonIncrementBlock (slowExactIncrement F G-slowExactIncrement F' G')) E) :
    ‖(newtonRestrict h.le ((G.nSlow-F.nSlow)-(G'.nSlow-F'.nSlow))).val‖ ≤
      3*E+22*d*V+d*(((R-s)/2)⁻¹*|α-β|) := by
  let r := newtonRestrict h.le
  let a := G.N.a-F.N.a
  let a' := G'.N.a-F'.N.a
  let c := G.N.c-F.N.c
  let c' := G'.N.c-F'.N.c
  let p := G.P-F.P
  let p' := G'.P-F'.P
  let B := ((R-s)/2)⁻¹*|α-β|
  have contract {x y : NewtonAnalytic R} {A : ℝ} (h : ‖(x-y).val‖ ≤ A) :
      ‖(r x-r y).val‖ ≤ A := by
    rw [← map_sub]
    exact (newtonRestrict_val_norm_le _ _).trans h
  have h₁ : ‖(r a-r a').val‖ ≤ E := contract he.a
  have h₂ : ‖((r F.P)*(r c)-(r F'.P)*(r c')).val‖ ≤ (1/4)*E+(2*V)*d :=
    strip_product_difference ((newtonRestrict_val_norm_le _ _).trans F.small)
      ((newtonRestrict_val_norm_le _ _).trans hd.c) (contract hF.slope) (contract he.c)
  have hp := slow_graph_finite_rotation_variation h hF hG hd he
  rw [map_sub] at hp
  have h₃ : ‖((r G.N.c)*(r p)-(r G'.N.c)*(r p')).val‖ ≤ (1/8)*(8*E+132*d*V+2*d*B)+V*(2*d) :=
    strip_product_difference ((newtonRestrict_val_norm_le _ _).trans (NewtonSlowOperatorFrame_c_bound G))
      ((newtonRestrict_val_norm_le _ _).trans (slow_graph_finite_size F' G' hd))
      (contract hG.normal.c) hp
  have hd₀ := (norm_nonneg _).trans hd.a
  have he₀ := (norm_nonneg _).trans he.a
  have hB₀ : 0 ≤ B := mul_nonneg (inv_nonneg.mpr (half_pos (sub_pos.mpr h)).le) (abs_nonneg _)
  have hV := hF.normal.nonneg
  rw [multiplier_increment_identity F G,multiplier_increment_identity F' G',map_sub,map_add,map_add,map_add,map_add,
    map_mul,map_mul,map_mul,map_mul]
  change ‖(r a+r c*r F.P+r G.N.c*r p-(r a'+r c'*r F'.P+r G'.N.c*r p')).val‖ ≤ _
  rw [show r a+r c*r F.P+r G.N.c*r p-(r a'+r c'*r F'.P+r G'.N.c*r p') =
    (r a-r a')+(r F.P*r c-r F'.P*r c')+(r G.N.c*r p-r G'.N.c*r p') by ring]
  exact ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add h₁ h₂)) h₃)).trans
    (by nlinarith [mul_nonneg hd₀ hV,mul_nonneg hd₀ hB₀])

/-- Single-step size of the genuine multiplier prediction error.
The first term is the nonlinear graph error, and the second is
the linear response of the old frame to the ambient normal error. -/
theorem slow_multiplier_prediction_error_absolute {s α d d₀ : ℝ}
    (F G : NewtonSlowOperatorFrame s α) (H : NewtonBlockIncrement s)
    (hd : NormalBlockBound (newtonIncrementBlock (slowExactIncrement F G)) d)
    (h0 : NormalBlockBound (newtonIncrementBlock (slowExactIncrement F G-H)) d₀)
    (z : fourierStrip s) : ‖newtonMultiplierPredictionError F G H z‖ ≤ 3*d^2+4*d₀ := by
  let a := G.P-F.P
  let c := G.N.c-F.N.c
  let r := slowGraphQuadraticRemainder F G
  have ha := slow_graph_finite_size F G hd
  have hr := slowGraphQuadraticRemainder_size F G hd
  have hd₀ := (norm_nonneg _).trans h0.a
  have hP : ‖(slowExactMultiplierRemainder F G).val‖ ≤ 3*d^2 := by
    change ‖c.val*a.val+F.N.c.val*r.val‖ ≤ _
    have h := (norm_add_le _ _).trans (add_le_add (multiplier_strip_mul hd.c ha)
      (multiplier_strip_mul (NewtonSlowOperatorFrame_c_bound F) hr))
    exact h.trans (by nlinarith [sq_nonneg d])
  have hF : ‖F.nSlow.val z‖ ≤ 2 := by
    have h := norm_sub_norm_le (F.nSlow.val z) (1:ℂ)
    rw [norm_one] at h
    linarith [F.slowNear z]
  have hL : ‖(slowLinearMultiplierResponse F (slowExactIncrement F G-H)).val z‖ ≤ 4*d₀ := by
    have hb := ((F.logBlockResponse (slowExactIncrement F G-H)).val.norm_coe_le_norm z).trans
      (F.logBlockResponse_bound _ h0)
    change ‖F.nSlow.val z*(F.logBlockResponse (slowExactIncrement F G-H)).val z‖ ≤ _
    exact ((norm_mul_le _ _).trans (mul_le_mul hF hb (norm_nonneg _) (by norm_num))).trans (by linarith)
  rw [slow_multiplier_prediction_error_split]
  exact (norm_add_le _ _).trans (add_le_add (((slowExactMultiplierRemainder F G).val.norm_coe_le_norm z).trans hP) hL)

#print axioms slow_multiplier_finite_size
#print axioms slow_multiplier_finite_rotation
#print axioms slow_multiplier_prediction_error_absolute

end
end CoupledNewtonData
end BasinCrisis
