import NT.DynamicalSystems.BasinCrisis.NewtonLogRotationEstimate

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

def slowExactIncrement {s α : ℝ} (F G : NewtonSlowOperatorFrame s α) : NewtonBlockIncrement s :=
  (G.N.lam-F.N.lam,G.N.b-F.N.b,G.N.c-F.N.c,G.N.a-F.N.a)

def slowCrossMultiplier {s α : ℝ} (F G : NewtonSlowOperatorFrame s α) : NewtonAnalytic s :=
  G.N.a+G.N.c*F.P

theorem slowCrossMultiplier_bound {s α : ℝ} (F G : NewtonSlowOperatorFrame s α) :
    ‖(slowCrossMultiplier F G).val‖ ≤ 37/32 := by
  apply (BoundedContinuousFunction.norm_le (by norm_num)).2
  intro z
  have hp := (F.P.val.norm_coe_le_norm z).trans F.small
  have hc := (G.near z).c
  have ha := nearNormal_a_bound (G.near z)
  change ‖G.N.a.val z+G.N.c.val z*F.P.val z‖ ≤ _
  exact (norm_add_le _ _).trans ((add_le_add ha ((norm_mul_le _ _).trans
    (mul_le_mul hc hp (norm_nonneg _) (by norm_num)))).trans_eq (by norm_num))

private theorem newtonInvFast_sharp {s α : ℝ} (G : NewtonSlowOperatorFrame s α) :
    ‖G.invFast.val‖ ≤ 2/5 :=
  (newtonAnalyticReciprocal_bound G.qFast (by norm_num) G.fastLower).trans_eq (by norm_num)

theorem slowCrossCoefficient_bound {s α : ℝ} (F G : NewtonSlowOperatorFrame s α) :
    ‖(G.invFast*slowCrossMultiplier F G).val‖ ≤ 1/2 :=
  ((norm_mul_le _ _).trans (mul_le_mul (newtonInvFast_sharp G) (slowCrossMultiplier_bound F G)
    (norm_nonneg _) (by norm_num))).trans (by norm_num)

set_option maxHeartbeats 700000 in
/-- The finite difference of the actual graphs solves a contractive
affine equation. The fast denominator comes from the new graph;
the forcing is the true block increment applied to the old graph.
This formula has no unknown quadratic term on the right. -/
theorem slow_graph_finite_equation {s α : ℝ} (F G : NewtonSlowOperatorFrame s α) :
    newtonAnalyticAffineOp α (G.invFast*slowCrossMultiplier F G) (G.P-F.P) =
      G.invFast*F.force (slowExactIncrement F G) := by
  apply Subtype.ext
  ext z
  let w := stripTranslation s α z
  let D := G.qFast.val z
  let n := (slowCrossMultiplier F G).val z
  let f := (F.force (slowExactIncrement F G)).val z
  let V := G.P-F.P
  have hOld := (slow_graph_triangularization F.large F.near F.small F.graph z).1
  have hNew := (slow_graph_triangularization G.large G.near G.small G.graph z).1
  have he : D*V.val z-n*V.val w = f := by
    change (G.N.lam.val z-G.N.c.val z*G.P.val w)*(G.P.val z-F.P.val z)-
      (G.N.a.val z+G.N.c.val z*F.P.val z)*(G.P.val w-F.P.val w) =
      F.P.val w*(G.N.a.val z-F.N.a.val z)-(G.N.b.val z-F.N.b.val z)-
      F.P.val z*(G.N.lam.val z-F.N.lam.val z)+
      (F.P.val w*F.P.val z)*(G.N.c.val z-F.N.c.val z)
    change F.N.lam.val z*F.P.val z+F.N.b.val z =
      F.P.val w*(F.N.a.val z+F.N.c.val z*F.P.val z) at hOld
    change G.N.lam.val z*G.P.val z+G.N.b.val z =
      G.P.val w*(G.N.a.val z+G.N.c.val z*G.P.val z) at hNew
    linear_combination hNew-hOld
  have hD := norm_pos_iff.mp ((by norm_num : (0:ℝ)<5/2).trans_le (G.fastLower z))
  change D ≠ 0 at hD
  have hh := congrArg (fun v : ℂ => D⁻¹*v) he
  change V.val z-(D⁻¹*n)*V.val w = D⁻¹*f
  simpa only [mul_sub,← mul_assoc,inv_mul_cancel₀ hD,one_mul] using hh

private theorem slowForce_norm_le {s α d : ℝ} (F : NewtonSlowOperatorFrame s α)
    (H : NewtonBlockIncrement s) (hh : NormalBlockBound (newtonIncrementBlock H) d) :
    ‖(F.force H).val‖ ≤ 2*d := by
  have hd := (norm_nonneg _).trans hh.lam
  rw [F.force_apply]
  exact (norm_slowLinearForcing hh F.small).trans (by linarith)

theorem slow_graph_finite_size {s α d : ℝ} (F G : NewtonSlowOperatorFrame s α)
    (h : NormalBlockBound (newtonIncrementBlock (slowExactIncrement F G)) d) :
    ‖(G.P-F.P).val‖ ≤ 2*d := by
  have hd := (norm_nonneg _).trans h.lam
  have hh := newton_affine_solution_bound (slowCrossCoefficient_bound F G) (slow_graph_finite_equation F G)
  have hb : ‖(G.invFast*F.force (slowExactIncrement F G)).val‖ ≤ (2/5)*(2*d) :=
    (norm_mul_le _ _).trans (mul_le_mul (newtonInvFast_sharp G)
      (slowForce_norm_le F _ h) (norm_nonneg _) (by norm_num))
  exact hh.trans ((mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)).trans (by linarith))

theorem slowCrossMultiplier_difference {s α β V : ℝ}
    {F G : NewtonSlowOperatorFrame s α} {F' G' : NewtonSlowOperatorFrame s β}
    (hF : NewtonLogRotationInputs F F' V) (hG : NewtonLogRotationInputs G G' V) :
    ‖(slowCrossMultiplier F G-slowCrossMultiplier F' G').val‖ ≤ 2*V := by
  have hV := hF.normal.nonneg
  have hh := strip_product_difference (NewtonSlowOperatorFrame_c_bound G) F'.small hG.normal.c hF.slope
  change ‖G.N.a.val+G.N.c.val*F.P.val-(G'.N.a.val+G'.N.c.val*F'.P.val)‖ ≤ _
  rw [show G.N.a.val+G.N.c.val*F.P.val-(G'.N.a.val+G'.N.c.val*F'.P.val) =
    (G.N.a.val-G'.N.a.val)+(G.N.c.val*F.P.val-G'.N.c.val*F'.P.val) by ring]
  exact (norm_add_le _ _).trans ((add_le_add hG.normal.a hh).trans (by linarith))

set_option maxHeartbeats 950000 in
/-- Compare the two actual finite slope increments. The change of
frame and the shift loss both multiply the size of the old block
increment. The free increment difference enters linearly. -/
theorem slow_graph_finite_rotation_variation {R s α β V d E : ℝ}
    (h : s < R) {F G : NewtonSlowOperatorFrame R α} {F' G' : NewtonSlowOperatorFrame R β}
    (hF : NewtonLogRotationInputs F F' V) (hG : NewtonLogRotationInputs G G' V)
    (hd : NormalBlockBound (newtonIncrementBlock (slowExactIncrement F' G')) d)
    (he : NormalBlockBound (newtonIncrementBlock (slowExactIncrement F G-slowExactIncrement F' G')) E) :
    ‖(newtonRestrict h.le ((G.P-F.P)-(G'.P-F'.P))).val‖ ≤
      8*E+132*d*V+2*d*(((R-s)/2)⁻¹*|α-β|) := by
  let u := G.P-F.P
  let v := G'.P-F'.P
  let B := ((R-s)/2)⁻¹*|α-β|
  have hgap := half_pos (sub_pos.mpr h)
  have hV := hG.normal.nonneg
  have hB : 0 ≤ B := by unfold B; positivity
  have hCross : ‖(slowCrossMultiplier F' G').val‖ ≤ 2 :=
    (slowCrossMultiplier_bound _ _).trans (by norm_num)
  have hcoef : ‖(G.invFast*slowCrossMultiplier F G-G'.invFast*slowCrossMultiplier F' G').val‖ ≤ 20*V :=
    (strip_product_difference (newtonInvFast_norm_le_two G) hCross hG.inverse_multipliers.1
      (slowCrossMultiplier_difference hF hG)).trans_eq (by ring)
  have hf : ‖(G.invFast*F.force (slowExactIncrement F G)-
      G'.invFast*F'.force (slowExactIncrement F' G')).val‖ ≤ 4*E+26*d*V :=
    (strip_product_difference (newtonInvFast_norm_le_two G) (slowForce_norm_le _ _ hd)
      hG.inverse_multipliers.1 (hF.force_difference hd he)).trans_eq (by ring)
  have hv : ‖v.val‖ ≤ 2*d := slow_graph_finite_size _ _ hd
  have hc := mul_le_mul hcoef hv (norm_nonneg _) (show 0 ≤ 20*V by positivity)
  have hshift : (1/2:ℝ)*(‖v.val‖/((R-s)/2))*|α-β| ≤ (1/2)*(2*d)*B := by
    calc
      _ = (1/2)*‖v.val‖*B := by unfold B; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hv (by norm_num)) hB
  exact ((newton_affine_inverse_rotation_variation h _ _ _ _ u v (slowCrossCoefficient_bound F G)
    (slow_graph_finite_equation F G) (slow_graph_finite_equation F' G')).trans
    (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hf hc) hshift) (by norm_num))).trans_eq
    (by change _ = 8*E+132*d*V+2*d*B; ring)

#print axioms slow_graph_finite_equation
#print axioms slow_graph_finite_size
#print axioms slow_graph_finite_rotation_variation

end
end CoupledNewtonData
end BasinCrisis
