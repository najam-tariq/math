import NT.DynamicalSystems.BasinCrisis.NewtonSlowQuadraticRotation
import NT.DynamicalSystems.BasinCrisis.NewtonActualScaleMixed

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

def slowExactMultiplierRemainder {s α : ℝ} (F G : NewtonSlowOperatorFrame s α) : NewtonAnalytic s :=
  (slowExactIncrement F G).2.2.1*(G.P-F.P)+F.N.c*slowGraphQuadraticRemainder F G

def slowLinearMultiplierResponse {s α : ℝ} (F : NewtonSlowOperatorFrame s α) :
    NewtonBlockIncrement s →ₗ[ℂ] NewtonAnalytic s :=
  (LinearMap.mulLeft ℂ F.nSlow).comp F.logBlockResponse

theorem slowLinearMultiplierResponse_eval {s α : ℝ}
    (F : NewtonSlowOperatorFrame s α) (H : NewtonBlockIncrement s) (z : fourierStrip s) :
    (slowLinearMultiplierResponse F H).val z =
      H.2.2.2.val z+H.2.2.1.val z*F.P.val z+F.N.c.val z*(F.slopeResponse H).val z := by
  let p := H.2.2.2.val z+F.P.val z*H.2.2.1.val z+F.N.c.val z*(F.slopeResponse H).val z
  let n := F.nSlow.val z
  change n*(n⁻¹*p) = _
  rw [← mul_assoc,mul_inv_cancel₀ (show n ≠ 0 from slow_multiplier_nonzero (F.slowNear z)),one_mul]
  unfold p
  ring

/-- The exact multiplier remainder is the sum of the product of the
two actual increments and the old coefficient times the graph error. -/
theorem slowExactMultiplierRemainder_identity {s α : ℝ} (F G : NewtonSlowOperatorFrame s α) :
    G.nSlow-F.nSlow-slowLinearMultiplierResponse F (slowExactIncrement F G) =
      slowExactMultiplierRemainder F G := by
  apply Subtype.ext
  ext z
  have he := slowLinearMultiplierResponse_eval F (slowExactIncrement F G) z
  change (G.N.a.val z+G.N.c.val z*G.P.val z)-(F.N.a.val z+F.N.c.val z*F.P.val z)-
    (slowLinearMultiplierResponse F (slowExactIncrement F G)).val z =
    (G.N.c.val z-F.N.c.val z)*(G.P.val z-F.P.val z)+
      F.N.c.val z*(G.P.val z-F.P.val z-(F.slopeResponse (slowExactIncrement F G)).val z)
  rw [he]
  change (G.N.a.val z+G.N.c.val z*G.P.val z)-(F.N.a.val z+F.N.c.val z*F.P.val z)-
    ((G.N.a.val z-F.N.a.val z)+(G.N.c.val z-F.N.c.val z)*F.P.val z+
      F.N.c.val z*(F.slopeResponse (slowExactIncrement F G)).val z) = _
  ring

/-- Separate the exact Taylor error from the discrepancy in the
predicted ambient block before projecting to the scale error. -/
theorem slow_multiplier_prediction_error_split {s α : ℝ}
    (F G : NewtonSlowOperatorFrame s α) (H : NewtonBlockIncrement s) (z : fourierStrip s) :
    newtonMultiplierPredictionError F G H z =
      (slowExactMultiplierRemainder F G).val z+
        (slowLinearMultiplierResponse F (slowExactIncrement F G-H)).val z := by
  have he := slowExactMultiplierRemainder_identity F G
  rw [← he,map_sub]
  change G.nSlow.val z-F.nSlow.val z-(slowLinearMultiplierResponse F H).val z =
    G.nSlow.val z-F.nSlow.val z-(slowLinearMultiplierResponse F (slowExactIncrement F G)).val z+
      ((slowLinearMultiplierResponse F (slowExactIncrement F G)).val z-
        (slowLinearMultiplierResponse F H).val z)
  abel

set_option maxHeartbeats 1000000 in
/-- Mixed bound for the exact slow-multiplier Taylor error. Both
nonlinear graphs, their linear response to the actual increment,
and the old normal coefficient are the realized ones. -/
theorem slow_exact_multiplier_remainder_rotation {R t s α β V d E : ℝ}
    (ht : t < R) (hs : s < t)
    {F G : NewtonSlowOperatorFrame R α} {F' G' : NewtonSlowOperatorFrame R β}
    (hF : NewtonLogRotationInputs F F' V) (hG : NewtonLogRotationInputs G G' V)
    (hd : NormalBlockBound (newtonIncrementBlock (slowExactIncrement F G)) d)
    (hd' : NormalBlockBound (newtonIncrementBlock (slowExactIncrement F' G')) d)
    (he : NormalBlockBound (newtonIncrementBlock (slowExactIncrement F G-slowExactIncrement F' G')) E) :
    let C := 8*E+132*d*V+4*d*(((R-t)/2)⁻¹*|α-β|)
    let Z := 12*d*C+20*d*E+336*d^2*V+5*d^2*(((t-s)/2)⁻¹*|α-β|)
    ‖(newtonRestrict (hs.trans ht).le
      (slowExactMultiplierRemainder F G-slowExactMultiplierRemainder F' G')).val‖ ≤
      d*C+2*d*E+Z/8+5*d^2*V := by
  let r := newtonRestrict (hs.trans ht).le
  let C := 8*E+132*d*V+4*d*(((R-t)/2)⁻¹*|α-β|)
  let Z := 12*d*C+20*d*E+336*d^2*V+5*d^2*(((t-s)/2)⁻¹*|α-β|)
  let u := G.P-F.P
  let v := G'.P-F'.P
  let a := (slowExactIncrement F G).2.2.1
  let b := (slowExactIncrement F' G').2.2.1
  let p := slowGraphQuadraticRemainder F G
  let q := slowGraphQuadraticRemainder F' G'
  have contract {u v : NewtonAnalytic R} {A : ℝ} (h : ‖(u-v).val‖ ≤ A) :
      ‖(r u-r v).val‖ ≤ A := by
    rw [← map_sub r]
    exact (newtonRestrict_val_norm_le _ _).trans h
  have hc : ‖(r F.N.c).val‖ ≤ 1/8 :=
    (newtonRestrict_val_norm_le _ _).trans (NewtonSlowOperatorFrame_c_bound F)
  have hc' := contract hF.normal.c
  have ha : ‖(r a).val‖ ≤ d := (newtonRestrict_val_norm_le _ _).trans hd.c
  have hab : ‖(r a-r b).val‖ ≤ E := contract he.c
  have hv : ‖(r v).val‖ ≤ 2*d := (newtonRestrict_val_norm_le _ _).trans (slow_graph_finite_size _ _ hd')
  have hq : ‖(r q).val‖ ≤ 5*d^2 :=
    (newtonRestrict_val_norm_le _ _).trans (slowGraphQuadraticRemainder_size _ _ hd')
  have huv : ‖(r u-r v).val‖ ≤ C := by
    rw [← map_sub r,← newtonRestrict_comp_apply ht.le hs.le]
    exact (newtonRestrict_val_norm_le _ _).trans (slow_finite_and_shifted_rotation ht hF hG hd' he).1
  have hpq : ‖(r p-r q).val‖ ≤ Z := by
    rw [← map_sub r]
    exact slow_quadratic_remainder_rotation ht hs hF hG hd hd' he
  change ‖(r (a*u+F.N.c*p-(b*v+F'.N.c*q))).val‖ ≤ _
  simp only [map_sub r,map_mul r,map_add r]
  change ‖(r a).val*(r u).val+(r F.N.c).val*(r p).val-
    ((r b).val*(r v).val+(r F'.N.c).val*(r q).val)‖ ≤ _
  rw [show (r a).val*(r u).val+(r F.N.c).val*(r p).val-
      ((r b).val*(r v).val+(r F'.N.c).val*(r q).val) =
    ((r a).val*(r u).val-(r b).val*(r v).val)+
      ((r F.N.c).val*(r p).val-(r F'.N.c).val*(r q).val) by ring]
  exact ((norm_add_le _ _).trans (add_le_add (strip_product_difference ha hv hab huv)
    (strip_product_difference hc hq hc' hpq))).trans_eq (by ring)

#print axioms slow_multiplier_prediction_error_split
#print axioms slow_exact_multiplier_remainder_rotation

end
end CoupledNewtonData
end BasinCrisis
