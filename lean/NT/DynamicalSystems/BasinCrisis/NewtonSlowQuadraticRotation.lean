import NT.DynamicalSystems.BasinCrisis.NewtonSlowQuadraticForcingVariation

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

private theorem slow_exact_increment_restrict {R s α : ℝ} (F G : NewtonSlowOperatorFrame R α) (h : s ≤ R) :
    slowExactIncrement (F.restrict h) (G.restrict h) =
      newtonBlockIncrementRestrict h (slowExactIncrement F G) := rfl

/-- The difference of the shifted finite increments costs one more
translation of the old increment, whose size is already linear in
the block change. -/
theorem slow_finite_and_shifted_rotation {R s α β V d E : ℝ}
    (h : s < R) {F G : NewtonSlowOperatorFrame R α} {F' G' : NewtonSlowOperatorFrame R β}
    (hF : NewtonLogRotationInputs F F' V) (hG : NewtonLogRotationInputs G G' V)
    (hd : NormalBlockBound (newtonIncrementBlock (slowExactIncrement F' G')) d)
    (he : NormalBlockBound (newtonIncrementBlock (slowExactIncrement F G-slowExactIncrement F' G')) E) :
    let r := newtonRestrict h.le
    let u := G.P-F.P
    let v := G'.P-F'.P
    let C := 8*E+132*d*V+4*d*(((R-s)/2)⁻¹*|α-β|)
    ‖(r (u-v)).val‖ ≤ C ∧ ‖(r (newtonShiftAlg R α u-newtonShiftAlg R β v)).val‖ ≤ C := by
  let r := newtonRestrict h.le
  let u := G.P-F.P
  let v := G'.P-F'.P
  let A := 8*E+132*d*V
  let B := ((R-s)/2)⁻¹*|α-β|
  have hd₀ := (norm_nonneg _).trans hd.lam
  have hgap := half_pos (sub_pos.mpr h)
  have hB : 0 ≤ B := by unfold B; positivity
  have hu : ‖(r (u-v)).val‖ ≤ A+2*d*B := slow_graph_finite_rotation_variation h hF hG hd he
  have hv := slow_graph_finite_size F' G' hd
  have hAA : ‖(r (newtonShiftAlg R α v-newtonShiftAlg R β v)).val‖ ≤ 2*d*B := by
    exact (newton_restricted_shift_variation h α β v).trans
      ((mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hv hgap.le) (abs_nonneg _)).trans_eq
        (by unfold B; ring))
  constructor
  · exact hu.trans (by change A+2*d*B ≤ A+4*d*B; nlinarith [mul_nonneg hd₀ hB])
  · have eq : r (newtonShiftAlg R α u-newtonShiftAlg R β v) =
        newtonShiftAlg s α (r (u-v))+r (newtonShiftAlg R α v-newtonShiftAlg R β v) := by
      change r (newtonShiftAlg R α u-newtonShiftAlg R β v) =
        r (newtonShiftAlg R α (u-v))+r (newtonShiftAlg R α v-newtonShiftAlg R β v)
      simp only [map_sub]
      abel
    rw [eq]
    have hC := (stripShift_norm_le α (r (u-v)).val).trans hu
    exact ((norm_add_le _ _).trans (add_le_add hC hAA)).trans_eq
      (by change A+2*d*B+2*d*B = A+4*d*B; ring)

set_option maxHeartbeats 1200000 in
/-- Two-gap bound for the mixed slow-graph Taylor remainder. Its
dependence on block differences is quadratic in the precise sense
needed for the two-angle Newton iteration. -/
theorem slow_quadratic_remainder_rotation {R t s α β V d E : ℝ}
    (ht : t < R) (hs : s < t)
    {F G : NewtonSlowOperatorFrame R α} {F' G' : NewtonSlowOperatorFrame R β}
    (hF : NewtonLogRotationInputs F F' V) (hG : NewtonLogRotationInputs G G' V)
    (hd : NormalBlockBound (newtonIncrementBlock (slowExactIncrement F G)) d)
    (hd' : NormalBlockBound (newtonIncrementBlock (slowExactIncrement F' G')) d)
    (he : NormalBlockBound (newtonIncrementBlock (slowExactIncrement F G-slowExactIncrement F' G')) E) :
    let B := ((R-t)/2)⁻¹*|α-β|
    let C := 8*E+132*d*V+4*d*B
    ‖(newtonRestrict (hs.trans ht).le (slowGraphQuadraticRemainder F G-
      slowGraphQuadraticRemainder F' G')).val‖ ≤
      12*d*C+20*d*E+336*d^2*V+5*d^2*(((t-s)/2)⁻¹*|α-β|) := by
  let r := newtonRestrict ht.le
  let A := F.restrict ht.le
  let U := G.restrict ht.le
  let A' := F'.restrict ht.le
  let U' := G'.restrict ht.le
  let C := 8*E+132*d*V+4*d*(((R-t)/2)⁻¹*|α-β|)
  let B := ((t-s)/2)⁻¹*|α-β|
  have gap := half_pos (sub_pos.mpr hs)
  have hB : 0 ≤ B := by unfold B; positivity
  have hFt := hF.restrict ht.le
  have hGt := hG.restrict ht.le
  have hdt : NormalBlockBound (newtonIncrementBlock (slowExactIncrement A U)) d := by
    rw [slow_exact_increment_restrict]
    exact newtonBlockIncrement_bound_restrict hd _
  have hdt' : NormalBlockBound (newtonIncrementBlock (slowExactIncrement A' U')) d := by
    rw [slow_exact_increment_restrict]
    exact newtonBlockIncrement_bound_restrict hd' _
  have het : NormalBlockBound (newtonIncrementBlock (slowExactIncrement A U-slowExactIncrement A' U')) E := by
    rw [slow_exact_increment_restrict,slow_exact_increment_restrict,← newtonBlockIncrementRestrict_sub]
    exact newtonBlockIncrement_bound_restrict he _
  have ⟨hu,hv⟩ := slow_finite_and_shifted_rotation ht hF hG hd' he
  have hW : ‖((U.P-A.P)-(U'.P-A'.P)).val‖ ≤ C := by
    change ‖(r G.P-r F.P-(r G'.P-r F'.P)).val‖ ≤ _
    rw [← map_sub r,← map_sub r,← map_sub r]
    exact hu
  have hO : ‖(newtonShiftAlg t α (U.P-A.P)-newtonShiftAlg t β (U'.P-A'.P)).val‖ ≤ C := by
    have e₁ : newtonShiftAlg t α (U.P-A.P) = r (newtonShiftAlg R α (G.P-F.P)) := rfl
    have e₂ : newtonShiftAlg t β (U'.P-A'.P) = r (newtonShiftAlg R β (G'.P-F'.P)) := rfl
    rw [e₁,e₂,← map_sub r]
    exact hv
  have hR := slowQuadraticForcing_difference hFt hGt hdt hdt' het hW hO
  have hR' := slowQuadraticForcing_size _ _ hdt'
  have hf : ‖(A.invFast*slowQuadraticForcing A U-A'.invFast*slowQuadraticForcing A' U').val‖ ≤
      6*d*C+10*d*E+68*d^2*V :=
    (strip_product_difference (newtonInvFast_norm_le_two A) hR'
      hFt.inverse_multipliers.1 hR).trans_eq (by ring)
  have hZ := slowGraphQuadraticRemainder_size _ _ hdt'
  have hc := mul_le_mul hFt.affine_coefficient hZ (norm_nonneg _)
    (show 0 ≤ 20*V by have := hF.normal.nonneg; positivity)
  have hg : (1/2:ℝ)*(‖(slowGraphQuadraticRemainder A' U').val‖/((t-s)/2))*|α-β| ≤
      (1/2)*(5*d^2)*B := by
    calc
      _ = (1/2)*‖(slowGraphQuadraticRemainder A' U').val‖*B := by unfold B; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hZ (by norm_num)) hB
  have hz := newton_affine_inverse_rotation_variation hs _ _ _ _ _ _ A.coefBound
    (slowQuadraticRemainder_equation A U) (slowQuadraticRemainder_equation A' U')
  have zz := (hz.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hf hc) hg)
    (by norm_num : (0:ℝ)≤2))).trans_eq
    (show 2*((6*d*C+10*d*E+68*d^2*V)+(20*V)*(5*d^2)+(1/2)*(5*d^2)*B) =
      12*d*C+20*d*E+336*d^2*V+5*d^2*B by ring)
  unfold A U A' U' at zz
  rw [slowGraphQuadraticRemainder_restrict,slowGraphQuadraticRemainder_restrict,← map_sub,
    newtonRestrict_comp_apply] at zz
  exact zz

#print axioms slow_finite_and_shifted_rotation
#print axioms slow_quadratic_remainder_rotation

end
end CoupledNewtonData
end BasinCrisis
