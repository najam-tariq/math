import NT.DynamicalSystems.BasinCrisis.NewtonSlowFiniteVariation

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

def slowQuadraticForcing {s α : ℝ} (F G : NewtonSlowOperatorFrame s α) : NewtonAnalytic s :=
  let H := slowExactIncrement F G
  let W := G.P-F.P
  let O := newtonShiftAlg s α W
  let U := newtonShiftAlg s α G.P
  H.2.2.2*O-H.1*W+F.N.c*O*W+H.2.2.1*(U*W+O*F.P)

def slowGraphQuadraticRemainder {s α : ℝ} (F G : NewtonSlowOperatorFrame s α) : NewtonAnalytic s :=
  G.P-F.P-F.slopeResponse (slowExactIncrement F G)

theorem slowQuadraticForcing_restrict {R s α : ℝ} (F G : NewtonSlowOperatorFrame R α) (h : s ≤ R) :
    slowQuadraticForcing (F.restrict h) (G.restrict h) = newtonRestrict h (slowQuadraticForcing F G) :=
  rfl

theorem slowGraphQuadraticRemainder_restrict {R s α : ℝ}
    (F G : NewtonSlowOperatorFrame R α) (h : s ≤ R) :
    slowGraphQuadraticRemainder (F.restrict h) (G.restrict h) =
      newtonRestrict h (slowGraphQuadraticRemainder F G) := by
  have he := F.slopeResponse_restrict h (slowExactIncrement F G)
  change (F.restrict h).slopeResponse (slowExactIncrement (F.restrict h) (G.restrict h)) =
    newtonRestrict h (F.slopeResponse (slowExactIncrement F G)) at he
  unfold slowGraphQuadraticRemainder
  rw [he,map_sub,map_sub]
  rfl

set_option maxHeartbeats 950000 in
/-- The actual slow-graph Taylor error solves the old affine equation
with the explicit quadratic forcing. -/
theorem slowQuadraticRemainder_equation {s α : ℝ} (F G : NewtonSlowOperatorFrame s α) :
    newtonAnalyticAffineOp α (F.invFast*F.nSlow) (slowGraphQuadraticRemainder F G) =
      F.invFast*slowQuadraticForcing F G := by
  apply Subtype.ext
  ext z
  let w := stripTranslation s α z
  let D := F.qFast.val z
  let n := F.nSlow.val z
  let V := F.slopeResponse (slowExactIncrement F G)
  let Z := slowGraphQuadraticRemainder F G
  let R := slowQuadraticForcing F G
  have hOld := (slow_graph_triangularization F.large F.near F.small F.graph z).1
  have hNew := (slow_graph_triangularization G.large G.near G.small G.graph z).1
  have hV := F.slopeResponse_equation (slowExactIncrement F G) z
  have he : D*Z.val z-n*Z.val w = R.val z := by
    change F.N.lam.val z*F.P.val z+F.N.b.val z =
      F.P.val w*(F.N.a.val z+F.N.c.val z*F.P.val z) at hOld
    change G.N.lam.val z*G.P.val z+G.N.b.val z =
      G.P.val w*(G.N.a.val z+G.N.c.val z*G.P.val z) at hNew
    change (F.N.lam.val z-F.N.c.val z*F.P.val w)*V.val z-
      (F.N.a.val z+F.N.c.val z*F.P.val z)*V.val w =
      (G.N.a.val z-F.N.a.val z)*F.P.val w-(G.N.b.val z-F.N.b.val z)-
      (G.N.lam.val z-F.N.lam.val z)*F.P.val z+
      (G.N.c.val z-F.N.c.val z)*F.P.val w*F.P.val z at hV
    change (F.N.lam.val z-F.N.c.val z*F.P.val w)*(G.P.val z-F.P.val z-V.val z)-
      (F.N.a.val z+F.N.c.val z*F.P.val z)*(G.P.val w-F.P.val w-V.val w) =
      (G.N.a.val z-F.N.a.val z)*(G.P.val w-F.P.val w)-
      (G.N.lam.val z-F.N.lam.val z)*(G.P.val z-F.P.val z)+
      F.N.c.val z*(G.P.val w-F.P.val w)*(G.P.val z-F.P.val z)+
      (G.N.c.val z-F.N.c.val z)*(G.P.val w*(G.P.val z-F.P.val z)+
        (G.P.val w-F.P.val w)*F.P.val z)
    linear_combination hNew-hOld-hV
  have hD : D ≠ 0 := norm_pos_iff.mp ((by norm_num : (0 : ℝ)<5/2).trans_le (F.fastLower z))
  have hh := congrArg (fun v : ℂ => D⁻¹*v) he
  change Z.val z-(D⁻¹*n)*Z.val w = D⁻¹*R.val z
  simpa only [mul_sub,← mul_assoc,inv_mul_cancel₀ hD,one_mul] using hh

private theorem strip_mul_bound {s A B : ℝ} {a b : StripFunction s}
    (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) : ‖a*b‖ ≤ A*B :=
  (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

theorem slowQuadraticForcing_size {s α d : ℝ} (F G : NewtonSlowOperatorFrame s α)
    (hd : NormalBlockBound (newtonIncrementBlock (slowExactIncrement F G)) d) :
    ‖(slowQuadraticForcing F G).val‖ ≤ (11/2)*d^2 := by
  let H := slowExactIncrement F G
  let W := (G.P-F.P).val
  let O := stripShift α W
  let U := stripShift α G.P.val
  let P := F.P.val
  have hW : ‖W‖ ≤ 2*d := slow_graph_finite_size _ _ hd
  have hO : ‖O‖ ≤ 2*d := (stripShift_norm_le α W).trans hW
  have hU : ‖U‖ ≤ 1/4 := (stripShift_norm_le α _).trans G.small
  have h1 := strip_mul_bound hd.a hO
  have h2 := strip_mul_bound hd.lam hW
  have h3 := strip_mul_bound (strip_mul_bound (NewtonSlowOperatorFrame_c_bound F) hO) hW
  have h4 := strip_mul_bound hd.c
    ((norm_add_le _ _).trans (add_le_add (strip_mul_bound hU hW) (strip_mul_bound hO F.small)))
  change ‖H.2.2.2.val*O-H.1.val*W+F.N.c.val*O*W+H.2.2.1.val*(U*W+O*P)‖ ≤ _
  exact ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3)) h4)).trans_eq
    (by ring)

theorem slowGraphQuadraticRemainder_size {s α d : ℝ} (F G : NewtonSlowOperatorFrame s α)
    (hd : NormalBlockBound (newtonIncrementBlock (slowExactIncrement F G)) d) :
    ‖(slowGraphQuadraticRemainder F G).val‖ ≤ 5*d^2 := by
  have hi : ‖F.invFast.val‖ ≤ 2/5 :=
    (newtonAnalyticReciprocal_bound F.qFast (by norm_num) F.fastLower).trans_eq (by norm_num)
  have hh := slowQuadraticForcing_size F G hd
  exact (newton_affine_solution_bound F.coefBound (slowQuadraticRemainder_equation F G)).trans
    ((mul_le_mul_of_nonneg_left (strip_mul_bound hi hh) (by norm_num : (0:ℝ)≤2)).trans
      (by nlinarith [sq_nonneg d]))

set_option maxHeartbeats 950000 in
/-- Mixed bound for the explicit quadratic slow-graph forcing. The
change of old frame has two small block factors; changes of the
finite increment have one. -/
theorem slowQuadraticForcing_difference {s α β V d E C : ℝ}
    {F G : NewtonSlowOperatorFrame s α} {F' G' : NewtonSlowOperatorFrame s β}
    (hF : NewtonLogRotationInputs F F' V) (hG : NewtonLogRotationInputs G G' V)
    (hd : NormalBlockBound (newtonIncrementBlock (slowExactIncrement F G)) d)
    (hd' : NormalBlockBound (newtonIncrementBlock (slowExactIncrement F' G')) d)
    (he : NormalBlockBound (newtonIncrementBlock (slowExactIncrement F G-slowExactIncrement F' G')) E)
    (hW : ‖((G.P-F.P)-(G'.P-F'.P)).val‖ ≤ C)
    (hO : ‖(newtonShiftAlg s α (G.P-F.P)-newtonShiftAlg s β (G'.P-F'.P)).val‖ ≤ C) :
    ‖(slowQuadraticForcing F G-slowQuadraticForcing F' G').val‖ ≤ 3*d*C+5*d*E+12*d^2*V := by
  let H := slowExactIncrement F G
  let H' := slowExactIncrement F' G'
  let W := (G.P-F.P).val
  let W' := (G'.P-F'.P).val
  let O := stripShift α W
  let O' := stripShift β W'
  let U := stripShift α G.P.val
  let U' := stripShift β G'.P.val
  let P := F.P.val
  let P' := F'.P.val
  have hb : ‖W‖ ≤ 2*d := slow_graph_finite_size _ _ hd
  have hb' : ‖W'‖ ≤ 2*d := slow_graph_finite_size _ _ hd'
  have ho : ‖O‖ ≤ 2*d := (stripShift_norm_le α W).trans hb
  have ho' : ‖O'‖ ≤ 2*d := (stripShift_norm_le β W').trans hb'
  have hu : ‖U‖ ≤ 1/4 := (stripShift_norm_le α _).trans G.small
  have hu' : ‖U'‖ ≤ 1/4 := (stripShift_norm_le β _).trans G'.small
  have hc := NewtonSlowOperatorFrame_c_bound F
  have h1 := strip_product_difference hd.a ho' he.a hO
  have h2 := strip_product_difference hd.lam hb' he.lam hW
  have h3 := strip_product_difference (strip_mul_bound hc ho) hb'
    (strip_product_difference hc ho' hF.normal.c hO) hW
  have hUq : ‖U*W+O*P-(U'*W'+O'*P')‖ ≤ C/2+8*d*V := by
    rw [show U*W+O*P-(U'*W'+O'*P')=(U*W-U'*W')+(P*O-P'*O') by ring]
    exact ((norm_add_le _ _).trans (add_le_add
      (strip_product_difference hu hb' hG.shifted hW)
      (strip_product_difference F.small ho' hF.slope hO))).trans_eq (by ring)
  have hUv : ‖U'*W'+O'*P'‖ ≤ d :=
    ((norm_add_le _ _).trans (add_le_add (strip_mul_bound hu' hb') (strip_mul_bound ho' F'.small))).trans_eq (by ring)
  have h4 := strip_product_difference hd.c hUv he.c hUq
  change ‖H.2.2.2.val*O-H.1.val*W+F.N.c.val*O*W+H.2.2.1.val*(U*W+O*P)-
    (H'.2.2.2.val*O'-H'.1.val*W'+F'.N.c.val*O'*W'+H'.2.2.1.val*(U'*W'+O'*P'))‖ ≤ _
  rw [show H.2.2.2.val*O-H.1.val*W+F.N.c.val*O*W+H.2.2.1.val*(U*W+O*P)-
    (H'.2.2.2.val*O'-H'.1.val*W'+F'.N.c.val*O'*W'+H'.2.2.1.val*(U'*W'+O'*P')) =
    (H.2.2.2.val*O-H'.2.2.2.val*O')-(H.1.val*W-H'.1.val*W')+
      ((F.N.c.val*O)*W-(F'.N.c.val*O')*W')+
      (H.2.2.1.val*(U*W+O*P)-H'.2.2.1.val*(U'*W'+O'*P')) by ring]
  exact ((norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3)) h4)).trans_eq
    (by ring)

#print axioms slowQuadraticRemainder_equation
#print axioms slowQuadraticForcing_difference

end
end CoupledNewtonData
end BasinCrisis
