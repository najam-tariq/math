import NT.DynamicalSystems.BasinCrisis.NewtonSlowPivotRotation

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

theorem strip_smul_comparison {s K D W E : ℝ} {a b : ℂ} {u v : StripFunction s}
    (hu : ‖u‖ ≤ K) (hv : ‖u-v‖ ≤ D) (hb : ‖b‖ ≤ W) (ha : ‖a-b‖ ≤ E) :
    ‖a • u-b • v‖ ≤ K*E+D*W := by
  rw [show a • u-b • v = (a-b) • u+b • (u-v) by module]
  have h₁ : ‖(a-b) • u‖ ≤ E*K := (norm_smul_le _ _).trans
    (mul_le_mul ha hu (norm_nonneg _) ((norm_nonneg _).trans ha))
  have h₂ : ‖b • (u-v)‖ ≤ W*D := (norm_smul_le _ _).trans
    (mul_le_mul hb hv (norm_nonneg _) ((norm_nonneg _).trans hb))
  exact ((norm_add_le _ _).trans (add_le_add h₁ h₂)).trans_eq (by ring)

private theorem strip_mul_bound {s A B : ℝ} {f g : StripFunction s}
    (hf : ‖f‖ ≤ A) (hg : ‖g‖ ≤ B) : ‖f*g‖ ≤ A*B :=
  (norm_mul_le _ _).trans (mul_le_mul hf hg (norm_nonneg _) ((norm_nonneg _).trans hf))

set_option maxHeartbeats 700000 in
/-- The actual tangent scalar division, with its fast response, solved
slow cohomology response, and retained height-to-phase shear. -/
theorem reduce_tangent_pivot_rotation_variation {s b K D E A X Y : ℝ}
    (hs : 0 < s) (hb : 0 < b)
    (B C : CoupledNewtonData (NewtonAnalytic s)) (S T : NewtonSlowReduction (NewtonAnalytic s))
    (y0 yv z0 zv : NewtonAnalytic s)
    (hB : NewtonColumnsBound B K) (hC : NewtonColumnsBound C K)
    (hD : NewtonColumnsBound (retainedTopDifference B C) D)
    (hE : NewtonResidualsBound C E)
    (hA : NewtonResidualsBound (retainedTopDifference B C) A)
    (hf0 : ‖T.fast0.val‖ ≤ E) (hfq : ‖T.fastv.val‖ ≤ K)
    (hs0 : ‖z0.val‖ ≤ E) (hsq : ‖zv.val‖ ≤ K)
    (hm0 : ‖T.m0‖ ≤ E) (hmq : ‖T.mv‖ ≤ K)
    (hdf0 : ‖(S.fast0-T.fast0).val‖ ≤ X) (hdfq : ‖(S.fastv-T.fastv).val‖ ≤ Y)
    (hds0 : ‖(y0-z0).val‖ ≤ X) (hdsq : ‖(yv-zv).val‖ ≤ Y)
    (hdm0 : ‖S.m0-T.m0‖ ≤ X) (hdmq : ‖S.mv-T.mv‖ ≤ Y)
    (hpB : b ≤ ‖newtonMean hs (B.tangentColumn S yv)‖)
    (hpC : b ≤ ‖newtonMean hs (C.tangentColumn T zv)‖) :
    let W := B.reduceTangent (newtonMean hs) S y0 yv
    let Z := C.reduceTangent (newtonMean hs) T z0 zv
    let L := D+3*(K*Y+D*K)
    let P := A+3*(K*X+D*E)
    ‖(B.tangentColumn S yv-C.tangentColumn T zv).val‖ ≤ L ∧
    ‖W.v0-Z.v0‖ ≤ P/b+((1+3*K)*E)*L/b^2 ∧ ‖W.vq-Z.vq‖ ≤ D/b+K*L/b^2 := by
  let L := D+3*(K*Y+D*K)
  let P := A+3*(K*X+D*E)
  have hUf := strip_product_difference hB.U hfq hD.U hdfq
  have hTf := strip_product_difference hB.T hsq hD.T hdsq
  have hMf := strip_smul_comparison hB.tm hD.tm hmq hdmq
  have hUf0 := strip_product_difference hB.U hf0 hD.U hdf0
  have hTf0 := strip_product_difference hB.T hs0 hD.T hds0
  have hMf0 := strip_smul_comparison hB.tm hD.tm hm0 hdm0
  let x := B.U.val*S.fastv.val
  let x' := C.U.val*T.fastv.val
  let y := B.T.val*yv.val
  let y' := C.T.val*zv.val
  let m := S.mv • B.tm.val
  let m' := T.mv • C.tm.val
  have hCol : ‖(B.tangentColumn S yv-C.tangentColumn T zv).val‖ ≤ L := by
    change ‖x+y+m+B.tv.val-(x'+y'+m'+C.tv.val)‖ ≤ _
    rw [show x+y+m+B.tv.val-(x'+y'+m'+C.tv.val) =
      (x-x')+(y-y')+(m-m')+(B.tv.val-C.tv.val) by
      clear hUf hTf hMf hUf0 hTf0 hMf0
      ring]
    exact ((norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hUf hTf)) hMf))
      hD.tv)).trans_eq (by unfold L; ring)
  let u := B.U.val*S.fast0.val
  let u' := C.U.val*T.fast0.val
  let v := B.T.val*y0.val
  let v' := C.T.val*z0.val
  let a := S.m0 • B.tm.val
  let a' := T.m0 • C.tm.val
  have hPart : ‖(B.tangentData S y0-C.tangentData T z0).val‖ ≤ P := by
    change ‖B.tangentRhs.val-u-v-a-(C.tangentRhs.val-u'-v'-a')‖ ≤ _
    rw [show B.tangentRhs.val-u-v-a-(C.tangentRhs.val-u'-v'-a') =
      (B.tangentRhs.val-C.tangentRhs.val)-(u-u')-(v-v')-(a-a') by ring]
    exact ((norm_sub_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add hA.tangent hUf0)) hTf0))
      hMf0)).trans_eq (by unfold P; ring)
  have hOld : ‖(C.tangentData T z0).val‖ ≤ (1+3*K)*E := by
    have ha : ‖a'‖ ≤ K*E := ((norm_smul_le _ _).trans
      (mul_le_mul hm0 hC.tm (norm_nonneg _) ((norm_nonneg _).trans hm0))).trans_eq (by ring)
    change ‖C.tangentRhs.val-u'-v'-a'‖ ≤ _
    exact ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans
      (add_le_add ((norm_sub_le _ _).trans (add_le_add hE.tangent
        (strip_mul_bound hC.U hf0))) (strip_mul_bound hC.T hs0))) ha)).trans_eq (by ring)
  have hN : ‖(-C.T).val‖ ≤ K := by
    change ‖-C.T.val‖ ≤ _
    rw [norm_neg]
    exact hC.T
  have hN' : ‖(-B.T - -C.T).val‖ ≤ D := by
    change ‖-B.T.val- -C.T.val‖ ≤ _
    rw [show -B.T.val- -C.T.val = -(B.T.val-C.T.val) by ring,norm_neg]
    exact hD.T
  refine ⟨hCol,newtonMean_quotient_comparison hs hb _ _ _ _ hpB hpC hPart hOld hCol,?_⟩
  simpa only [map_neg] using newtonMean_quotient_comparison hs hb _ _ _ _ hpB hpC hN' hN hCol

#print axioms reduce_tangent_pivot_rotation_variation

end
end CoupledNewtonData
end BasinCrisis
