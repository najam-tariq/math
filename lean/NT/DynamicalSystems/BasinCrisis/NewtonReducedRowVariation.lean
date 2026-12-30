import NT.DynamicalSystems.BasinCrisis.NewtonTangentPivotRotation

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- Adding a changing scalar multiple to the actual analytic row
retains the old scalar size in its coefficient change. -/
theorem newton_affine_row_sum_difference {s K D W E A : ℝ}
    {a b : ℂ} {f g u v : NewtonAnalytic s}
    (hu : ‖u.val‖ ≤ K) (hd : ‖(u-v).val‖ ≤ D)
    (hb : ‖b‖ ≤ W) (ha : ‖a-b‖ ≤ E) (hf : ‖(f-g).val‖ ≤ A) :
    ‖(f+a • u-(g+b • v)).val‖ ≤ A+K*E+D*W := by
  change ‖f.val+a • u.val-(g.val+b • v.val)‖ ≤ _
  rw [show f.val+a • u.val-(g.val+b • v.val) = (f.val-g.val)+(a • u.val-b • v.val) by module]
  exact ((norm_add_le _ _).trans (add_le_add hf (strip_smul_comparison hu hd hb ha))).trans_eq (by ring)

theorem newton_affine_row_sub_difference {s K D W E A : ℝ}
    {a b : ℂ} {f g u v : NewtonAnalytic s}
    (hu : ‖u.val‖ ≤ K) (hd : ‖(u-v).val‖ ≤ D)
    (hb : ‖b‖ ≤ W) (ha : ‖a-b‖ ≤ E) (hf : ‖(f-g).val‖ ≤ A) :
    ‖(f-a • u-(g-b • v)).val‖ ≤ A+K*E+D*W := by
  change ‖f.val-a • u.val-(g.val-b • v.val)‖ ≤ _
  rw [show f.val-a • u.val-(g.val-b • v.val) = (f.val-g.val)-(a • u.val-b • v.val) by module]
  exact ((norm_sub_le _ _).trans (add_le_add hf (strip_smul_comparison hu hd hb ha))).trans_eq (by ring)

theorem newton_affine_row_neg_difference {s K D W E A : ℝ}
    {a b : ℂ} {f g u v : NewtonAnalytic s}
    (hu : ‖u.val‖ ≤ K) (hd : ‖(u-v).val‖ ≤ D)
    (hb : ‖b‖ ≤ W) (ha : ‖a-b‖ ≤ E) (hf : ‖(f-g).val‖ ≤ A) :
    ‖(-(f+a • u)- -(g+b • v)).val‖ ≤ A+K*E+D*W := by
  change ‖-(f.val+a • u.val)- -(g.val+b • v.val)‖ ≤ _
  rw [show -(f.val+a • u.val)- -(g.val+b • v.val) =
    -(f.val+a • u.val-(g.val+b • v.val)) by abel,norm_neg]
  exact newton_affine_row_sum_difference hu hd hb ha hf

/-- From the checked slow mean, pass to both actual expanding
response directions and both actual mean-zero cohomology data. -/
theorem reduced_slow_rows_rotation_variation {s K L U V W B D E F G P Q : ℝ}
    (hs : 0 < s)
    (I J : CoupledNewtonData (NewtonAnalytic s)) (x0 xm xv y0 ym yv : NewtonAnalytic s)
    (hxm : ‖xm.val‖ ≤ K)
    (hM : ‖(I.slowColumnM xm).val‖ ≤ L) (hDm : ‖(I.slowColumnM xm-J.slowColumnM ym).val‖ ≤ B)
    (hD0 : ‖(I.slowData x0-J.slowData y0).val‖ ≤ P)
    (hDv : ‖(I.slowColumnV xv-J.slowColumnV yv).val‖ ≤ Q)
    (hd0 : ‖(x0-y0).val‖ ≤ D) (hdm : ‖(xm-ym).val‖ ≤ W) (hdv : ‖(xv-yv).val‖ ≤ E) :
    let S := I.reduceSlow (newtonMean hs) x0 xm xv
    let T := J.reduceSlow (newtonMean hs) y0 ym yv
    ‖T.m0‖ ≤ U → ‖T.mv‖ ≤ V → ‖S.m0-T.m0‖ ≤ F → ‖S.mv-T.mv‖ ≤ G →
    ‖(S.fast0-T.fast0).val‖ ≤ D+K*F+W*U ∧
      ‖(S.fastv-T.fastv).val‖ ≤ E+K*G+W*V ∧
      ‖(S.slow0-T.slow0).val‖ ≤ P+L*F+B*U ∧
      ‖(S.slowv-T.slowv).val‖ ≤ Q+L*G+B*V := by
  intro S T hm0 hmv hd0' hdv'
  exact ⟨newton_affine_row_sum_difference hxm hdm hm0 hd0' hd0,
    newton_affine_row_sum_difference hxm hdm hmv hdv' hdv,
    newton_affine_row_sub_difference hM hDm hm0 hd0' hD0,
    newton_affine_row_neg_difference hM hDm hmv hdv' hDv⟩

/-- Pass the actual tangent scalar comparison to the two normalized
right-hand sides used by the final top cohomology solves. -/
theorem reduced_tangent_rows_rotation_variation {s L D U V A B E F : ℝ}
    (hs : 0 < s)
    (I J : CoupledNewtonData (NewtonAnalytic s)) (S T : NewtonSlowReduction (NewtonAnalytic s))
    (y0 yv z0 zv : NewtonAnalytic s)
    (hCol : ‖(I.tangentColumn S yv).val‖ ≤ L)
    (hDCol : ‖(I.tangentColumn S yv-J.tangentColumn T zv).val‖ ≤ D)
    (hData : ‖(I.tangentData S y0-J.tangentData T z0).val‖ ≤ A)
    (hOldT : ‖(I.T-J.T).val‖ ≤ B) :
    let F₁ := I.reduceTangent (newtonMean hs) S y0 yv
    let F₂ := J.reduceTangent (newtonMean hs) T z0 zv
    ‖F₂.v0‖ ≤ U → ‖F₂.vq‖ ≤ V → ‖F₁.v0-F₂.v0‖ ≤ E → ‖F₁.vq-F₂.vq‖ ≤ F →
    ‖(F₁.tangent0-F₂.tangent0).val‖ ≤ A+L*E+D*U ∧
      ‖(F₁.tangentq-F₂.tangentq).val‖ ≤ B+L*F+D*V := by
  intro F₁ F₂ h₀ hq hd₀ hdq
  exact ⟨newton_affine_row_sub_difference hCol hDCol h₀ hd₀ hData,
    newton_affine_row_neg_difference hCol hDCol hq hdq hOldT⟩

#print axioms reduced_slow_rows_rotation_variation
#print axioms reduced_tangent_rows_rotation_variation

end
end CoupledNewtonData
end BasinCrisis
