import NT.DynamicalSystems.BasinCrisis.CoupledNewtonPivotBounds
import NT.DynamicalSystems.BasinCrisis.CoupledNewtonBudget
import NT.DynamicalSystems.BasinCrisis.NewtonAnalyticAffineInverse
import NT.DynamicalSystems.BasinCrisis.NewtonCauchy

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- The difference of the two actual strip translations has one
Cauchy loss. Restricting is necessary only for the angle-change
term, not for a change of the function being shifted. -/
theorem newton_restricted_shift_variation {R s : ℝ} (h : s < R)
    (α β : ℝ) (v : NewtonAnalytic R) :
    ‖(newtonRestrict h.le (newtonShiftAlg R α v-newtonShiftAlg R β v)).val‖ ≤
      (‖v.val‖/((R-s)/2))*|α-β| := by
  have hg := half_pos (sub_pos.mpr h)
  apply (BoundedContinuousFunction.norm_le (by positivity)).2
  intro z
  let f := stripExtend v.val
  have hv (u : ℂ) (hu : u ∈ fourierStrip R) : ‖f u‖ ≤ ‖v.val‖ := by
    rw [show f u = v.val ⟨u,hu⟩ from stripExtend_apply _ hu]
    exact v.val.norm_coe_le_norm _
  have hzα : ((z:ℂ)+(α:ℂ)) ∈ fourierStrip R := strip_real_add_mem (lt_trans z.property h) α
  have hzβ : ((z:ℂ)+(β:ℂ)) ∈ fourierStrip R := strip_real_add_mem (lt_trans z.property h) β
  have hshift := newton_strip_shift_bound h v.property.1 hv z.property.le α β
  change ‖f ((z:ℂ)+(α:ℂ))-f ((z:ℂ)+(β:ℂ))‖ ≤ _ at hshift
  rw [show f ((z:ℂ)+(α:ℂ)) = v.val ⟨_,hzα⟩ from stripExtend_apply _ hzα,
      show f ((z:ℂ)+(β:ℂ)) = v.val ⟨_,hzβ⟩ from stripExtend_apply _ hzβ] at hshift
  exact hshift

/-- Vary the angle and the coefficients in the expanding inverse.
The estimate uses the very solutions of the two expanding equations
and only one extra loss for translating the old solution. -/
theorem newton_fast_inverse_rotation_variation
    {R s α β : ℝ} (h : s < R)
    (Λ Λβ f g u v : NewtonAnalytic R)
    (hΛ : ∀ z, (5/2:ℝ) ≤ ‖Λ.val z‖)
    (hu : newtonFast α Λ u = f) (hv : newtonFast β Λβ v = g) :
    ‖(newtonRestrict h.le (u-v)).val‖ ≤ (2/3)*
      (‖(f-g).val‖ + ‖(Λ-Λβ).val‖*‖v.val‖ + (‖v.val‖/((R-s)/2))*|α-β|) := by
  let φ := newtonRestrict h.le
  let A := newtonShiftAlg R α
  let B := newtonShiftAlg R β
  let res := φ (f-g) - φ ((Λ-Λβ)*v) + φ (A v-B v)
  have he : newtonFast α (φ Λ) (φ (u-v)) = res := by
    change Λ*u-A u = f at hu
    change Λβ*v-B v = g at hv
    change φ Λ*φ (u-v)-φ (A (u-v)) =
      φ (f-g)-φ ((Λ-Λβ)*v)+φ (A v-B v)
    rw [map_sub A]
    simp only [map_sub φ,map_mul φ,← hu,← hv]
    ring
  have hsmall : ‖res.val‖ ≤
      ‖(f-g).val‖ + ‖(Λ-Λβ).val‖*‖v.val‖ + (‖v.val‖/((R-s)/2))*|α-β| := by
    change ‖(φ (f-g)).val-(φ ((Λ-Λβ)*v)).val+(φ (A v-B v)).val‖ ≤ _
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add (newtonRestrict_val_norm_le h.le _)
        ((newtonRestrict_val_norm_le h.le _).trans (norm_mul_le _ _))))
      (newton_restricted_shift_variation h α β v))
  have hΛ' (z : fourierStrip s) : (5/2:ℝ) ≤ ‖(φ Λ).val z‖ := hΛ (stripInclusion h.le z)
  exact (newtonFast_solution_bound hΛ' he).trans (mul_le_mul_of_nonneg_left hsmall (by norm_num))

/-- The same-strip estimate applies to any solution of the affine
operator equation, not only to its chosen inverse representative. -/
theorem newton_affine_solution_bound {s α : ℝ} {a f u : NewtonAnalytic s}
    (ha : ‖a.val‖ ≤ 1/2) (hu : newtonAnalyticAffineOp α a u = f) :
    ‖u.val‖ ≤ 2*‖f.val‖ := by
  have he := (newtonAnalyticAffineOp_bijective α a ha).1
    (hu.trans (newtonAnalyticAffineInverse_equation α a ha f).symm)
  rw [he]
  exact newtonAnalyticAffineInverse_bound α a ha f

/-- Resolvent comparison for the bounded slow affine solve.
The coefficient changes on the wider strip; the change of the
rotation loses only the width needed to differentiate the old
solution. -/
theorem newton_affine_inverse_rotation_variation {R s α β : ℝ}
    (h : s < R) (a b f g u v : NewtonAnalytic R) (ha : ‖a.val‖ ≤ 1/2)
    (hu : newtonAnalyticAffineOp α a u = f) (hv : newtonAnalyticAffineOp β b v = g) :
    ‖(newtonRestrict h.le (u-v)).val‖ ≤ 2*
      (‖(f-g).val‖ + ‖(a-b).val‖*‖v.val‖ +
        (1/2)*(‖v.val‖/((R-s)/2))*|α-β|) := by
  let φ := newtonRestrict h.le
  let A := newtonShiftAlg R α
  let B := newtonShiftAlg R β
  let res := φ (f-g) + φ ((a-b)*B v) + φ (a*(A v-B v))
  have he : newtonAnalyticAffineOp α (φ a) (φ (u-v)) = res := by
    change u-a*A u = f at hu
    change v-b*B v = g at hv
    change φ (u-v)-φ a*φ (A (u-v)) =
      φ (f-g)+φ ((a-b)*B v)+φ (a*(A v-B v))
    rw [map_sub A]
    simp only [map_sub φ,map_mul φ,← hu,← hv]
    ring
  have hBv : ‖(B v).val‖ ≤ ‖v.val‖ := stripShift_norm_le _ _
  have hc := (newtonRestrict_val_norm_le h.le ((a-b)*B v)).trans
    ((norm_mul_le (a-b).val (B v).val).trans (mul_le_mul_of_nonneg_left hBv (norm_nonneg _)))
  have hD : ‖(φ (a*(A v-B v))).val‖ ≤ (1/2)*(‖v.val‖/((R-s)/2))*|α-β| := by
    rw [map_mul φ]
    have hd := newton_restricted_shift_variation h α β v
    have hfa := (newtonRestrict_val_norm_le h.le a).trans ha
    exact (norm_mul_le _ _).trans ((mul_le_mul hfa hd (norm_nonneg _) (by norm_num)).trans_eq
      (by ring))
  have hsmall : ‖res.val‖ ≤
      ‖(f-g).val‖ + ‖(a-b).val‖*‖v.val‖ + (1/2)*(‖v.val‖/((R-s)/2))*|α-β| := by
    change ‖(φ (f-g)).val+(φ ((a-b)*B v)).val+(φ (a*(A v-B v))).val‖ ≤ _
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add (newtonRestrict_val_norm_le h.le _) hc)) hD)
  exact (newton_affine_solution_bound ((newtonRestrict_val_norm_le h.le a).trans ha) he).trans
    (mul_le_mul_of_nonneg_left hsmall (by norm_num))

#print axioms newton_restricted_shift_variation
#print axioms newton_fast_inverse_rotation_variation
#print axioms newton_affine_inverse_rotation_variation

end
end CoupledNewtonData
end BasinCrisis
