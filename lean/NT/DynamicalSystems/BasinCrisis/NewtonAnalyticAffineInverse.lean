import NT.DynamicalSystems.BasinCrisis.NewtonAnalyticStrip

namespace BasinCrisis

open scoped NNReal

noncomputable section

/-- The affine solver's linear operator, with the true shifted
variable coefficient. -/
def newtonAnalyticAffineOp {s : ℝ} (α : ℝ) (a : NewtonAnalytic s) :
    NewtonAnalytic s →ₗ[ℂ] NewtonAnalytic s :=
  LinearMap.id - (LinearMap.mulLeft ℂ a).comp (newtonShiftAlg s α).toLinearMap

private theorem strip_affine_unique_half {s α : ℝ} {a b u v : StripFunction s}
    (ha : ‖a‖ ≤ 1/2)
    (hu : ∀ z, u z = a z * u (stripTranslation s α z) + b z)
    (hv : ∀ z, v z = a z * v (stripTranslation s α z) + b z) : u = v := by
  have hb : ‖u-v‖ ≤ (1/2)*‖u-v‖ := by
    apply (BoundedContinuousFunction.norm_le (by positivity)).2
    intro z
    let w := stripTranslation s α z
    have hpoint : u z - v z = a z * (u w - v w) := by
      rw [hu z, hv z]
      change a z*u w + b z - (a z*v w + b z) = _
      ring
    rw [BoundedContinuousFunction.sub_apply, hpoint, norm_mul]
    exact mul_le_mul ((a.norm_coe_le_norm z).trans ha) ((u-v).norm_coe_le_norm w)
      (norm_nonneg _) (by norm_num)
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm (by linarith) (norm_nonneg _)))

theorem newtonAnalyticAffineOp_bijective {s : ℝ} (α : ℝ) (a : NewtonAnalytic s)
    (ha : ‖a.val‖ ≤ 1/2) : Function.Bijective (newtonAnalyticAffineOp α a) := by
  constructor
  · intro u v h
    apply Subtype.ext
    let b := (newtonAnalyticAffineOp α a v).val
    have hu z : u.val z = a.val z * u.val (stripTranslation s α z) + b z := by
      have he := congrArg (fun g : NewtonAnalytic s => g.val z) h
      change u.val z - a.val z * u.val (stripTranslation s α z) = b z at he
      linear_combination he
    have hv z : v.val z = a.val z * v.val (stripTranslation s α z) + b z := by
      change _ = _ + (v.val z - a.val z * v.val (stripTranslation s α z))
      ring
    exact strip_affine_unique_half ha hu hv
  · intro b
    have ha' : ‖a.val‖ ≤ ((1/2 : ℝ≥0) : ℝ) := by simpa using ha
    obtain ⟨u, hu, _⟩ :=
      holomorphic_strip_affine_solve α a.val b.val (q := 1/2) (by norm_num) ha' a.property.1 b.property.1
    let v := stripShift 1 u
    have hv (z : fourierStrip s) : v z = a.val z * v (stripTranslation s α z) + b.val z := by
      have hh := hu.1 (stripTranslation s 1 z)
      rw [a.property.2 z, b.property.2 z, stripTranslation_comm s α 1 z] at hh
      exact hh
    have hp : StripPeriodic u := by
      have h := strip_affine_unique_half ha hv hu.1
      exact fun z => congrArg (fun w : StripFunction s => w z) h
    refine ⟨⟨u, hu.2.1, hp⟩, Subtype.ext ?_⟩
    ext z
    change u z - a.val z * u (stripTranslation s α z) = b.val z
    linear_combination hu.1 z

/-- The bounded linear inverse used for variation of the slow graph. -/
def newtonAnalyticAffineInverse {s : ℝ} (α : ℝ) (a : NewtonAnalytic s)
    (ha : ‖a.val‖ ≤ 1/2) : NewtonAnalytic s →ₗ[ℂ] NewtonAnalytic s :=
  (LinearEquiv.ofBijective (newtonAnalyticAffineOp α a) (newtonAnalyticAffineOp_bijective α a ha)).symm.toLinearMap

theorem newtonAnalyticAffineInverse_equation {s : ℝ} (α : ℝ) (a : NewtonAnalytic s)
    (ha : ‖a.val‖ ≤ 1/2) (b : NewtonAnalytic s) :
    newtonAnalyticAffineOp α a (newtonAnalyticAffineInverse α a ha b) = b :=
  (LinearEquiv.ofBijective (newtonAnalyticAffineOp α a) (newtonAnalyticAffineOp_bijective α a ha)).apply_symm_apply b

theorem newtonAnalyticAffineInverse_bound {s : ℝ} (α : ℝ) (a : NewtonAnalytic s)
    (ha : ‖a.val‖ ≤ 1/2) (b : NewtonAnalytic s) :
    ‖(newtonAnalyticAffineInverse α a ha b).val‖ ≤ 2*‖b.val‖ := by
  let u := newtonAnalyticAffineInverse α a ha b
  have hup z : u.val z = a.val z * u.val (stripTranslation s α z) + b.val z := by
    have he := congrArg (fun g : NewtonAnalytic s => g.val z) (newtonAnalyticAffineInverse_equation α a ha b)
    change u.val z - a.val z * u.val (stripTranslation s α z) = b.val z at he
    linear_combination he
  have hsup : ‖u.val‖ ≤ (1/2)*‖u.val‖ + ‖b.val‖ := by
    apply (BoundedContinuousFunction.norm_le (by positivity)).2
    intro z
    rw [hup z]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    exact add_le_add (mul_le_mul ((a.val.norm_coe_le_norm z).trans ha)
      (u.val.norm_coe_le_norm (stripTranslation s α z)) (norm_nonneg _) (by norm_num))
      (b.val.norm_coe_le_norm z)
  change ‖u.val‖ ≤ _
  linarith

def newtonAnalyticReciprocal {s D : ℝ} (f : NewtonAnalytic s) (hD : 0 < D)
    (h : ∀ z, D ≤ ‖f.val z‖) : NewtonAnalytic s :=
  ⟨stripReciprocal f.val hD h, stripReciprocal_holomorphic hD h f.property.1, fun z => by
    simp only [stripReciprocal_apply, f.property.2 z]⟩

theorem newtonAnalyticReciprocal_apply {s D : ℝ} (f : NewtonAnalytic s) (hD : 0 < D)
    (h : ∀ z, D ≤ ‖f.val z‖) (z : fourierStrip s) :
    (newtonAnalyticReciprocal f hD h).val z = (f.val z)⁻¹ := rfl

theorem newtonAnalyticReciprocal_bound {s D : ℝ} (f : NewtonAnalytic s) (hD : 0 < D)
    (h : ∀ z, D ≤ ‖f.val z‖) : ‖(newtonAnalyticReciprocal f hD h).val‖ ≤ D⁻¹ :=
  stripReciprocal_norm_le f.val hD h

#print axioms newtonAnalyticAffineOp_bijective
#print axioms newtonAnalyticAffineInverse_equation
#print axioms newtonAnalyticAffineInverse_bound

end
end BasinCrisis
