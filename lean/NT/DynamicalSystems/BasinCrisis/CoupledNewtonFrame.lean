import NT.DynamicalSystems.BasinCrisis.SlowProjectiveLine

namespace BasinCrisis

noncomputable section

abbrev NewtonFrameVec := ℂ × ℂ × ℂ

private theorem newton_smul_phase (c : ℂ) (v : NewtonFrameVec) : (c • v).1 = c * v.1 := rfl
private theorem newton_smul_fast (c : ℂ) (v : NewtonFrameVec) : (c • v).2.1 = c * v.2.1 := rfl
private theorem newton_smul_slow (c : ℂ) (v : NewtonFrameVec) : (c • v).2.2 = c * v.2.2 := rfl

def newtonTangentUnit : NewtonFrameVec := (1, 0, 0)
def newtonFastUnit : NewtonFrameVec := (0, 1, 0)
def newtonSlowUnit : NewtonFrameVec := (0, 0, 1)

/-- The actual tangent frame `[K', e_x, e_z]` is invertible as soon as
the phase component of the tangent is nonzero. -/
def newtonBaseFrame (t : NewtonFrameVec) (ht : t.1 ≠ 0) : NewtonFrameVec ≃ₗ[ℂ] NewtonFrameVec where
  toFun v := (v.1 * t.1, v.1 * t.2.1 + v.2.1, v.1 * t.2.2 + v.2.2)
  invFun v := (v.1 / t.1, v.2.1 - (v.1 / t.1) * t.2.1, v.2.2 - (v.1 / t.1) * t.2.2)
  left_inv v := by
    simp only [mul_div_cancel_right₀ _ ht, add_sub_cancel_left]
  right_inv v := by
    simp only [div_mul_cancel₀ _ ht, add_sub_cancel]
  map_add' u v := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  map_smul' c v := by
    simp only [RingHom.id_apply, newton_smul_phase, newton_smul_fast, newton_smul_slow, Prod.smul_mk, smul_eq_mul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp only <;> ring

/-- Change the slow basis vector to `e^h(P e_x+e_z)` in the base frame. -/
def newtonSlowFrame (P h : ℂ) : NewtonFrameVec ≃ₗ[ℂ] NewtonFrameVec where
  toFun v := (v.1, v.2.1 + P * (Complex.exp h * v.2.2), Complex.exp h * v.2.2)
  invFun v := (v.1, v.2.1 - P * v.2.2, (Complex.exp h)⁻¹ * v.2.2)
  left_inv v := by
    simp only [add_sub_cancel_right, ← mul_assoc, inv_mul_cancel₀ (Complex.exp_ne_zero _), one_mul]
  right_inv v := by
    simp only [← mul_assoc, mul_inv_cancel₀ (Complex.exp_ne_zero _), one_mul, sub_add_cancel]
  map_add' u v := by
    simp only [Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only <;> ring
  map_smul' c v := by
    simp only [RingHom.id_apply, newton_smul_phase, newton_smul_fast, newton_smul_slow, Prod.smul_mk, smul_eq_mul]
    refine Prod.ext rfl (Prod.ext ?_ ?_) <;> dsimp only <;> ring

def newtonCoupledFrame (t : NewtonFrameVec) (ht : t.1 ≠ 0) (P h : ℂ) :
    NewtonFrameVec ≃ₗ[ℂ] NewtonFrameVec :=
  (newtonSlowFrame P h).trans (newtonBaseFrame t ht)

theorem newtonBaseFrame_apply_tangent (t : NewtonFrameVec) (ht : t.1 ≠ 0) :
    newtonBaseFrame t ht newtonTangentUnit = t := by
  change (1 * t.1, 1 * t.2.1 + 0, 1 * t.2.2 + 0) = t
  simp

theorem newtonBaseFrame_apply_fast (t : NewtonFrameVec) (ht : t.1 ≠ 0) :
    newtonBaseFrame t ht newtonFastUnit = newtonFastUnit := by
  change (0 * t.1, 0 * t.2.1 + 1, 0 * t.2.2 + 0) = (0,1,0)
  simp

theorem newtonBaseFrame_apply_slow (t : NewtonFrameVec) (ht : t.1 ≠ 0) :
    newtonBaseFrame t ht newtonSlowUnit = newtonSlowUnit := by
  change (0 * t.1, 0 * t.2.1 + 0, 0 * t.2.2 + 1) = (0,0,1)
  simp

/-- Differentiating the actual defect `F(K(z))-K(z+α)` gives the
quantity carried by the first column of the new frame. -/
theorem newton_defect_tangent {F : NewtonFrameVec → NewtonFrameVec} {K : ℂ → NewtonFrameVec}
    {z : ℂ} {α : ℝ} {A : NewtonFrameVec →L[ℂ] NewtonFrameVec} {t t' : NewtonFrameVec}
    (hF : HasFDerivAt F A (K z)) (hK : HasDerivAt K t z)
    (hK' : HasDerivAt K t' (z + (α : ℂ))) :
    HasDerivAt (fun w => F (K w) - K (w + (α : ℂ))) (A t - t') z := by
  have hshift : HasDerivAt (fun w : ℂ => w + (α : ℂ)) 1 z := by
    simpa only [id_eq] using (hasDerivAt_id z).add_const (α : ℂ)
  have hR := hK'.scomp z hshift
  have hS : HasDerivAt (fun w => K (w + (α : ℂ))) t' z := by
    simpa only [one_smul, Function.comp_def, id_eq] using hR
  exact (hF.comp_hasDerivAt z hK).sub hS

/-- The two normal columns of the literal derivative in the initial
tangent frame. Their phase entries are separately retained as shear. -/
def newtonNormalBlock (A : NewtonFrameVec →ₗ[ℂ] NewtonFrameVec) (t' : NewtonFrameVec)
    (ht' : t'.1 ≠ 0) : NormalBlock ℂ :=
  let f := (newtonBaseFrame t' ht').symm (A newtonFastUnit)
  let s := (newtonBaseFrame t' ht').symm (A newtonSlowUnit)
  ⟨f.2.1, s.2.1, f.2.2, s.2.2⟩

/-- Column algebra in the actual perturbed frame. Only the exact
first-column defect and the difference of the slow multiplier from one
are omitted from the retained Newton operator. -/
theorem newtonCoupledFrame_exact {A : NewtonFrameVec →ₗ[ℂ] NewtonFrameVec}
    {t t' : NewtonFrameVec} (ht : t.1 ≠ 0) (ht' : t'.1 ≠ 0)
    {P P' h h' : ℂ}
    (hP : let N := newtonNormalBlock A t' ht'
      N.lam * P + N.b = P' * (N.a + N.c * P))
    (ξ : NewtonFrameVec) :
    let M := newtonCoupledFrame t ht P h
    let M' := newtonCoupledFrame t' ht' P' h'
    let f := (newtonBaseFrame t' ht').symm (A newtonFastUnit)
    let s := (newtonBaseFrame t' ht').symm (A newtonSlowUnit)
    let N := newtonNormalBlock A t' ht'
    let U := f.1
    let T := Complex.exp h * (P * f.1 + s.1)
    let D := Complex.exp (-h') * N.c
    let L := N.lam - P' * N.c
    let n := N.a + N.c * P
    let w := Complex.exp h * Complex.exp (-h') * n
    let E := A t - t'
    M'.symm (A (M ξ)) =
      (ξ.1 + U * ξ.2.1 + T * ξ.2.2, L * ξ.2.1, D * ξ.2.1 + ξ.2.2) +
        ξ.1 • M'.symm E + (0, 0, (w - 1) * ξ.2.2) := by
  let B := newtonBaseFrame t ht
  let B' := newtonBaseFrame t' ht'
  let S := newtonSlowFrame P h
  let S' := newtonSlowFrame P' h'
  let L := B'.symm.toLinearMap.comp A
  have hbase (u : NewtonFrameVec) : B u = u.1 • t + u.2.1 • newtonFastUnit + u.2.2 • newtonSlowUnit := by
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [B, newtonBaseFrame, LinearEquiv.coe_mk, LinearMap.coe_mk,
        AddHom.coe_mk, Prod.fst_add, Prod.snd_add, newton_smul_phase, newton_smul_fast, newton_smul_slow,
        newtonFastUnit, newtonSlowUnit] <;> ring
  have hunit : B'.symm t' = newtonTangentUnit :=
    B'.symm_apply_eq.mpr (newtonBaseFrame_apply_tangent t' ht').symm
  have hAt : L t = newtonTangentUnit + B'.symm (A t - t') := by
    change B'.symm (A t) = _
    rw [map_sub, hunit]
    abel
  let f := L newtonFastUnit
  let s := L newtonSlowUnit
  have hp : f.2.1 * P + s.2.1 = P' * (s.2.2 + f.2.2 * P) := hP
  have hA (u : NewtonFrameVec) : B'.symm (A (B u)) =
      u.1 • newtonTangentUnit + u.1 • B'.symm (A t - t') + u.2.1 • f + u.2.2 • s := by
    change L (B u) = _
    rw [hbase, map_add, map_add, map_smul, map_smul, map_smul, hAt, smul_add, add_assoc]
  have useS : S ξ =
      (ξ.1, ξ.2.1 + P * (Complex.exp h * ξ.2.2), Complex.exp h * ξ.2.2) := rfl
  have useInv (u : NewtonFrameVec) : S'.symm u =
      (u.1, u.2.1 - P' * u.2.2, Complex.exp (-h') * u.2.2) := by
    rw [Complex.exp_neg]
    rfl
  dsimp only
  change S'.symm (B'.symm (A (B (S ξ)))) = _
  have hpart :
      S'.symm ((S ξ).1 • newtonTangentUnit + (S ξ).1 • B'.symm (A t - t') +
        (S ξ).2.1 • f + (S ξ).2.2 • s) =
      S'.symm ((S ξ).1 • newtonTangentUnit + (S ξ).2.1 • f + (S ξ).2.2 • s) +
        (S ξ).1 • S'.symm (B'.symm (A t - t')) := by
    simp only [map_add, map_smul]
    abel
  rw [hA, hpart]
  -- Separate the first-column defect before comparing coordinates.
  have hfcast : (newtonBaseFrame t' ht').symm (A newtonFastUnit) = f := rfl
  have hscast : (newtonBaseFrame t' ht').symm (A newtonSlowUnit) = s := rfl
  have hr : (newtonCoupledFrame t' ht' P' h').symm (A t - t') =
      S'.symm (B'.symm (A t - t')) := rfl
  rw [hr]
  -- Expand only the linear and triangular factors.
  simp only [newtonNormalBlock, hfcast, hscast, useS, useInv, newtonTangentUnit,
    Prod.fst_add, Prod.snd_add, newton_smul_phase, newton_smul_fast, newton_smul_slow]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
    simp only [Prod.fst_add, Prod.snd_add, newton_smul_phase, newton_smul_fast, newton_smul_slow]
  · ring
  · linear_combination Complex.exp h * ξ.2.2 * hp
  · ring

theorem newton_slow_exp_defect {n h h' : ℂ} (hn : n ≠ 0) :
    Complex.exp (Complex.log n + h - h') =
      Complex.exp h * Complex.exp (-h') * n := by
  rw [sub_eq_add_neg, Complex.exp_add, Complex.exp_add, Complex.exp_log hn]
  ring

#print axioms newtonBaseFrame_apply_tangent
#print axioms newton_defect_tangent
#print axioms newtonCoupledFrame_exact
#print axioms newton_slow_exp_defect

end
end BasinCrisis
