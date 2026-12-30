import NT.AlgebraicGeometry.CechCohomology.BlockGeometry

open Set Topology
open scoped unitInterval

namespace SerreFAC.Block
noncomputable section

abbrev Positive := ↥(Ioi (0:ℝ))
abbrev Direction := ↥(Metric.sphere (0:Plane) 1)
abbrev NonzeroPlane := {x : Plane // x≠0}

theorem dir_norm (u : Direction) : ‖u.val‖ = 1 :=
  by simpa only [Metric.mem_sphere,dist_zero_right] using u.property

def direction (p : NonzeroPlane) : Direction :=
  ⟨‖p.val‖⁻¹ • p.val, by
    rw [Metric.mem_sphere,dist_zero_right,norm_smul,Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr p.property)]⟩

def radius (p : NonzeroPlane) : Positive :=
  ⟨‖p.val‖,norm_pos_iff.mpr p.property⟩

theorem direction_continuous : Continuous direction := by
  apply Continuous.subtype_mk
  change Continuous (fun p : NonzeroPlane => ‖p.val‖⁻¹ • p.val)
  exact (continuous_subtype_val.norm.inv₀ (fun p => norm_ne_zero_iff.mpr p.property)).smul
    continuous_subtype_val

theorem radius_continuous : Continuous radius := continuous_subtype_val.norm.subtype_mk _

theorem scale_norm (r : Positive) (u : Direction) : ‖r.val • u.val‖=r.val := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg r.property.le,dir_norm,mul_one]

def cartesian (q : Positive × Direction) : NonzeroPlane :=
  ⟨q.1.val • q.2.val,by
    intro hz
    exact q.1.property.ne' ((scale_norm q.1 q.2).symm.trans (by rw [hz,norm_zero]))⟩

def polar : NonzeroPlane ≃ₜ (Positive × Direction) where
  toFun := fun p => (radius p,direction p)
  invFun := cartesian
  left_inv := fun p => by
    apply Subtype.ext
    change ‖p.val‖ • (‖p.val‖⁻¹ • p.val) = p.val
    rw [smul_smul,mul_inv_cancel₀ (norm_ne_zero_iff.mpr p.property),one_smul]
  right_inv := fun q => by
    apply Prod.ext
    · exact Subtype.ext (scale_norm q.1 q.2)
    · apply Subtype.ext
      change ‖q.1.val • q.2.val‖⁻¹ • (q.1.val • q.2.val) = q.2.val
      rw [scale_norm,smul_smul,inv_mul_cancel₀ q.1.property.ne',one_smul]
  continuous_toFun := radius_continuous.prodMk direction_continuous
  continuous_invFun := by
    apply Continuous.subtype_mk
    exact (continuous_subtype_val.comp continuous_fst).smul (continuous_subtype_val.comp continuous_snd)

abbrev Punctured := {p : Cylinder // p.val.1≠0}

def makePolar (p : Punctured) : (Positive × Direction) × ℝ :=
  (polar ⟨p.val.val.1,p.property⟩,p.val.val.2)

def PolarRange : Set ((Positive × Direction) × ℝ) :=
  {q | q.1.1.val < 2 ∧ q.2∈Ioo (-3:ℝ) 3}

theorem polarRange_open : IsOpen PolarRange := by
  have h₁ : IsOpen {q : (Positive × Direction) × ℝ | q.1.1.val < 2} :=
    isOpen_lt (by fun_prop) continuous_const
  have h₂ : IsOpen (Prod.snd ⁻¹' Ioo (-3:ℝ) 3 : Set ((Positive × Direction) × ℝ)) :=
    isOpen_Ioo.preimage continuous_snd
  exact h₁.inter h₂

def polarCylinder : Punctured ≃ₜ ↥PolarRange where
  toFun := fun p => ⟨makePolar p,p.val.property⟩
  invFun := fun q => ⟨⟨((cartesian q.val.1).val,q.val.2),⟨by
    change ‖q.val.1.1.val • q.val.1.2.val‖<2
    rw [scale_norm]
    exact q.property.1,q.property.2⟩⟩,(cartesian q.val.1).property⟩
  left_inv := fun p => by
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · exact congrArg Subtype.val (polar.left_inv ⟨p.val.val.1,p.property⟩)
    · rfl
  right_inv := fun q => by
    apply Subtype.ext
    apply Prod.ext
    · exact polar.right_inv q.val.1
    · rfl
  continuous_toFun := by
    apply Continuous.subtype_mk
    have hc : Continuous (fun p : Punctured => (⟨p.val.val.1,p.property⟩ : NonzeroPlane)) :=
      (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _
    exact (polar.continuous.comp hc).prodMk (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))
  continuous_invFun := by
    apply Continuous.subtype_mk
    apply Continuous.subtype_mk
    exact ((continuous_subtype_val.comp polar.symm.continuous).comp
      (continuous_fst.comp continuous_subtype_val)).prodMk (continuous_snd.comp continuous_subtype_val)

theorem puncture_open : IsOpen {p : Cylinder | p.val.1≠(0:Plane)} :=
  isOpen_ne_fun (continuous_fst.comp continuous_subtype_val) continuous_const

#print axioms polarCylinder

end
end SerreFAC.Block
