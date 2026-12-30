import Mathlib

namespace GaoHan

open Set Module
open scoped RealInnerProductSpace

noncomputable section

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

def axisCircle (a : V) : Set V := {x | ‖x‖=1 ∧ inner ℝ a x = 1/2}

theorem isClosed_axisCircle (a : V) : IsClosed (axisCircle a) :=
  (isClosed_eq continuous_norm continuous_const).inter
    (isClosed_eq ((innerSL ℝ a).continuous) continuous_const)

private theorem two_unit_independent {a b : V} (ha : ‖a‖=1) (hb : ‖b‖=1)
    (hne : b≠a) (hneg : b≠-a) : LinearIndependent ℝ ![a,b] := by
  have ha₀ : a≠0 := by intro h; simp [h] at ha
  apply (LinearIndependent.pair_iff' ha₀).mpr
  intro r hr
  have hd := congrArg norm hr
  rw [norm_smul,Real.norm_eq_abs,ha,hb,mul_one] at hd
  rcases abs_eq (show (0:ℝ)≤1 by norm_num) |>.mp hd with h|h
  · subst r; exact hne (by simpa using hr.symm)
  · subst r; exact hneg (by simpa using hr.symm)

/-- Two cuts of the unit sphere with independent normals meet in at
most two points: the common affine nullspace is a line. For opposite
unit normals the particular cut in this construction is empty. -/
theorem different_axis_cut_finite (hdim : finrank ℝ V=3) {a b : V}
    (ha : ‖a‖=1) (hb : ‖b‖=1) (hne : b≠a) :
    (axisCircle a ∩ axisCircle b).Finite := by
  classical
  by_cases hneg : b=-a
  · apply (Set.finite_empty : (∅ : Set V).Finite).subset
    intro x hx
    rcases hx with ⟨⟨_,hx₁⟩,⟨_,hx₂⟩⟩
    rw [hneg,inner_neg_left,hx₁] at hx₂
    norm_num at hx₂
  let K := Submodule.span ℝ (range (![a,b] : Fin 2→V))
  let L := Kᗮ
  have hK : finrank ℝ K=2 := by
    unfold K
    simpa using finrank_span_eq_card (two_unit_independent ha hb hne hneg)
  have hL : finrank ℝ L=1 := by
    have hh := K.finrank_add_finrank_orthogonal
    rw [hK,hdim] at hh
    change finrank ℝ Kᗮ=1
    omega
  let S := axisCircle a ∩ axisCircle b
  change S.Finite
  by_cases hs : S.Nonempty
  · obtain ⟨x₀,hx₀⟩ := hs
    letI : Nontrivial L := Module.nontrivial_of_finrank_pos (R:=ℝ) (by rw [hL]; norm_num)
    obtain ⟨u,hu⟩ := exists_ne (0:L)
    let v : V := u
    have hv : v≠0 := fun h=>hu (Subtype.ext h)
    let x₁ := x₀+(-(2*inner ℝ x₀ v)/(‖v‖^2)) • v
    apply (Set.toFinite ({x₀,x₁} : Set V)).subset
    intro x hx
    have horth : x-x₀ ∈ L := by
      apply (K.mem_orthogonal' (x-x₀)).mpr
      intro y hy
      have hKa : K ≤ (innerSL ℝ (x-x₀)).toLinearMap.ker := by
        apply Submodule.span_le.mpr
        rintro _ ⟨i,rfl⟩
        change inner ℝ (x-x₀) (![a,b] i)=0
        rw [inner_sub_left]
        fin_cases i
        · change inner ℝ x a - inner ℝ x₀ a=0
          rw [real_inner_comm a x,real_inner_comm a x₀,hx.1.2,hx₀.1.2,sub_self]
        · change inner ℝ x b - inner ℝ x₀ b=0
          rw [real_inner_comm b x,real_inner_comm b x₀,hx.2.2,hx₀.2.2,sub_self]
      exact hKa hy
    obtain ⟨t,ht⟩ := exists_smul_eq_of_finrank_eq_one hL hu (⟨x-x₀,horth⟩:L)
    have ht' : t • v=x-x₀ := congrArg Subtype.val ht
    have he : x=x₀+t • v := by rw [ht']; abel
    have hxunit : ‖x‖=1 := hx.1.1
    have hx₀unit : ‖x₀‖=1 := hx₀.1.1
    have hnorm := norm_add_sq_real x₀ (t • v)
    rw [←he,hxunit,hx₀unit,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs] at hnorm
    have hprod : t*(2*inner ℝ x₀ v+t*‖v‖^2)=0 := by nlinarith
    rcases mul_eq_zero.mp hprod with ht₀|ht₂
    · simp [he,ht₀]
    · have hvt : ‖v‖^2≠0 := pow_ne_zero _ (norm_ne_zero_iff.mpr hv)
      have hsol : t= -(2*inner ℝ x₀ v)/(‖v‖^2) := (eq_div_iff hvt).2 (by linarith)
      exact Or.inr (by rw [Set.mem_singleton_iff,he,hsol])
  · rw [Set.not_nonempty_iff_eq_empty.mp hs]
    exact Set.finite_empty

#print axioms different_axis_cut_finite

end
end GaoHan
