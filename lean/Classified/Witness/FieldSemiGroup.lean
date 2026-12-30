module

public import Witness.FieldSemilinear

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise commutatorElement
namespace HS.AlmostSimple.FieldGeometry

open FieldRankOne
variable {K : Type} [Field K] {n : ℕ}

theorem field_comp (n : ℕ) (σ τ : K ≃+* K) :
    fieldAut n σ * fieldAut n τ = fieldAut n (τ.trans σ) := by
  ext x
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (SL(n,K))) x
  rfl

theorem field_refl (n : ℕ) : fieldAut n (RingEquiv.refl K)=1 := by
  ext x
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (SL(n,K))) x
  rfl

theorem field_basis (σ : K ≃+* K) (g : Change K n) :
    fieldAut n σ * basisAut K n g =
      basisAut K n (GeneralLinearGroup.map σ.toRingHom g)*fieldAut n σ := by
  ext x
  obtain ⟨x,rfl⟩ := QuotientGroup.mk'_surjective (Subgroup.center (SL(n,K))) x
  change project n (fieldSL n σ (convert g x)) =
    project n (convert (GeneralLinearGroup.map σ.toRingHom g) (fieldSL n σ x))
  apply congrArg (project n)
  apply Subtype.ext
  change σ.toRingHom.mapMatrix (g.val*x.val*(g⁻¹).val) =
    (GeneralLinearGroup.map σ.toRingHom g).val * (σ.toRingHom.mapMatrix x.val) *
      ((GeneralLinearGroup.map σ.toRingHom g)⁻¹).val
  rw [map_mul,map_mul,←map_inv]
  rfl

def semis (K : Type) [Field K] (n : ℕ) : Subgroup (MulAut (PSL(n,K))) where
  carrier := {f | Semi f}
  one_mem' := ⟨1,RingEquiv.refl K,by rw [field_refl,map_one,one_mul]⟩
  mul_mem' := by
    rintro x y ⟨g,σ,rfl⟩ ⟨h,τ,rfl⟩
    refine ⟨g * GeneralLinearGroup.map σ.toRingHom h,τ.trans σ,?_⟩
    rw [map_mul,←field_comp,mul_assoc,←mul_assoc (fieldAut n σ),field_basis]
    simp only [mul_assoc]
  inv_mem' := by
    rintro x ⟨g,σ,rfl⟩
    refine ⟨GeneralLinearGroup.map σ.symm.toRingHom g⁻¹,σ.symm,?_⟩
    rw [←field_basis,_root_.mul_inv_rev,←map_inv]
    have he : (fieldAut n σ)⁻¹=fieldAut n σ.symm := by
      apply inv_eq_of_mul_eq_one_right
      rw [field_comp, RingEquiv.symm_trans_self,field_refl]
    rw [he]

/-- A subgroup covered together with just one other right coset
contains the derived subgroup. -/
theorem two_cosets {G : Type} [Group G] (S : Subgroup G) (t : G)
    (ht : ∀ x : G, x∈S ∨ x*t∈S) : derivedSeries G 1 ≤ S := by
  have diff (x y : G) (hx : x∉S) (hy : y∉S) : x*y⁻¹∈S := by
    have h := S.mul_mem ((ht x).resolve_left hx) (S.inv_mem ((ht y).resolve_left hy))
    rwa [_root_.mul_inv_rev,←mul_assoc,mul_inv_cancel_right] at h
  have prod (x y : G) (hx : x∉S) (hy : y∉S) : x*y∈S := by
    simpa using diff x y⁻¹ hx (fun h => hy (S.inv_mem_iff.mp h))
  change ⁅(⊤ : Subgroup G),⊤⁆ ≤ S
  apply Subgroup.commutator_le.mpr
  intro x _ y _
  rw [commutatorElement_def,mul_assoc,←_root_.mul_inv_rev]
  by_cases hx : x∈S
  · by_cases hy : y∈S
    · exact S.mul_mem (S.mul_mem hx hy) (S.inv_mem (S.mul_mem hy hx))
    · exact diff _ _ (fun h => hy ((S.mul_mem_cancel_left hx).mp h))
        (fun h => hy ((S.mul_mem_cancel_right hx).mp h))
  by_cases hy : y∈S
  · exact diff _ _ (fun h => hx ((S.mul_mem_cancel_right hy).mp h))
      (fun h => hx ((S.mul_mem_cancel_left hy).mp h))
  exact S.mul_mem (prod _ _ hx hy) (S.inv_mem (prod _ _ hy hx))

theorem derived_semi [Finite K] (hn : 3≤n) :
    derivedSeries (MulAut (PSL(n,K))) 1 ≤ semis K n :=
  two_cosets _ (graph K n) (automorphism_cases hn)

#print axioms field_basis
#print axioms derived_semi

end HS.AlmostSimple.FieldGeometry
