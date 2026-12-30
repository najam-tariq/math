module

public import Witness.ProjectiveThreeFourStructure
public import Mathlib.Algebra.QuadraticAlgebra.Basic

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups

namespace HS.AlmostSimple.PSL34

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

/-- The field with four elements evaluated as pairs of bits; ζ²=1+ζ. -/
abbrev K := QuadraticAlgebra (ZMod 2) 1 1

instance : Fact (∀ r : ZMod 2, r^2 ≠ 1+1*r) := ⟨by decide +kernel⟩

instance : Fintype K :=
  Fintype.ofEquiv (ZMod 2 × ZMod 2) (QuadraticAlgebra.equivProd 1 1).symm

def ζ : K := ⟨0,1⟩

theorem field_elements (x : K) : x=0 ∨ x=1 ∨ x=ζ ∨ x=1+ζ := by
  revert x
  decide +kernel

theorem card_K : Fintype.card K=4 := by
  rw [Fintype.card_congr (QuadraticAlgebra.equivProd _ _),Fintype.card_prod,ZMod.card]

theorem char_two_add_self (a : K) : a+a=0 := by
  revert a
  decide +kernel

private theorem card_fields : Fintype.card K = @Fintype.card FourField (Fintype.ofFinite FourField) := by
  letI : Fintype FourField := Fintype.ofFinite FourField
  change Fintype.card K=Fintype.card FourField
  rw [card_K,← Nat.card_eq_fintype_card,fourField_card]

noncomputable def fieldEquiv : K ≃+* FourField :=
  letI := Fintype.ofFinite FourField
  FiniteField.ringEquivOfCardEq card_fields

def specialLinearCongr {K L : Type*} [Field K] [Field L] (n : ℕ)
    (e : K ≃+* L) : SL(n,K) ≃* SL(n,L) where
  toFun := Matrix.SpecialLinearGroup.map e.toRingHom
  invFun := Matrix.SpecialLinearGroup.map e.symm.toRingHom
  left_inv g := Subtype.ext (by ext i j; exact e.symm_apply_apply (g.val i j))
  right_inv g := Subtype.ext (by ext i j; exact e.apply_symm_apply (g.val i j))
  map_mul' := map_mul (Matrix.SpecialLinearGroup.map e.toRingHom)

private theorem map_center_of_mulEquiv {S T : Type*} [Group S] [Group T] (e : S ≃* T) :
    (Subgroup.center S).map e.toMonoidHom = Subgroup.center T := by
  have hc (g : S) : g ∈ Subgroup.center S ↔ e g ∈ Subgroup.center T := by
    simp only [Subgroup.mem_center_iff]
    constructor
    · intro h y
      obtain ⟨z,rfl⟩ := e.surjective y
      rw [← map_mul,← map_mul,h]
    · intro h y
      apply e.injective
      simpa only [map_mul] using h (e y)
  ext g
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact (hc x).mp hx
  · intro hg
    obtain ⟨x,rfl⟩ := e.surjective g
    exact ⟨x,(hc x).mpr hg,rfl⟩

def projectiveCongr {K L : Type*} [Field K] [Field L] (n : ℕ)
    (e : K ≃+* L) : PSL(n,K) ≃* PSL(n,L) :=
  QuotientGroup.congr _ _ (specialLinearCongr n e) (map_center_of_mulEquiv (specialLinearCongr n e))

/-- Arithmetic certificates on the pair field apply to the actual
projective group over the splitting field already used in the dossier. -/
noncomputable def actualEquiv : PSL(3,K) ≃* PSL(3,FourField) :=
  projectiveCongr 3 fieldEquiv

theorem group_card : Nat.card (PSL(3,K))=20160 :=
  (Nat.card_congr actualEquiv.toEquiv).trans pslThreeFour_card

theorem center_card : Nat.card (Subgroup.center (SL(3,K)))=3 := by
  let e := specialLinearCongr 3 fieldEquiv
  have h := Nat.card_congr ((Subgroup.center (SL(3,K))).equivMapOfInjective
    e.toMonoidHom e.injective).toEquiv
  rw [h,map_center_of_mulEquiv e]
  exact slThreeFour_center_card

#print axioms field_elements
#print axioms actualEquiv
#print axioms group_card
#print axioms center_card
end HS.AlmostSimple.PSL34
