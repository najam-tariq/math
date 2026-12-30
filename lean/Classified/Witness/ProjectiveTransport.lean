module

public import Witness.FieldTailCases

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise commutatorElement
namespace HS.AlmostSimple.FieldGeometry

open FieldRankOne
variable {K : Type} [Field K] {n : ℕ}

variable {L : Type} [Field L]

def slCongr (n : ℕ) (σ : K ≃+* L) : SL(n,K) ≃* SL(n,L) where
  toFun := Matrix.SpecialLinearGroup.map σ.toRingHom
  invFun := Matrix.SpecialLinearGroup.map σ.symm.toRingHom
  left_inv g := by
    apply Subtype.ext
    ext i j
    exact σ.symm_apply_apply _
  right_inv g := by
    apply Subtype.ext
    ext i j
    exact σ.apply_symm_apply _
  map_mul' := map_mul _

def pslCongr (n : ℕ) (σ : K ≃+* L) : PSL(n,K) ≃* PSL(n,L) := by
  let e := slCongr n σ
  apply QuotientGroup.congr _ _ e
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact (Subgroup.centerCongr e ⟨y,hy⟩).property
  · intro h
    exact ⟨e.symm x,(Subgroup.centerCongr e.symm ⟨x,h⟩).property,e.apply_symm_apply _⟩

noncomputable def sameField [Finite K] [Finite L] (n : ℕ)
    (h : Nat.card K=Nat.card L) : PSL(n,K) ≃* PSL(n,L) := by
  letI := Fintype.ofFinite K
  letI := Fintype.ofFinite L
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card] at h
  exact pslCongr n (FiniteField.ringEquivOfCardEq h)

#print axioms sameField

end HS.AlmostSimple.FieldGeometry
