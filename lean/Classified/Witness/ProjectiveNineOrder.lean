module

public import Witness.ProjectiveAction
public import Witness.ProjectiveTwoCenter
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

open Equiv Matrix
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace HS.AlmostSimple

local instance primeThreeFieldNine : Fact (Nat.Prime 3) := ⟨by decide⟩

abbrev FieldNine := GaloisField 3 2

theorem fieldNine_card : Nat.card FieldNine = 9 :=
  GaloisField.card 3 2 (by decide)

theorem pslTwoNine_card : Nat.card (PSL(2,FieldNine)) = 360 := by
  letI : Fact (2 < (3:ℕ)) := ⟨by decide⟩
  have hne : (1:FieldNine) ≠ -1 := (CharP.neg_one_ne_one FieldNine 3).symm
  have h := projectiveSpecialLinearTwo_card FieldNine
  rw [fieldNine_card,if_neg hne] at h
  exact h

/-- The checked order does not assert the exceptional identification with
A₆. The canonical action is on a ten-point line. -/
noncomputable def pslTwoNine_permTen : PSL(2,FieldNine) →* Perm (Fin 10) := by
  classical
  let X := ℙ FieldNine (Fin 2 → FieldNine)
  letI : Fintype X := Fintype.ofFinite X
  have hX : Fintype.card X = 10 := by
    rw [← Nat.card_eq_fintype_card,projectiveLine_card,fieldNine_card]
  exact (Fintype.equivFinOfCardEq hX).permCongrHom.toMonoidHom.comp projectiveSpecialLinearAction

theorem pslTwoNine_permTen_injective : Function.Injective pslTwoNine_permTen := by
  unfold pslTwoNine_permTen
  exact (Equiv.permCongrHom _).injective.comp projectiveSpecialLinearAction_injective

#print axioms pslTwoNine_card
#print axioms pslTwoNine_permTen_injective

end HS.AlmostSimple
