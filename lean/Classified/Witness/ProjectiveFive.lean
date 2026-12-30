module

public import Witness.OrderSixtyInSix
public import Witness.ProjectiveAction
public import Witness.ProjectiveTwoCenter
public import Witness.AlternatingFiveExtension
public import Mathlib.Data.ZMod.Basic

@[expose] public section

open Equiv Matrix
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace HS.AlmostSimple

local instance primeFiveFieldFive : Fact (Nat.Prime 5) := ⟨by decide⟩

abbrev FieldFive := ZMod 5

theorem fieldFive_card : Nat.card FieldFive = 5 := by
  rw [Nat.card_eq_fintype_card, ZMod.card]

theorem pslTwoFive_card : Nat.card (PSL(2,FieldFive)) = 60 := by
  have h := projectiveSpecialLinearTwo_card FieldFive
  rw [fieldFive_card, if_neg (by decide +kernel : (1:FieldFive) ≠ -1)] at h
  exact h

/-- The actual PSL₂(5) embeds in S₆ by its action on the projective line.
An order-60 subgroup of S₆ is A₅, via the verified faithful coset action
and the exclusion of order 30 in A₆. -/
noncomputable def pslTwoFive_equiv_A5 : PSL(2,FieldFive) ≃* A5 := by
  classical
  let X := ℙ FieldFive (Fin 2 → FieldFive)
  letI : Fintype X := Fintype.ofFinite X
  have hX : Fintype.card X = 6 := by
    rw [← Nat.card_eq_fintype_card, projectiveLine_card, fieldFive_card]
  let e := Fintype.equivFinOfCardEq hX
  let f : PSL(2,FieldFive) →* Perm (Fin 6) :=
    e.permCongrHom.toMonoidHom.comp projectiveSpecialLinearAction
  exact orderSixty_equiv_A5_of_permSix pslTwoFive_card f
    (e.permCongrHom.injective.comp projectiveSpecialLinearAction_injective)

theorem pslTwoFive_extension_of_socle {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (e : N ≃* PSL(2,FieldFive))
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g=1) :
    CosetIndexRepetition G :=
  alternatingFive_extension_of_socle N (e.trans pslTwoFive_equiv_A5) hC

#print axioms pslTwoFive_card
#print axioms pslTwoFive_equiv_A5
#print axioms pslTwoFive_extension_of_socle

end HS.AlmostSimple
