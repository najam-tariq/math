module

public import Witness.ProjectiveAction
public import Witness.ProjectiveTwoCenter
public import Witness.AlternatingFiveExtension
public import Mathlib.FieldTheory.Finite.GaloisField

@[expose] public section

open Equiv Matrix
open scoped MatrixGroups LinearAlgebra.Projectivization

namespace HS.AlmostSimple

theorem one_eq_neg_one_of_card_four (K : Type*) [Field K] [Finite K]
    (hK : Nat.card K = 4) : (1:K) = -1 := by
  have hu : Nat.card Kˣ = 3 := by rw [Nat.card_units,hK]
  have h := pow_card_eq_one' (x := (-1:Kˣ))
  rw [hu] at h
  have he := congrArg (fun u : Kˣ => (u:K)) h
  have h' : (-1:K)^3=1 := by simpa only [Units.val_pow_eq_pow_val,Units.val_neg,Units.val_one] using he
  simpa [pow_succ, pow_two] using h'.symm

theorem pslTwo_card_of_card_four (K : Type*) [Field K] [Finite K]
    (hK : Nat.card K = 4) : Nat.card (PSL(2,K)) = 60 := by
  rw [projectiveSpecialLinearTwo_card, hK, if_pos (one_eq_neg_one_of_card_four K hK)]
  decide

/-- The actual projective special linear group over a field of order four
is the alternating group on five points. The map is the faithful action
on the actual projective line, after choosing labels for its five points. -/
noncomputable def pslTwo_equiv_alternatingFive_of_card_four (K : Type*) [Field K] [Finite K]
    (hK : Nat.card K = 4) : PSL(2,K) ≃* A5 := by
  classical
  let X := ℙ K (Fin 2 → K)
  letI : Fintype X := Fintype.ofFinite X
  have hX : Fintype.card X = 5 := by
    rw [← Nat.card_eq_fintype_card, projectiveLine_card, hK]
  let e := Fintype.equivFinOfCardEq hX
  let c : Perm X →* Perm (Fin 5) := e.permCongrHom.toMonoidHom
  let f : PSL(2,K) →* Perm (Fin 5) := c.comp projectiveSpecialLinearAction
  have hfi : Function.Injective f :=
    e.permCongr.injective.comp projectiveSpecialLinearAction_injective
  let em := f.ofInjective hfi
  have hm : Nat.card f.range = 60 :=
    (Nat.card_congr em.toEquiv).symm.trans (pslTwo_card_of_card_four K hK)
  have hI := f.range.index_mul_card
  rw [hm,permFive_card] at hI
  have h2 : f.range.index = 2 := by omega
  have he := Equiv.Perm.eq_alternatingGroup_of_index_eq_two h2
  exact em.trans (MulEquiv.subgroupCongr he)

local instance primeTwoFieldFour : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

abbrev FieldFour := GaloisField 2 2

theorem fieldFour_card : Nat.card FieldFour = 4 := by
  exact GaloisField.card 2 2 (by decide : (2:ℕ) ≠ 0)

noncomputable def pslTwoFour_equiv_A5 : PSL(2,FieldFour) ≃* A5 :=
  pslTwo_equiv_alternatingFive_of_card_four FieldFour fieldFour_card

/-- The duplicate L₂(4) case of the almost-simple argument, now for the
standard matrix quotient rather than an assumed identification with A₅. -/
theorem pslTwoFour_extension_of_socle {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (e : N ≃* PSL(2,FieldFour))
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g=1) :
    CosetIndexRepetition G :=
  alternatingFive_extension_of_socle N (e.trans pslTwoFour_equiv_A5) hC

#print axioms pslTwo_equiv_alternatingFive_of_card_four
#print axioms pslTwoFour_equiv_A5
#print axioms pslTwoFour_extension_of_socle

end HS.AlmostSimple
