module

public import Witness.ProjectiveOrders
public import Mathlib.Algebra.Ring.Commute

@[expose] public section

open Matrix
open scoped MatrixGroups Classical
namespace HS.AlmostSimple

variable (K : Type*) [Field K]

private theorem squareRootUnits_sign (u : rootsOfUnity 2 K) :
    (u : Kˣ) = 1 ∨ (u : Kˣ) = -1 := by
  have hu := (mem_rootsOfUnity 2 (u : Kˣ)).mp u.property
  have hK : ((u : Kˣ) : K)^2=1 := by
    simpa only [Units.val_pow_eq_pow_val,Units.val_one] using congrArg (fun x : Kˣ => (x:K)) hu
  rcases sq_eq_one_iff.mp hK with h | h
  · exact .inl (Units.ext (by simpa using h))
  · exact .inr (Units.ext (by simpa using h))

theorem center_specialLinearTwo_card :
    Nat.card (Subgroup.center (SL(2,K))) = if (1:K)= -1 then 1 else 2 := by
  classical
  have he : (Subgroup.center (SL(2,K))) ≃* rootsOfUnity 2 K :=
    SpecialLinearGroup.center_equiv_rootsOfUnity' (0 : Fin 2)
  rw [Nat.card_congr he.toEquiv]
  by_cases h : (1:K) = -1
  · rw [if_pos h]
    have hU : (1:Kˣ) = -1 := Units.ext (by simpa using h)
    have hu (u : rootsOfUnity 2 K) : u = 1 := by
      apply Subtype.ext
      rcases squareRootUnits_sign K u with he|he
      · exact he
      · exact he.trans hU.symm
    letI : Unique (rootsOfUnity 2 K) := ⟨⟨1⟩,hu⟩
    exact Nat.card_unique
  · rw [if_neg h]
    have hU : (-1:Kˣ) ≠ 1 := fun he => h (by simpa using (congrArg Units.val he).symm)
    let neg : rootsOfUnity 2 K := ⟨-1,(mem_rootsOfUnity 2 _).mpr (by simp)⟩
    let e : rootsOfUnity 2 K ≃ Bool :=
      { toFun := fun u => if (u:Kˣ) = 1 then false else true
        invFun := fun b => if b then neg else 1
        left_inv := by
          intro u
          rcases squareRootUnits_sign K u with he|he
          · simp only [if_pos he, Bool.false_eq_true, if_false]
            exact (Subtype.ext he).symm
          · simp only [he, if_neg hU, if_true]
            exact (Subtype.ext he).symm
        right_inv := by
          intro b
          cases b
          · simp
          · simp [neg,hU] }
    rw [Nat.card_congr e,Nat.card_eq_fintype_card,Fintype.card_bool]

theorem projectiveSpecialLinearTwo_card [Finite K] :
    Nat.card (PSL(2,K)) =
      Nat.card K * (Nat.card K^2-1) / (if (1:K) = -1 then 1 else 2) := by
  classical
  have h := Subgroup.card_eq_card_quotient_mul_card_subgroup (Subgroup.center (SL(2,K)))
  rw [specialLinearTwo_card, center_specialLinearTwo_card] at h
  rw [h, Nat.mul_div_cancel]
  by_cases he : (1:K)=-1
  · rw [if_pos he]; decide
  · rw [if_neg he]; decide

#print axioms center_specialLinearTwo_card
#print axioms projectiveSpecialLinearTwo_card

end HS.AlmostSimple
