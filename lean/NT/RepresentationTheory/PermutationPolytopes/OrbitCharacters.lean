import NT.RepresentationTheory.PermutationPolytopes.CharacterDual
import NT.RepresentationTheory.PermutationPolytopes.PermutationOperators
import Mathlib.GroupTheory.GroupAction.Quotient

namespace PermutationPolytope

open scoped BigOperators
open Finset

noncomputable section

variable {G Y : Type*} [AddCommGroup G] [Fintype G] [AddAction G Y]

theorem action_eq_iff_sub_stabilizer (g h : G) (y : Y) :
    g+ᵥy=h+ᵥy ↔ g-h ∈ AddAction.stabilizer G y := by
  change g+ᵥy=h+ᵥy ↔ (g-h)+ᵥy=y
  rw [sub_eq_neg_add,add_vadd,neg_vadd_eq_iff_action]
  exact eq_comm

private def stabilizerFiber (h : G) (y : Y) :
    AddAction.stabilizer G y ≃ {g : G // g+ᵥy=h+ᵥy} where
  toFun k := ⟨h+k.val, by
    rw [add_vadd]
    exact congrArg (fun z : Y => h+ᵥz) k.property⟩
  invFun g := ⟨g.val-h,(action_eq_iff_sub_stabilizer _ _ _).mp g.property⟩
  left_inv k := Subtype.ext (by
    change h+k.val-h=k.val
    abel)
  right_inv g := Subtype.ext (by
    change h+(g.val-h)=g.val
    abel)

open scoped Classical in
theorem combinedCharacterEntry (χ : Dual G) (h : G) (y : Y) :
    combinedEntry ℂ χ (h+ᵥy) y =
      (if χ∈annihilator (AddAction.stabilizer G y)
        then (Nat.card (AddAction.stabilizer G y):ℂ)*χ h else 0) := by
  classical
  let K := AddAction.stabilizer G y
  let χK := χ.compAddMonoidHom K.subtype
  have hann : χK=0 ↔ χ∈annihilator K := by
    constructor
    · intro hz k hk
      have he := DFunLike.congr_fun hz (⟨k,hk⟩:K)
      simpa [χK] using he
    · intro hz
      apply DFunLike.ext
      intro k
      simpa [χK] using hz k k.property
  calc
    _ = ∑ g : {g : G // g+ᵥy=h+ᵥy}, χ g.val := by
      simp only [combinedEntry,entry,mul_ite,mul_one,mul_zero]
      rw [← Finset.sum_filter,← Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ]
    _ = ∑ k : K, χ (h+k.val) :=
      ((stabilizerFiber h y).sum_comp (fun g : {g : G // g+ᵥy=h+ᵥy} => χ g.val)).symm
    _ = _ := by
      simp only [AddChar.map_add_eq_mul,← Finset.mul_sum]
      change χ h * (∑ k : K, χK k)=_
      simp only [AddChar.sum_eq_ite,hann,Nat.card_eq_fintype_card]
      split <;> ring

def actionSupports (χ : Dual G) (Y : Type*) [AddAction G Y] : Prop :=
  ∃ y : Y, χ∈annihilator (AddAction.stabilizer G y)

theorem combinedCharacterEntry_zero_iff (χ : Dual G) :
    (∀ x y : Y, combinedEntry ℂ χ x y=0) ↔ ¬actionSupports χ Y := by
  classical
  constructor
  · intro h
    rintro ⟨y,hy⟩
    have he := h ((0:G)+ᵥy) y
    rw [combinedCharacterEntry,if_pos hy,AddChar.map_zero_eq_one,mul_one] at he
    exact (Nat.cast_ne_zero.mpr Nat.card_pos.ne') he
  · intro h x y
    by_cases hh : ∃ g : G, g+ᵥy=x
    · obtain ⟨g,rfl⟩ := hh
      rw [combinedCharacterEntry,if_neg (fun he => h ⟨y,he⟩)]
    · unfold combinedEntry
      apply Finset.sum_eq_zero
      intro g _
      simp [entry,show ¬g+ᵥy=x from fun he => hh ⟨g,he⟩]

local instance : Fintype (Multiplicative G) := inferInstanceAs (Fintype G)

-- This conclusion compares the true source relation and the full
-- character support, not just a finite list of candidate subgroups.
theorem stable_actionSupports {Z : Type*} [AddAction G Z]
    [Fintype Y] [Fintype Z] [DecidableEq Y] [DecidableEq Z]
    (h : StablyEquivalent (actionRepresentation (G:=G) (Y:=Y) ℝ)
      (actionRepresentation (G:=G) (Y:=Z) ℝ)) {χ : Dual G} (hχ : χ≠0) :
    actionSupports χ Y ↔ actionSupports χ Z := by
  classical
  have hz : (∑ g : G, χ g)=0 := by rw [AddChar.sum_eq_ite,if_neg hχ]
  -- Align the finite indexing of the multiplicative synonym with the actual group.
  have hh := stableEntry_complex_zero (G:=G) (Y:=Y) (Z:=Z) h hz
  rw [combinedCharacterEntry_zero_iff,combinedCharacterEntry_zero_iff] at hh
  exact not_iff_not.mp hh

theorem orbit_card_annihilator (y : Y) :
    Nat.card (AddAction.orbit G y)=Nat.card (annihilator (AddAction.stabilizer G y)) := by
  rw [Nat.card_congr (AddAction.orbitEquivQuotientStabilizer G y),annihilator_card]

#print axioms combinedCharacterEntry_zero_iff
#print axioms stable_actionSupports
#print axioms orbit_card_annihilator

end
end PermutationPolytope
