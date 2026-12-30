module

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
public import Mathlib.LinearAlgebra.Matrix.ProjectiveSpecialLinearGroup
public import Mathlib.GroupTheory.Coset.Card

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators

namespace HS.AlmostSimple

abbrev SLThreeTwo := SL(3,ZMod 2)

/-- Over the two-element field every invertible matrix has determinant one. -/
def slThreeTwoEquivGL : SLThreeTwo ≃* GL (Fin 3) (ZMod 2) where
  toFun := SpecialLinearGroup.toGL
  invFun g := ⟨g.val, by
    have hd := (GeneralLinearGroup.det g).ne_zero
    change g.val.det ≠ 0 at hd
    exact (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ hd⟩
  left_inv g := Subtype.ext rfl
  right_inv g := Units.ext rfl
  map_mul' := map_mul SpecialLinearGroup.toGL

theorem slThreeTwo_card : Nat.card SLThreeTwo = 168 := by
  have h := Matrix.card_GL_field (𝔽 := ZMod 2) 3
  rw [Nat.card_congr slThreeTwoEquivGL.toEquiv, h]
  decide +kernel

theorem slThreeTwo_center : Subgroup.center SLThreeTwo = ⊥ := by
  apply bot_unique
  intro g hg
  obtain ⟨a, ha, he⟩ := SpecialLinearGroup.mem_center_iff.mp hg
  have ha' : a = 1 := (by decide : ∀ x : ZMod 2, x ^ 3 = 1 → x = 1) a ha
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  rw [← he, ha']
  exact map_one (Matrix.scalar (Fin 3))

/-- Here the projective quotient removes only the identity. -/
def pslThreeTwoEquivSL : PSL(3,ZMod 2) ≃* SLThreeTwo := by
  unfold Matrix.ProjectiveSpecialLinearGroup
  exact (QuotientGroup.quotientMulEquivOfEq slThreeTwo_center).trans QuotientGroup.quotientBot

theorem pslThreeTwo_card : Nat.card (PSL(3,ZMod 2)) = 168 :=
  (Nat.card_congr pslThreeTwoEquivSL.toEquiv).trans slThreeTwo_card

#print axioms pslThreeTwoEquivSL
#print axioms pslThreeTwo_card
end HS.AlmostSimple
