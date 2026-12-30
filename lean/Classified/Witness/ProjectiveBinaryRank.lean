module

public import Witness.ProjectiveThreeTwoModel

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators

namespace HS.AlmostSimple

abbrev BinarySL (n : ℕ) := SL(n,ZMod 2)

def binarySlEquivGL (n : ℕ) : BinarySL n ≃* GL (Fin n) (ZMod 2) where
  toFun := SpecialLinearGroup.toGL
  invFun g := ⟨g.val, by
    have hd := (GeneralLinearGroup.det g).ne_zero
    change g.val.det ≠ 0 at hd
    exact (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ hd⟩
  left_inv g := Subtype.ext rfl
  right_inv g := Units.ext rfl
  map_mul' := map_mul SpecialLinearGroup.toGL

theorem binarySl_center {n : ℕ} (hn : n ≠ 0) : Subgroup.center (BinarySL n) = ⊥ := by
  apply bot_unique
  intro g hg
  obtain ⟨a,ha,he⟩ := SpecialLinearGroup.mem_center_iff.mp hg
  have ha' : a ≠ 0 := by
    rintro rfl
    simp [Fintype.card_fin,zero_pow hn] at ha
  have a1 := (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ ha'
  apply Subgroup.mem_bot.mpr
  apply Subtype.ext
  rw [← he,a1]
  exact map_one (Matrix.scalar (Fin n))

def binaryPslEquivSL {n : ℕ} (hn : n ≠ 0) : PSL(n,ZMod 2) ≃* BinarySL n := by
  unfold Matrix.ProjectiveSpecialLinearGroup
  exact (QuotientGroup.quotientMulEquivOfEq (binarySl_center hn)).trans QuotientGroup.quotientBot

theorem binarySl_card (n : ℕ) :
    Nat.card (BinarySL n) = ∏ i : Fin n, ((2:ℕ)^n-2^i.val) := by
  rw [Nat.card_congr (binarySlEquivGL n).toEquiv, Matrix.card_GL_field, ZMod.card]

def binaryTransvection {n : ℕ} (t : TransvectionStruct (Fin n) (ZMod 2)) : BinarySL n :=
  ⟨t.toMatrix,t.det⟩

theorem binarySl_eq_top_of_transvections {n : ℕ} (H : Subgroup (BinarySL n))
    (h : ∀ t : TransvectionStruct (Fin n) (ZMod 2), binaryTransvection t ∈ H) : H = ⊤ := by
  apply top_unique
  intro g _
  let P (m : Matrix (Fin n) (Fin n) (ZMod 2)) := ∃ u : BinarySL n, u ∈ H ∧ u.val=m
  have hg : P g.val := by
    apply Matrix.diagonal_transvection_induction P g.val
    · intro D hD
      have hprod : ∏ i, D i = 1 := by rw [← Matrix.det_diagonal,hD,g.prop]
      have hne : ∀ i, D i ≠ 0 := by
        intro i hi
        have : ∏ x, D x = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
        exact one_ne_zero (hprod.symm.trans this)
      have h1 : D = 1 := funext fun i =>
        (by decide : ∀ x : ZMod 2, x ≠ 0 → x = 1) _ (hne i)
      refine ⟨1,H.one_mem,?_⟩
      rw [h1]
      change (1 : Matrix (Fin n) (Fin n) (ZMod 2)) = diagonal (fun _ => 1)
      exact Matrix.diagonal_one.symm
    · intro t
      exact ⟨binaryTransvection t,h t,rfl⟩
    · rintro p q ⟨u,hu,rfl⟩ ⟨v,hv,rfl⟩
      exact ⟨u*v,H.mul_mem hu hv,rfl⟩
  obtain ⟨u,hu,he⟩ := hg
  exact (Subtype.ext he : u=g) ▸ hu

#print axioms binaryPslEquivSL
#print axioms binarySl_card
#print axioms binarySl_eq_top_of_transvections
end HS.AlmostSimple
