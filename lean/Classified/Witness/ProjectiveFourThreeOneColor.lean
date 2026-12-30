module

public import Witness.ProjectiveFourThreeDetColor
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.FieldTheory.Finite.Basic

@[expose] public section

open Matrix

namespace HS.AlmostSimple.ProjectiveFourThree

/-- A subspace with only one nonzero determinant colour has dimension at
most one. This controls each orbit's visible characters below the first
full rank-one orbit. -/
theorem one_color_card_le (W : Submodule K Small) (d : K)
    (hd : d≠0) (h : ∀ X ∈ W, X≠0 → X.det=d) : Nat.card W ≤ 3 := by
  rw [Module.natCard_eq_pow_finrank (K:=K) (V:=W),Nat.card_zmod]
  by_cases he : ∃ A ∈ W, A≠0
  · obtain ⟨A,hA,hAn⟩ := he
    have hspan : W ≤ Submodule.span K ({A}:Set Small) := by
      intro B hB
      by_cases hBn : B=0
      · simp [hBn]
      by_cases ha : A=B
      · subst B
        exact Submodule.subset_span (by simp)
      by_cases hz : A= -B
      · have hb : B= -A := ((congrArg (fun Z : Small => -Z) hz).trans (neg_neg B)).symm
        rw [hb]
        exact Submodule.neg_mem _ (Submodule.subset_span (by simp))
      obtain ⟨X,hX,shape,colour⟩ := second_color_nonzero_witness A B hAn hBn ha hz
        ((h A hA hAn).trans (h B hB hBn).symm) (by rw [h A hA hAn]; exact hd)
      have hx : X∈W := by
        rcases shape with rfl | rfl
        · exact W.add_mem hA hB
        · exact W.sub_mem hA hB
      rw [h X hx hX,h A hA hAn] at colour
      exact (colour.elim hd ((by decide : ∀ q : K, q≠0 → q≠ -q) d hd)).elim
    have hn := (Submodule.finrank_mono hspan).trans_eq (finrank_span_singleton hAn)
    exact (Nat.pow_le_pow_right (by decide : 0 < 3) hn).trans_eq (pow_one 3)
  · have hW : W=⊥ := by
      apply bot_unique
      intro x hx
      have hx0 : x=0 := by
        by_contra hneq
        exact he ⟨x,hx,hneq⟩
      simpa [hx0] using (⊥ : Submodule K Small).zero_mem
    rw [hW,finrank_bot,pow_zero]
    decide

#print axioms one_color_card_le
end HS.AlmostSimple.ProjectiveFourThree
