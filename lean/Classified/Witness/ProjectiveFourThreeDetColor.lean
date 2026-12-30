module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
public import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

@[expose] public section

open Matrix
open scoped MatrixGroups

namespace HS.AlmostSimple.ProjectiveFourThree

abbrev K := ZMod 3
abbrev Small := Matrix (Fin 2) (Fin 2) K

theorem color_two (x : K) (hx : x≠0) : x=1 ∨ x= -1 := by
  exact (by decide : ∀ t:K, t≠0 → t=1 ∨ t= -1) x hx

/-- A two-dimensional family of nonsingular 2×2 matrices over F₃ cannot
have only one determinant among its nonzero vectors. -/
theorem det_color_change (A B : Small) (hd : A.det=B.det) (ha : A.det≠0) :
    (A+B).det=0 ∨ (A-B).det=0 ∨
      (A+B).det= -A.det ∨ (A-B).det= -A.det := by
  by_contra! hh
  obtain ⟨hp,hm,hp',hm'⟩ := hh
  have hpm (x : K) (hx : x≠0) (hne : x≠ -A.det) : x=A.det := by
    have he : ∀ t u : K, t≠0 → u≠0 → u≠ -t → u=t := by decide +kernel
    exact he _ _ ha hx hne
  have hsum : (A+B).det+(A-B).det=2*(A.det+B.det) := by
    simp only [Matrix.det_fin_two,Matrix.add_apply,Matrix.sub_apply]
    ring
  rw [hpm _ hp hp',hpm _ hm hm',← hd] at hsum
  have he : ∀ x : K, x≠0 → x+x≠2*(x+x) := by decide +kernel
  exact he _ ha hsum

theorem second_color_nonzero_witness (A B : Small)
    (hA : A≠0) (hB : B≠0) (hne : A≠B) (hopp : A≠ -B)
    (hd : A.det=B.det) (ha : A.det≠0) :
    ∃ X : Small, X≠0 ∧ (X=A+B ∨ X=A-B) ∧ (X.det=0 ∨ X.det= -A.det) := by
  have hp : A+B≠0 := fun h => hopp (eq_neg_of_add_eq_zero_left h)
  have hm : A-B≠0 := sub_ne_zero.mpr hne
  rcases det_color_change A B hd ha with e | e | e | e
  · exact ⟨A+B,hp,.inl rfl,.inl e⟩
  · exact ⟨A-B,hm,.inr rfl,.inl e⟩
  · exact ⟨A+B,hp,.inl rfl,.inr e⟩
  · exact ⟨A-B,hm,.inr rfl,.inr e⟩

theorem det_color_card (c : K) (hc : c≠0) : Nat.card {X : Small // X.det=c}=24 := by
  rw [Nat.card_eq_fintype_card]
  rcases color_two c hc with rfl|rfl <;> decide +kernel

theorem singular_nonzero_card : Nat.card {X : Small // X≠0 ∧ X.det=0}=32 := by
  rw [Nat.card_eq_fintype_card]
  decide +kernel

#print axioms second_color_nonzero_witness
#print axioms det_color_card
#print axioms singular_nonzero_card
end HS.AlmostSimple.ProjectiveFourThree
