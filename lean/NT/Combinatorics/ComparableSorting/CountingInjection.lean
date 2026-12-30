import NT.Combinatorics.ComparableSorting.Sort
import Mathlib.LinearAlgebra.Matrix.Permanent
import Mathlib.Data.Fintype.CardEmbedding

namespace ComparableSorting

open Finset
open scoped BigOperators

noncomputable section

variable {A : Type*} [Fintype A] [PartialOrder A] [DecidableEq A]

abbrev Ranks (A : Type*) [Fintype A] := Ranking A (Fintype.card A)
abbrev Extensions (A : Type*) [Fintype A] [PartialOrder A] :=
  {f : Ranks A // IsLinearExtension f}

def Comparable (x y : A) : Prop := x≤y ∨ y≤x

def AllowedPermutation (π : Equiv.Perm A) : Prop := ∀ x, Comparable x (π x)

abbrev SupportedPermutations (A : Type*) [PartialOrder A] :=
  {π : Equiv.Perm A // AllowedPermutation π}

/-- One records the sorted extension and the bijection which moves each
original rank to its new location. The two together recover the input. -/
def sortEncoding (f : Ranks A) : Extensions A × SupportedPermutations A := by
  let h := exists_sorted_with_barriers f
  let g := h.choose
  have hg := h.choose_spec
  refine (⟨g,hg.1⟩,⟨f.trans g.symm,?_⟩)
  intro a
  change Comparable a (g.symm (f a))
  rcases hg.2 a with h0 | ⟨hu,_⟩ | ⟨hd,_⟩
  · exact Or.inl h0.symm.le
  · exact Or.inl hu
  · exact Or.inr hd

theorem sortEncoding_recover (f : Ranks A) :
    ((sortEncoding f).2.val).trans (sortEncoding f).1.val=f := by
  apply Equiv.ext
  intro i
  simp [sortEncoding]

theorem sortEncoding_injective : Function.Injective (sortEncoding (A:=A)) := by
  intro f g h
  rw [← sortEncoding_recover f,← sortEncoding_recover g,h]

def extensionCount (A : Type*) [Fintype A] [PartialOrder A] := Nat.card (Extensions A)

noncomputable def comparableMatrix (A : Type*) [PartialOrder A] : Matrix A A ℕ := by
  classical
  exact fun i j => if Comparable i j then 1 else 0

open scoped Classical in
theorem comparableMatrix_perm_term (π : Equiv.Perm A) :
    (∏ i, comparableMatrix A (π i) i) = if AllowedPermutation π then 1 else 0 := by
  classical
  by_cases h : AllowedPermutation π
  · rw [if_pos h]
    apply Finset.prod_eq_one
    intro i _
    have he : Comparable (π i) i := (h i).symm
    simp [comparableMatrix,he]
  · rw [if_neg h]
    unfold AllowedPermutation at h
    push Not at h
    obtain ⟨i,hi⟩ := h
    apply Finset.prod_eq_zero (mem_univ i)
    have he : ¬ Comparable (π i) i := fun hh => hi hh.symm
    simp [comparableMatrix,he]

theorem comparablePermanent_card :
    (comparableMatrix A).permanent=Nat.card (SupportedPermutations A) := by
  classical
  rw [Matrix.permanent]
  simp_rw [comparableMatrix_perm_term]
  rw [← Finset.sum_filter]
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  simp

/-- The full sorting–permanent inequality for the reflexive
comparability matrix of an arbitrary finite poset. -/
theorem factorial_le_extensions_mul_permanent :
    (Fintype.card A).factorial ≤ extensionCount A * (comparableMatrix A).permanent := by
  have h := Nat.card_le_card_of_injective (sortEncoding (A:=A)) sortEncoding_injective
  rw [Nat.card_prod,← comparablePermanent_card,← extensionCount] at h
  have hr : Nat.card (Ranks A)=(Fintype.card A).factorial := by
    classical
    let e := Fintype.equivFin A
    rw [Nat.card_congr (Equiv.equivCongr (Equiv.refl A) e.symm),
      Nat.card_eq_fintype_card,Fintype.card_perm]
  rwa [hr] at h

#print axioms sortEncoding_injective
#print axioms factorial_le_extensions_mul_permanent

end
end ComparableSorting
