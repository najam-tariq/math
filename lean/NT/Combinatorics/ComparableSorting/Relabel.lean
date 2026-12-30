import NT.Combinatorics.ComparableSorting.ComparisonCounts

namespace ComparableSorting

open Finset
open scoped BigOperators

noncomputable section

variable {A B : Type*}
variable [Fintype A] [DecidableEq A] [PartialOrder A]
variable [Fintype B] [DecidableEq B] [PartialOrder B]

def relabelRanks (e : A ≃o B) : Ranks A ≃ Ranks B :=
  Equiv.equivCongr e.toEquiv (finCongr (Fintype.card_congr e.toEquiv))

theorem relabelRanks_isExtension (e : A ≃o B) (f : Ranks A) :
    IsLinearExtension (relabelRanks e f) ↔ IsLinearExtension f := by
  constructor
  · intro h x y hxy
    have he := h (e x) (e y) (e.lt_iff_lt.mpr hxy)
    change (relabelRanks e f (e x)).val < (relabelRanks e f (e y)).val at he
    simpa [relabelRanks,Equiv.equivCongr] using he
  · intro h x y hxy
    have he := h (e.symm x) (e.symm y) (e.symm.lt_iff_lt.mpr hxy)
    change (relabelRanks e f x).val < (relabelRanks e f y).val
    simpa [relabelRanks,Equiv.equivCongr] using he

theorem extensionCount_orderIso (e : A ≃o B) : extensionCount A=extensionCount B :=
  Nat.card_congr ((relabelRanks e).subtypeEquiv fun f => (relabelRanks_isExtension e f).symm)

theorem neighbor_card_orderIso (e : A ≃o B) (x : A) :
    (comparisonNeighbors x).card=(comparisonNeighbors (e x)).card := by
  classical
  have he : (comparisonNeighbors x).map e.toEquiv.toEmbedding=comparisonNeighbors (e x) := by
    ext y
    obtain ⟨z,rfl⟩ := e.surjective y
    constructor
    · intro hy
      obtain ⟨w,hw,he⟩ := Finset.mem_map.mp hy
      have hEq : w=z := e.injective he
      subst w
      have hc : Comparable x z := (Finset.mem_filter.mp hw).2
      exact Finset.mem_filter.mpr ⟨mem_univ _,by simpa [Comparable] using hc⟩
    · intro hy
      have hc : Comparable (e x) (e z) := (Finset.mem_filter.mp hy).2
      exact Finset.mem_map.mpr ⟨z,Finset.mem_filter.mpr ⟨mem_univ _,by simpa [Comparable] using hc⟩,rfl⟩
  exact (Finset.card_map e.toEquiv.toEmbedding).symm.trans (congrArg Finset.card he)

theorem comparableCount_orderIso (e : A ≃o B) : comparableCount A=comparableCount B := by
  have hA := sum_comparisonNeighbors (A:=A)
  have hB := sum_comparisonNeighbors (A:=B)
  have hc := Fintype.card_congr e.toEquiv
  have h := e.toEquiv.sum_comp (fun y => (comparisonNeighbors y).card)
  change (∑ x : A, (comparisonNeighbors (e x)).card)=_ at h
  simp_rw [← neighbor_card_orderIso e] at h
  omega

abbrev discretePartialOrder (X : Type*) : PartialOrder X where
  le := Eq
  le_refl := fun _ => rfl
  le_trans := fun _ _ _ h₁ h₂ => h₁.trans h₂
  le_antisymm := fun _ _ h _ => h

theorem discrete_comparableCount (X : Type*) [Fintype X] [DecidableEq X] :
    letI := discretePartialOrder X
    comparableCount X=0 := by
  letI := discretePartialOrder X
  classical
  have he (x : X) : comparisonNeighbors x={x} := by
    ext y
    simp only [comparisonNeighbors,Finset.mem_filter,mem_univ,true_and,Finset.mem_singleton]
    change (x=y ∨ y=x) ↔ y=x
    constructor
    · exact fun h => h.elim Eq.symm id
    · exact Or.inr
  have h := sum_comparisonNeighbors (A:=X)
  simp_rw [he,Finset.card_singleton] at h
  simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,mul_one] at h
  change Fintype.card X = Fintype.card X+2*comparableCount X at h
  omega

#print axioms extensionCount_orderIso
#print axioms comparableCount_orderIso

end
end ComparableSorting
