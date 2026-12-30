import NT.NetworkScience.DeletionOrdering.Pairing
import NT.NetworkScience.DeletionOrdering.Exposure

open Finset
open scoped BigOperators

namespace Newman
noncomputable section

namespace Pairing

abbrev RowLabel (plus : Bool) (n : ℕ) (i : Type3) := Σ j : Type3, Fin (poolCounts plus n i j)

lemma fresh_empty {A : Type*} (a : A) : Exposure.Fresh (∅ : Finset (A×A)) a := by
  simp [Exposure.Fresh]

def emptyCompletionNonempty (A : Type*) : Nonempty (Exposure.Completion (∅ : Finset (A×A))) :=
  ⟨⟨Equiv.refl A, by simp [Exposure.Compatible]⟩⟩

def availableEmptyEquiv (A : Type*) : Exposure.AvailableValue (∅ : Finset (A×A)) ≃ A where
  toFun := Subtype.val
  invFun a := ⟨a, by simp [Exposure.Available]⟩
  left_inv _ := rfl
  right_inv _ := rfl

def categoryEmptyEquiv (plus : Bool) (n : ℕ) (i j : Type3) :
    {b : Exposure.AvailableValue (∅ : Finset (RowLabel plus n i×RowLabel plus n i)) //
      b.1.1=j} ≃ Fin (poolCounts plus n i j) where
  toFun b := Fin.cast (congrArg (poolCounts plus n i) b.2) b.1.1.2
  invFun x := ⟨(availableEmptyEquiv _).symm ⟨j,x⟩,rfl⟩
  left_inv b := by
    rcases b with ⟨⟨⟨k,x⟩,hv⟩,hk⟩
    change k=j at hk
    subst k
    rfl
  right_inv _ := rfl

/-- A single untouched stub in a uniformly shuffled row pool leads
to endpoint type j with exactly the source probability e_ij/q_i.
Subsequent exposures remove the revealed labels from that pool. -/
theorem first_pool_destination (plus : Bool) {n : ℕ} (hn : n≠0) (i j : Type3)
    (a : RowLabel plus n i) :
    (Fintype.card {σ : Exposure.Completion (∅ : Finset (RowLabel plus n i×RowLabel plus n i)) //
      (Exposure.nextImage ∅ a (fresh_empty a) σ).1.1=j}:ℝ) /
    Fintype.card (Exposure.Completion (∅ : Finset (RowLabel plus n i×RowLabel plus n i))) =
      (if plus then assortative else disassortative) i j / marginal i := by
  letI := emptyCompletionNonempty (RowLabel plus n i)
  rw [Exposure.uniform_fresh_category ∅ a (fresh_empty a)
    (fun b : Exposure.AvailableValue (∅ : Finset (RowLabel plus n i×RowLabel plus n i)) => b.1.1=j)]
  rw [Fintype.card_congr (categoryEmptyEquiv plus n i j), Fintype.card_fin,
    Fintype.card_congr (availableEmptyEquiv (RowLabel plus n i)),Fintype.card_sigma]
  simpa only [Fintype.card_fin] using pool_conditional_ratio plus hn i j

#print axioms first_pool_destination

end Pairing
end
end Newman
