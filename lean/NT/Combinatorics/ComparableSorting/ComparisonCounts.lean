import NT.Combinatorics.ComparableSorting.PermanentEntropyBound
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

namespace ComparableSorting

open Finset
open scoped BigOperators

noncomputable section

variable {A : Type*} [Fintype A] [DecidableEq A] [PartialOrder A]

def comparisonGraph (A : Type*) [PartialOrder A] : SimpleGraph A where
  Adj x y := x≠y ∧ Comparable x y
  symm := fun _ _ h => ⟨h.1.symm,h.2.symm⟩
  loopless := ⟨fun x h => h.1 rfl⟩

instance : DecidableRel (comparisonGraph A).Adj := Classical.decRel _

/-- Unordered distinct comparable pairs, as in the source. -/
def comparableCount (A : Type*) [Fintype A] [DecidableEq A] [PartialOrder A] : ℕ :=
  ((comparisonGraph A).edgeFinset).card

theorem comparisonNeighbors_eq (x : A) :
    comparisonNeighbors x=insert x ((comparisonGraph A).neighborFinset x) := by
  classical
  ext y
  by_cases h : x=y
  · subst y
    simp [comparisonNeighbors,Comparable]
  · simp [comparisonNeighbors,comparisonGraph,h,Ne.symm h]

theorem comparisonNeighbors_card (x : A) :
    (comparisonNeighbors x).card=(comparisonGraph A).degree x+1 := by
  rw [comparisonNeighbors_eq,Finset.card_insert_of_notMem (by simp [comparisonGraph])]
  rfl

theorem sum_comparisonNeighbors :
    (∑ i : A, (comparisonNeighbors i).card)=Fintype.card A+2*comparableCount A := by
  classical
  simp_rw [comparisonNeighbors_card]
  rw [Finset.sum_add_distrib,(comparisonGraph A).sum_degrees_eq_twice_card_edges]
  simp [comparableCount,add_comm]

theorem extensionCount_pos : 0<extensionCount A := by
  obtain ⟨f,hf,_⟩ := exists_sorted_with_barriers (Fintype.equivFin A)
  letI : Nonempty (Extensions A) := ⟨⟨f,hf⟩⟩
  exact Nat.card_pos

theorem comparisonPermanent_pos : 0<(comparableMatrix A).permanent := by
  rw [comparablePermanent_card]
  letI : Nonempty (SupportedPermutations A) := ⟨⟨Equiv.refl A,fun i => Or.inl le_rfl⟩⟩
  exact Nat.card_pos

theorem log_factorial_le_log_extensions_plus_neighborMeans :
    Real.log ((Fintype.card A).factorial:ℝ) ≤
      Real.log (extensionCount A:ℝ)+ ∑ i : A, logFactorialMean (comparisonNeighbors i).card := by
  have he : (extensionCount A:ℝ)≠0 := by exact_mod_cast (extensionCount_pos (A:=A)).ne'
  have hp : ((comparableMatrix A).permanent:ℝ)≠0 := by
    exact_mod_cast (comparisonPermanent_pos (A:=A)).ne'
  have h := Real.log_le_log (x:=((Fintype.card A).factorial:ℝ)) (by positivity)
    (show ((Fintype.card A).factorial:ℝ)≤(extensionCount A:ℝ)*((comparableMatrix A).permanent:ℝ)
      from by exact_mod_cast (factorial_le_extensions_mul_permanent (A:=A)))
  rw [Real.log_mul he hp] at h
  linarith only [h,comparisonPermanent_bregman (A:=A)]

open scoped BigOperators in
theorem neighborMeans_support (q : ℕ) (hq : 0<q) :
    (∑ i : A, logFactorialMean (comparisonNeighbors i).card) ≤
      (Fintype.card A:ℝ)*logFactorialMean q +
        (((Fintype.card A:ℝ)+2*comparableCount A)-(Fintype.card A:ℝ)*q)*factorialSlope q := by
  calc
    _ ≤ ∑ i : A, (logFactorialMean q +
        (((comparisonNeighbors i).card:ℝ)-(q:ℝ))*factorialSlope q) := by
      apply Finset.sum_le_sum
      intro i _
      exact logFactorialMean_support_line (m:=(comparisonNeighbors i).card)
        (q:=q) (by rw [comparisonNeighbors_card]; omega) hq
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,Finset.sum_sub_distrib,Finset.sum_const,
        Finset.sum_const,Finset.card_univ,nsmul_eq_mul,nsmul_eq_mul,← Nat.cast_sum,
        sum_comparisonNeighbors]
      push_cast
      rfl

#print axioms sum_comparisonNeighbors
#print axioms log_factorial_le_log_extensions_plus_neighborMeans
#print axioms neighborMeans_support

end
end ComparableSorting
