import NT.Combinatorics.ComparableSorting.GreedyMatching

namespace ComparableSorting

open Finset
open scoped BigOperators

noncomputable section

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- Brégman's logarithmic bound for the number of supported permutations
of a square incidence matrix. The proof uses the probability budget of
greedy matching and averages over every row order. -/
theorem bregman_log (N : A → Finset A) (hN : (matchingPerms N).Nonempty) :
    Real.log ((matchingPerms N).card:ℝ) ≤ ∑ i : A, logFactorialMean (N i).card := by
  classical
  let M : ℝ := (matchingPerms N).card
  let R : ℝ := Fintype.card (Ranks A)
  let L := ∑ i : A, logFactorialMean (N i).card
  have hM : 0<M := by dsimp [M]; exact_mod_cast (Finset.card_pos.mpr hN)
  haveI : Nonempty (Ranks A) := ⟨Fintype.equivFin A⟩
  have hR : 0<R := by dsimp [R]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Ranks A))
  have hav (σ : Equiv.Perm A) (hσ : σ∈matchingPerms N) (i : A) :
      (∑ f : Ranks A, Real.log (rowRankCount f (neighborRows N σ i) i:ℝ)) =
        R*logFactorialMean (N i).card := by
    have hi : i∈neighborRows N σ i :=
      Finset.mem_map.mpr ⟨σ i,(mem_matchingPerms N σ).mp hσ i,σ.symm_apply_apply i⟩
    simpa only [neighborRows,Finset.card_map,R] using average_log_rowRankCount (n:=Fintype.card A) hi
  have hsum : (∑ f : Ranks A, M*Real.log M) ≤ ∑ f : Ranks A,
      ∑ σ ∈ matchingPerms N, ∑ i : A,
        Real.log (rowRankCount f (neighborRows N σ i) i:ℝ) := by
    exact Finset.sum_le_sum (fun f _ => logMatching_count_le_order_cost N f hN)
  have hright : (∑ f : Ranks A, ∑ σ ∈ matchingPerms N, ∑ i : A,
        Real.log (rowRankCount f (neighborRows N σ i) i:ℝ))=M*(R*L) := by
    rw [Finset.sum_comm]
    have he : ∀ σ∈matchingPerms N, (∑ f : Ranks A, ∑ i : A,
        Real.log (rowRankCount f (neighborRows N σ i) i:ℝ)) = R*L := by
      intro σ hσ
      rw [Finset.sum_comm]
      simp_rw [hav σ hσ]
      exact (Finset.mul_sum _ _ _).symm
    rw [Finset.sum_congr rfl he,Finset.sum_const,nsmul_eq_mul]
  rw [hright,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
  change R*(M*Real.log M) ≤ M*(R*L) at hsum
  apply le_of_mul_le_mul_left _ (mul_pos hR hM)
  linarith only [hsum]

section Poset

variable [PartialOrder A]

def comparisonNeighbors (i : A) : Finset A := by
  classical
  exact univ.filter (Comparable i)

theorem comparison_matchings_card :
    (matchingPerms (comparisonNeighbors (A:=A))).card=(comparableMatrix A).permanent := by
  classical
  rw [comparablePermanent_card,Nat.card_eq_fintype_card,Fintype.card_subtype]
  congr 1
  ext σ
  simp [comparisonNeighbors,AllowedPermutation]

theorem comparisonPermanent_bregman :
    Real.log ((comparableMatrix A).permanent:ℝ) ≤
      ∑ i : A, logFactorialMean (comparisonNeighbors i).card := by
  classical
  have he : Equiv.refl A ∈ matchingPerms (comparisonNeighbors (A:=A)) := by
    refine (mem_matchingPerms _ _).mpr (fun i => ?_)
    exact Finset.mem_filter.mpr ⟨mem_univ _,Or.inl le_rfl⟩
  rw [← comparison_matchings_card]
  exact bregman_log _ ⟨_,he⟩

end Poset
#print axioms bregman_log
#print axioms comparisonPermanent_bregman

end
end ComparableSorting
