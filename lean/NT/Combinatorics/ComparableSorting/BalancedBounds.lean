import NT.Combinatorics.ComparableSorting.BalancedComparison

namespace ComparableSorting

open Finset
open scoped BigOperators

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] (s : I→ℕ)

/-- An extension of disjoint chains is determined by its word of
successive chain labels. No counting formula for multinomials is needed
for the resulting k^n upper bound. -/
theorem chains_extension_count_le_pow :
    extensionCount (Chains s)≤(Fintype.card I)^(Fintype.card (Chains s)) := by
  classical
  let code (a : Extensions (Chains s)) := fun r : Fin (Fintype.card (Chains s)) => (a.val.symm r).1
  have hinj : Function.Injective code := by
    intro a b h
    let w : SupportedPermutations (Chains s) := ⟨a.val.trans b.val.symm,fun z =>
      (compare_chains_iff s _ _).mpr (by
        have he := congrFun h (a.val z)
        simpa [code] using he)⟩
    let e : SupportedPermutations (Chains s) := ⟨Equiv.refl _,fun x => Or.inl le_rfl⟩
    have hr : recoverChains s (a,e)=recoverChains s (b,w) := by
      apply Equiv.ext
      intro x
      simp [recoverChains,e,w]
    exact congrArg Prod.fst (recoverChains_injective s hr)
  have h := Nat.card_le_card_of_injective code hinj
  rw [← extensionCount,Nat.card_eq_fintype_card,Fintype.card_fun,Fintype.card_fin] at h
  exact h

theorem balancedSize_budget (n k : ℕ) (hk : 0<k) (hkn : k≤n) (i : Fin k) :
    k*(balancedLength n k i-1)≤n-1 := by
  have h := Nat.div_add_mod n k
  have hq : 0<n/k := Nat.div_pos hkn hk
  unfold balancedLength
  split
  · rename_i hge
    have hr : 0<n%k := by
      by_contra! hn
      have he : n%k=0 := by omega
      rw [he,Nat.sub_zero] at hge
      exact (not_le_of_gt i.isLt) hge
    rw [Nat.add_sub_cancel]
    omega
  · rw [add_zero,Nat.mul_sub_left_distrib,mul_one]
    omega

theorem comparableCount_balanced_budget (n k : ℕ) (hk : 0<k) (hkn : k≤n) :
    k*comparableCount (Chains (balancedLength n k))≤n.choose 2 := by
  let C := Chains (balancedLength n k)
  have hsum : (∑ x : C, ((comparisonNeighbors x).card-1))=2*comparableCount C := by
    have he (x : C) (_ : x∈(univ : Finset C)) :
        (comparisonNeighbors x).card=((comparisonNeighbors x).card-1)+1 := by
      rw [comparisonNeighbors_card]
      omega
    have h := sum_comparisonNeighbors (A:=C)
    rw [Finset.sum_congr rfl he,Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul,
      Finset.card_univ,mul_one] at h
    change (∑ x : C, ((comparisonNeighbors x).card-1))+Fintype.card C =
      Fintype.card C+2*comparableCount C at h
    omega
  have hweight : (∑ x : C, k*((comparisonNeighbors x).card-1))≤n*(n-1) := by
    calc
      _ ≤ ∑ _ : C, (n-1) := by
        apply Finset.sum_le_sum
        intro x _
        rw [chain_neighbor_card]
        exact balancedSize_budget n k hk hkn x.1
      _ = _ := by
        rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
        change Fintype.card (Chains (balancedLength n k))*(n-1)=n*(n-1)
        rw [balancedTotal n k hk]
  rw [← Finset.mul_sum,hsum] at hweight
  rw [Nat.choose_two_right]
  apply (Nat.le_div_iff_mul_le (by decide : 0<2)).mpr
  simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using hweight

#print axioms chains_extension_count_le_pow
#print axioms comparableCount_balanced_budget

end
end ComparableSorting
