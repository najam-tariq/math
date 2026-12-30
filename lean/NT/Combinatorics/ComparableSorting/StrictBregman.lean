import NT.Combinatorics.ComparableSorting.InducedPathFailure
import NT.Combinatorics.ComparableSorting.PermanentEntropyBound

namespace ComparableSorting

open Finset
open scoped BigOperators

noncomputable section

variable {A : Type*} [Fintype A] [DecidableEq A]

theorem rowOrder_realizes_list (l : List A) (hl : l.Nodup) (hall : ∀ a : A, a ∈ l) :
    ∃ f : Ranks A, rowOrder f = l := by
  classical
  have hset : l.toFinset=univ := by ext a; simp [hall]
  have hcard : l.length=Fintype.card A := by
    rw [← List.toFinset_card_of_nodup hl,hset,Finset.card_univ]
  have hget : Function.Bijective l.get := ⟨List.nodup_iff_injective_get.mp hl,by
    intro a
    exact List.mem_iff_get.mp (hall a)⟩
  let e : Fin (Fintype.card A) ≃ A :=
    (finCongr hcard.symm).trans (Equiv.ofBijective l.get hget)
  refine ⟨e.symm,?_⟩
  unfold rowOrder
  rw [Equiv.symm_symm]
  apply List.ext_getElem
  · rw [List.length_ofFn,hcard]
  · intro j hj hl
    simp only [List.getElem_ofFn]
    rfl

theorem failing_comparison_order [PartialOrder A] {a b c : A}
    (hab : Comparable a b) (hbc : Comparable b c) (hac : ¬Comparable a c) :
    ∃ f : Ranks A, GreedyFailure comparisonNeighbors (rowOrder f) univ := by
  classical
  have hab' : a≠b := fun e => hac (e ▸ hbc)
  have hac' : a≠c := fun e => hac (Or.inl e.le)
  have hbc' : b≠c := fun e => hac (e ▸ hab)
  let S : Finset A := {a,b,c}
  let P : Finset A := univ \ S
  let pre := P.toList
  let l := pre++[b,c,a]
  have hpre : pre.Nodup := Finset.nodup_toList _
  have hset : pre.toFinset=P := Finset.toList_toFinset _
  have hn : l.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨hpre,by simp [hab',hac',hbc',Ne.symm hab',Ne.symm hac',Ne.symm hbc'],?_⟩
    intro x hx y hy he
    subst y
    have hp : x∈P := Finset.mem_toList.mp hx
    have hs : x∈S := by simpa [S,or_comm,or_left_comm,or_assoc] using hy
    exact (Finset.mem_sdiff.mp hp).2 hs
  have hall : ∀ x : A, x∈l := by
    intro x
    by_cases hx : x∈S
    · apply List.mem_append.mpr
      right
      simpa [S,or_comm,or_left_comm,or_assoc] using hx
    · apply List.mem_append.mpr
      left
      exact Finset.mem_toList.mpr (Finset.mem_sdiff.mpr ⟨mem_univ _,hx⟩)
  have ht := failure_on_three comparisonNeighbors hab' hac' hbc'
    (Finset.mem_filter.mpr ⟨mem_univ _,hab.symm⟩)
    (Finset.mem_filter.mpr ⟨mem_univ _,hbc.symm⟩)
    (fun hp => hac (Finset.mem_filter.mp hp).2)
  have hC : (univ : Finset A) \ pre.toFinset = S := by
    rw [hset]
    ext x
    simp [P]
  have hf : GreedyFailure comparisonNeighbors l univ :=
    failure_after_diagonal comparisonNeighbors pre _ univ hpre (Finset.subset_univ _)
      (fun x _ => Finset.mem_filter.mpr ⟨mem_univ _,Or.inl le_rfl⟩) (hC.symm ▸ ht)
  obtain ⟨f,hf'⟩ := rowOrder_realizes_list l hn hall
  exact ⟨f,hf'.symm ▸ hf⟩

theorem matching_pathWeight_budget_strict (N : A→Finset A) (f : Ranks A)
    (hf : GreedyFailure N (rowOrder f) univ) :
    (∑ σ ∈ matchingPerms N, pathWeight N (rowOrder f) univ (rowPath f σ))<1 := by
  classical
  rw [← Finset.sum_image (f:=fun s => pathWeight N (rowOrder f) univ s)
    (rowPath_injective f).injOn]
  refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_).trans_lt (greedy_weight_budget_strict N hf)
  · intro s hs
    obtain ⟨σ,hσ,rfl⟩ := Finset.mem_image.mp hs
    simpa only [rowPath,usedColumns_rowOrder] using
      perm_path_complete N σ hσ (rowOrder f) (rowOrder_nodup f)
  · intro s hs _
    exact (pathWeight_pos _ _ _ _ hs).le

theorem logMatching_count_lt_order_cost (N : A→Finset A) (f : Ranks A)
    (hN : (matchingPerms N).Nonempty) (hf : GreedyFailure N (rowOrder f) univ) :
    ((matchingPerms N).card:ℝ)*Real.log ((matchingPerms N).card:ℝ) <
      ∑ σ ∈ matchingPerms N, ∑ i : A,
        Real.log (rowRankCount f (neighborRows N σ i) i:ℝ) := by
  classical
  have hw (σ : Equiv.Perm A) (hσ : σ∈matchingPerms N) :
      rowPath f σ ∈ completions N (rowOrder f) univ := by
    simpa only [rowPath,usedColumns_rowOrder] using
      perm_path_complete N σ hσ (rowOrder f) (rowOrder_nodup f)
  have he := log_card_lt_total_neg_log (matchingPerms N) hN
    (fun σ => pathWeight N (rowOrder f) univ (rowPath f σ))
    (fun σ hσ => pathWeight_pos _ _ _ _ (hw σ hσ)) (matching_pathWeight_budget_strict N f hf)
  apply he.trans_eq
  apply Finset.sum_congr rfl
  intro σ hσ
  calc
    _ = pathLogCost N (rowOrder f) univ (rowPath f σ) :=
      (pathLogCost_eq_neg_log _ _ _ _ (hw σ hσ)).symm
    _ = pathLogCost N (rowOrder f) (usedColumns σ (rowOrder f)) (rowPath f σ) := by
      rw [usedColumns_rowOrder]
    _ = ((rowOrder f).map (fun i => Real.log (rowRankCount f (neighborRows N σ i) i:ℝ))).sum :=
      pathLogCost_eq_suffix_sum N f σ _ [] rfl
    _ = _ := by
      rw [← List.sum_toFinset _ (rowOrder_nodup f)]
      congr 1
      ext i
      simp

theorem bregman_log_strict (N : A → Finset A) (hN : (matchingPerms N).Nonempty)
    (f₀ : Ranks A) (hf₀ : GreedyFailure N (rowOrder f₀) univ) :
    Real.log ((matchingPerms N).card:ℝ) < ∑ i : A, logFactorialMean (N i).card := by
  classical
  let M : ℝ := (matchingPerms N).card
  let R : ℝ := Fintype.card (Ranks A)
  let L := ∑ i : A, logFactorialMean (N i).card
  have hM : 0<M := by dsimp [M]; exact_mod_cast (Finset.card_pos.mpr hN)
  haveI : Nonempty (Ranks A) := ⟨f₀⟩
  have hR : 0<R := by dsimp [R]; exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Ranks A))
  have hav (σ : Equiv.Perm A) (hσ : σ∈matchingPerms N) (i : A) :
      (∑ f : Ranks A, Real.log (rowRankCount f (neighborRows N σ i) i:ℝ)) =
        R*logFactorialMean (N i).card := by
    have hi : i∈neighborRows N σ i :=
      Finset.mem_map.mpr ⟨σ i,(mem_matchingPerms N σ).mp hσ i,σ.symm_apply_apply i⟩
    simpa only [neighborRows,Finset.card_map,R] using average_log_rowRankCount (n:=Fintype.card A) hi
  have hsum : (∑ f : Ranks A, M*Real.log M) < ∑ f : Ranks A,
      ∑ σ ∈ matchingPerms N, ∑ i : A,
        Real.log (rowRankCount f (neighborRows N σ i) i:ℝ) := by
    apply Finset.sum_lt_sum
    · exact fun f _ => logMatching_count_le_order_cost N f hN
    · exact ⟨f₀,mem_univ _,logMatching_count_lt_order_cost N f₀ hN hf₀⟩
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
  change R*(M*Real.log M) < M*(R*L) at hsum
  apply lt_of_mul_lt_mul_left _ (mul_nonneg hR.le hM.le)
  linarith only [hsum]

theorem comparisonPermanent_bregman_strict [PartialOrder A] {a b c : A}
    (hab : Comparable a b) (hbc : Comparable b c) (hac : ¬Comparable a c) :
    Real.log ((comparableMatrix A).permanent:ℝ) <
      ∑ i : A, logFactorialMean (comparisonNeighbors i).card := by
  classical
  have he : Equiv.refl A ∈ matchingPerms (comparisonNeighbors (A:=A)) := by
    refine (mem_matchingPerms _ _).mpr (fun i => ?_)
    exact Finset.mem_filter.mpr ⟨mem_univ _,Or.inl le_rfl⟩
  obtain ⟨f,hf⟩ := failing_comparison_order hab hbc hac
  rw [← comparison_matchings_card]
  exact bregman_log_strict _ ⟨_,he⟩ f hf

#print axioms comparisonPermanent_bregman_strict

end
end ComparableSorting
