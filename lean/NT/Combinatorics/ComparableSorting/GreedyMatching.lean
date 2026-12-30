import NT.Combinatorics.ComparableSorting.GreedyWeights
import NT.Combinatorics.ComparableSorting.RowRankAverage
import NT.Combinatorics.ComparableSorting.CountingInjection
import Mathlib.Data.List.OfFn

namespace ComparableSorting

open Finset
open scoped BigOperators

noncomputable section

variable {A : Type*} [Fintype A] [DecidableEq A]

def matchingPerms (N : A → Finset A) : Finset (Equiv.Perm A) :=
  univ.filter fun σ => ∀ i, σ i∈N i

@[simp] theorem mem_matchingPerms (N : A → Finset A) (σ : Equiv.Perm A) :
    σ∈matchingPerms N ↔ ∀ i, σ i∈N i := by simp [matchingPerms]

def rowOrder (f : Ranks A) : List A := List.ofFn f.symm

theorem rowOrder_nodup (f : Ranks A) : (rowOrder f).Nodup :=
  List.nodup_ofFn.mpr f.symm.injective

@[simp] theorem mem_rowOrder (f : Ranks A) (i : A) : i ∈ rowOrder f :=
  List.mem_ofFn.mpr ⟨f i,f.symm_apply_apply _⟩

theorem sorted_rowOrder (f : Ranks A) : (rowOrder f).Pairwise (fun i j => f i<f j) := by
  unfold rowOrder
  apply List.pairwise_ofFn.mpr
  intro i j hij
  simpa only [Equiv.apply_symm_apply] using hij

def usedColumns (σ : Equiv.Perm A) (l : List A) : Finset A := l.toFinset.map σ.toEmbedding

theorem erase_usedColumns_cons (σ : Equiv.Perm A) (i : A) (l : List A) (hi : i∉l) :
    (usedColumns σ (i::l)).erase (σ i) = usedColumns σ l := by
  ext x
  simp only [usedColumns,Finset.mem_erase,Finset.mem_map,List.mem_toFinset,List.mem_cons,
    Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨hx,j,hj,rfl⟩
    exact ⟨j,hj.resolve_left (fun h => hx (congrArg σ h)),rfl⟩
  · rintro ⟨j,hj,rfl⟩
    exact ⟨fun he => hi (σ.injective he ▸ hj),j,Or.inr hj,rfl⟩

theorem usedColumns_rowOrder (σ : Equiv.Perm A) (f : Ranks A) :
    usedColumns σ (rowOrder f)=univ := by
  ext x
  constructor
  · intro _; exact Finset.mem_univ x
  · intro _
    exact Finset.mem_map.mpr ⟨σ.symm x,List.mem_toFinset.mpr (mem_rowOrder _ _),σ.apply_symm_apply _⟩

theorem perm_path_complete (N : A→Finset A) (σ : Equiv.Perm A) (hσ : σ∈matchingPerms N)
    (l : List A) (hl : l.Nodup) :
    l.map σ ∈ completions N l (usedColumns σ l) := by
  induction l with
  | nil => simp [completions]
  | cons i l ih =>
    have hi := (List.nodup_cons.mp hl).1
    have htail := ih (List.nodup_cons.mp hl).2
    rw [← erase_usedColumns_cons σ i l hi] at htail
    change σ i :: l.map σ ∈ (N i ∩ usedColumns σ (i::l)).biUnion _
    apply Finset.mem_biUnion.mpr
    refine ⟨σ i,Finset.mem_inter.mpr ⟨(mem_matchingPerms N σ).mp hσ i,?_⟩,
      Finset.mem_map.mpr ⟨l.map σ,htail,rfl⟩⟩
    exact Finset.mem_map.mpr ⟨i,List.mem_toFinset.mpr (List.mem_cons_self ..),rfl⟩

abbrev rowPath (f : Ranks A) (σ : Equiv.Perm A) := (rowOrder f).map σ

theorem rowPath_injective (f : Ranks A) : Function.Injective (rowPath f) := by
  intro σ τ h
  apply Equiv.ext
  intro i
  exact List.map_inj_left.mp h i (mem_rowOrder f i)

theorem matching_pathWeight_budget (N : A→Finset A) (f : Ranks A) :
    (∑ σ ∈ matchingPerms N, pathWeight N (rowOrder f) univ (rowPath f σ))≤1 := by
  classical
  rw [← Finset.sum_image (f:=fun s => pathWeight N (rowOrder f) univ s)
    (rowPath_injective f).injOn]
  refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_).trans (greedy_weight_budget N (rowOrder f) univ)
  · intro s hs
    obtain ⟨σ,hσ,rfl⟩ := Finset.mem_image.mp hs
    simpa only [rowPath,usedColumns_rowOrder] using
      perm_path_complete N σ hσ (rowOrder f) (rowOrder_nodup f)
  · intro s hs _
    exact (pathWeight_pos _ _ _ _ hs).le

def neighborRows (N : A → Finset A) (σ : Equiv.Perm A) (i : A) : Finset A :=
  (N i).map σ.symm.toEmbedding

theorem rowOrder_suffix_membership (f : Ranks A) {pre tail : List A} {i j : A}
    (h : pre ++ i::tail = rowOrder f) :
    j ∈ i::tail ↔ f i≤f j := by
  have hp := sorted_rowOrder f
  rw [← h,List.pairwise_append,List.pairwise_cons] at hp
  constructor
  · intro hj
    rcases List.mem_cons.mp hj with rfl | hmem
    · rfl
    · exact (hp.2.1.1 j hmem).le
  · intro hle
    have hm := mem_rowOrder f j
    rw [← h,List.mem_append] at hm
    exact hm.resolve_left (fun he => (not_lt_of_ge hle)
      (hp.2.2 j he i (List.mem_cons_self ..)))

theorem available_card_eq_rowRankCount (N : A→Finset A) (f : Ranks A) (σ : Equiv.Perm A)
    {pre tail : List A} {i : A} (h : pre ++ i::tail = rowOrder f) :
    (N i ∩ usedColumns σ (i::tail)).card = rowRankCount f (neighborRows N σ i) i := by
  have he : (N i ∩ usedColumns σ (i::tail)).map σ.symm.toEmbedding =
      (neighborRows N σ i).filter (fun j => f i≤f j) := by
    ext j
    constructor
    · intro hj
      obtain ⟨x,hx,rfl⟩ := Finset.mem_map.mp hj
      obtain ⟨hxN,hxU⟩ := Finset.mem_inter.mp hx
      obtain ⟨y,hy,rfl⟩ := Finset.mem_map.mp hxU
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_map.mpr ⟨σ y,hxN,rfl⟩,
          (σ.symm_apply_apply y).symm ▸ (rowOrder_suffix_membership f h).mp (List.mem_toFinset.mp hy)⟩
    · intro hj
      obtain ⟨hjN,hbound⟩ := Finset.mem_filter.mp hj
      obtain ⟨x,hx,he⟩ := Finset.mem_map.mp hjN
      refine Finset.mem_map.mpr ⟨x,Finset.mem_inter.mpr ⟨hx,?_⟩,he⟩
      exact Finset.mem_map.mpr ⟨j,List.mem_toFinset.mpr ((rowOrder_suffix_membership f h).mpr hbound),
        by rw [← he]; exact σ.apply_symm_apply x⟩
  exact (Finset.card_map σ.symm.toEmbedding).symm.trans (congrArg Finset.card he)

theorem pathLogCost_eq_suffix_sum (N : A→Finset A) (f : Ranks A) (σ : Equiv.Perm A)
    (suffix pre : List A) (h : pre++suffix=rowOrder f) :
    pathLogCost N suffix (usedColumns σ suffix) (suffix.map σ) =
      (suffix.map (fun i => Real.log (rowRankCount f (neighborRows N σ i) i:ℝ))).sum := by
  induction suffix generalizing pre with
  | nil => simp [pathLogCost]
  | cons i tail ih =>
    have hnodup := rowOrder_nodup f
    rw [← h,List.nodup_append] at hnodup
    have hi := (List.nodup_cons.mp hnodup.2.1).1
    change Real.log ((N i ∩ usedColumns σ (i::tail)).card:ℝ) +
      pathLogCost N tail ((usedColumns σ (i::tail)).erase (σ i)) (tail.map σ)=_
    rw [available_card_eq_rowRankCount N f σ h,erase_usedColumns_cons σ i tail hi,
      ih (pre++[i]) (by simpa [List.append_assoc] using h)]
    rfl

theorem logMatching_count_le_order_cost (N : A→Finset A) (f : Ranks A)
    (hN : (matchingPerms N).Nonempty) :
    ((matchingPerms N).card:ℝ)*Real.log ((matchingPerms N).card:ℝ) ≤
      ∑ σ ∈ matchingPerms N, ∑ i : A,
        Real.log (rowRankCount f (neighborRows N σ i) i:ℝ) := by
  classical
  have hw (σ : Equiv.Perm A) (hσ : σ∈matchingPerms N) :
      rowPath f σ ∈ completions N (rowOrder f) univ := by
    simpa only [rowPath,usedColumns_rowOrder] using
      perm_path_complete N σ hσ (rowOrder f) (rowOrder_nodup f)
  have he := log_card_le_total_neg_log (matchingPerms N) hN
    (fun σ => pathWeight N (rowOrder f) univ (rowPath f σ))
    (fun σ hσ => pathWeight_pos _ _ _ _ (hw σ hσ)) (matching_pathWeight_budget N f)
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

#print axioms matching_pathWeight_budget
#print axioms logMatching_count_le_order_cost

end
end ComparableSorting
