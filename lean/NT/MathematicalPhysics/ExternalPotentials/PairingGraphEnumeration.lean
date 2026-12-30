import NT.MathematicalPhysics.ExternalPotentials.PairingGraphData

namespace KontsevichExternal

open KontsevichPotential
open scoped NNReal BigOperators

def graphRowsBlock (j : Fin 15) : List (Pairing10 × ℕ) :=
  (((doubleFifthMatchings.drop (63*j.val)).take 63)).zip (graphCodeBlocks[j.val]?.getD [])

def graphRows : List (Pairing10 × ℕ) := (List.finRange 15).flatMap graphRowsBlock

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem graphRows_cover : graphRows.map Prod.fst=doubleFifthMatchings := by decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
theorem graphRowsBlock_checked (j : Fin 15) :
    (graphRowsBlock j).all (fun p => checkGraphRow p.1 p.2)=true := by
  fin_cases j <;> decide +kernel

theorem graphRows_checked {p : Pairing10 × ℕ} (hp : p ∈ graphRows) :
    checkGraphRow p.1 p.2=true := by
  obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hp
  exact List.all_eq_true.mp (graphRowsBlock_checked j) _ hj

def graphCategoryList : List ℕ :=
  (List.range 18).flatMap (fun i => List.replicate (graphCounts[i]?.getD 0) i)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
theorem graphRows_count_at (i : Fin 18) :
    (graphRows.map (fun p => codeKind p.2)).count i.val=graphCategoryList.count i.val := by
  fin_cases i <;> decide +kernel

theorem graphRows_count :
    (graphRows.map (fun p => codeKind p.2)).Perm graphCategoryList := by
  apply List.perm_iff_count.mpr
  intro i
  by_cases hi : i<18
  · exact graphRows_count_at ⟨i,hi⟩
  · have h1 : i ∉ (graphRows.map (fun p => codeKind p.2)) := by
      intro hh
      obtain ⟨p,hp,he⟩ := List.mem_map.mp hh
      exact hi (he ▸ (checkGraphRow_implies p.1 p.2 (graphRows_checked hp)).1)
    have h2 : i ∉ graphCategoryList := by
      intro hh
      obtain ⟨j,hj,hm⟩ := List.mem_flatMap.mp hh
      have he : i=j := List.eq_of_mem_replicate hm
      exact hi (he ▸ List.mem_range.mp hj)
    rw [List.count_eq_zero_of_not_mem h1,List.count_eq_zero_of_not_mem h2]

private theorem sum_comm_pairing_list {n : ℕ} (l : List Pairing10)
    (F : (Fin 10 → Fin n) → Pairing10 → ℂ) :
    (∑ z, (l.map (F z)).sum)=(l.map (fun m => ∑ z, F z m)).sum := by
  induction l with
  | nil => simp
  | cons m l ih =>
    simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,ih]

private theorem list_sum_flatMap_special {α β : Type*} (l : List α)
    (g : α → List β) (F : β → ℂ) :
    ((l.flatMap g).map F).sum = (l.map fun x => ((g x).map F).sum).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp [ih]

/-- The entire normalized Gaussian trace-square moment reduced to the
18 graph types, with exact multiplicities from the checked enumeration. -/
theorem wick_fifth_trace_square_graphs {n : ℕ} (lam : Fin n → ℝ≥0) :
    wick (coordinateVariance lam) (tracePower n 5 ^ 2) =
      ((List.range 18).map (fun i => ((graphCounts[i]?.getD 0 : ℕ) : ℂ)*graphPartition lam i)).sum := by
  rw [wick_fifth_trace_square_expanded,sum_comm_pairing_list,← graphRows_cover,List.map_map]
  have hh : (List.map ((fun m => ∑ z : Fin 10 → Fin n,
      pairingProduct lam (doubleCycleEdge z) m) ∘ Prod.fst) graphRows).sum =
      (graphRows.map (fun p => graphPartition lam (codeKind p.2))).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    exact contract_coded_row p.1 p.2 (graphRows_checked hp) lam
  rw [hh]
  change (List.map (graphPartition lam ∘ fun p => codeKind p.2) graphRows).sum = _
  rw [← List.map_map,(graphRows_count.map (graphPartition lam)).sum_eq]
  unfold graphCategoryList
  rw [list_sum_flatMap_special]
  simp [List.sum_replicate,nsmul_eq_mul]

#print axioms graphRowsBlock_checked
#print axioms wick_fifth_trace_square_graphs

end KontsevichExternal
