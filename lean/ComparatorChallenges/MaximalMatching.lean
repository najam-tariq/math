/- Frozen reference for family 057. Keep separate from the candidate import graph. -/
import NT.GraphTheory.MaximalMatching.Local

open Finset
open scoped BigOperators

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

namespace BasteMatching

def selectedArcs (f : Mate) : Finset (Index × Index) :=
  univ.filter (fun a => f (port a.1 true) = port a.2 false)

@[simp] theorem mem_selectedArcs {f : Mate} {a : Index × Index} :
    a ∈ selectedArcs f ↔ f (port a.1 true) = port a.2 false := by
  simp [selectedArcs]

private theorem out_as_card (f : Mate) (i : Index) :
    Out (selectedArcs f) i = ((selectedArcs f).filter (fun a => a.1 = i)).card := by
  rw [Out, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]

private theorem in_as_card (f : Mate) (i : Index) :
    In (selectedArcs f) i = ((selectedArcs f).filter (fun a => a.2 = i)).card := by
  rw [In, ← Finset.sum_filter]
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one]

theorem out_count_eq (f : Mate) (i : Index) :
    Out (selectedArcs f) i = bit (crosses f i true) := by
  classical
  rw [out_as_card]
  by_cases h : crosses f i true
  · obtain ⟨j,hj⟩ := h
    have he : (selectedArcs f).filter (fun a => a.1 = i) = {(i,j)} := by
      ext a
      rcases a with ⟨u,v⟩
      simp only [Finset.mem_filter, mem_selectedArcs, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hh,rfl⟩
        rw [hj] at hh
        exact ⟨rfl, (congrArg Prod.fst hh).symm⟩
      · rintro ⟨rfl,rfl⟩
        exact ⟨hj,rfl⟩
    have hh : crosses f i true := ⟨j,hj⟩
    simp [he, bit, hh]
  · have he : (selectedArcs f).filter (fun a => a.1 = i) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      rintro ⟨u,v⟩ hv
      have ⟨hm,hu⟩ := Finset.mem_filter.mp hv
      change u = i at hu
      subst u
      exact h ⟨v,mem_selectedArcs.mp hm⟩
    simp [he, bit, h]

theorem reverse_selected_iff {f : Mate} (hf : ValidMate graph f) (u v : Index) :
    f (port u true) = port v false ↔ f (port v false) = port u true := by
  constructor <;> intro h
  all_goals
    have he := congrArg f h
    rw [hf.involutive] at he
    exact he.symm

theorem in_count_eq {f : Mate} (hf : ValidMate graph f) (i : Index) :
    In (selectedArcs f) i = bit (crosses f i false) := by
  classical
  rw [in_as_card]
  by_cases h : crosses f i false
  · obtain ⟨j,hj⟩ := h
    have he : (selectedArcs f).filter (fun a => a.2 = i) = {(j,i)} := by
      ext a
      rcases a with ⟨u,v⟩
      simp only [Finset.mem_filter, mem_selectedArcs, Finset.mem_singleton, Prod.mk.injEq]
      constructor
      · rintro ⟨hh,hv⟩
        subst v
        have hr := (reverse_selected_iff hf u i).mp hh
        rw [hj] at hr
        exact ⟨(congrArg Prod.fst hr).symm,rfl⟩
      · rintro ⟨hu,hv⟩
        subst u
        subst v
        exact ⟨(reverse_selected_iff hf j i).mpr hj,rfl⟩
    have hh : crosses f i false := ⟨j,hj⟩
    simp [he, bit, hh]
  · have he : (selectedArcs f).filter (fun a => a.2 = i) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      rintro ⟨u,v⟩ hv
      have ⟨hm,hu⟩ := Finset.mem_filter.mp hv
      change v = i at hu
      subst v
      exact h ⟨u,(reverse_selected_iff hf u i).mp (mem_selectedArcs.mp hm)⟩
    simp [he, bit, h]

theorem arc_of_same_group {u v : Index} (hu : u ≠ hub) (hv : v ≠ hub)
    (hg : group u = group v) (hne : u ≠ v) : arc u v := by
  cases u with
  | none => exact (hu rfl).elim
  | some a =>
    cases v with
    | none => exact (hv rfl).elim
    | some b =>
      refine ⟨hg,?_⟩
      intro h
      apply hne
      exact congrArg some (Prod.ext hg (h.1.trans h.2.symm))

theorem selected_permitted {f : Mate} (hf : ValidMate graph f) :
    ∀ a ∈ selectedArcs f, arc a.1 a.2 := by
  rintro ⟨i,j⟩ h
  have he := mem_selectedArcs.mp h
  have hn : f (port i true) ≠ port i true := by rw [he]; simp [port,col]
  have ha := hf.adjacent _ hn
  rw [he] at ha
  exact (show true ≠ false ∧ arc i j from ha).2

theorem fixedCount_local_sum (f : Mate) :
    fixedCount f = ∑ i : Index, ((freeRows f i).card + (freeCols f i).card) := by
  classical
  let S : Finset Vertex := univ.filter (fun v => f v = v)
  have he : fixedCount f = S.card := by
    unfold fixedCount
    congr 1
    ext v
    simp [S]
  rw [he]
  rw [Finset.card_eq_sum_card_fiberwise (f:=Prod.fst) (t:=(univ : Finset Index))
    (fun _ _ => Finset.mem_univ _)]
  apply Finset.sum_congr rfl
  intro i _
  have hs : S.filter (fun v => v.1 = i) = freeRows f i ∪ freeCols f i := by
    ext v
    rcases v with ⟨j,r | c⟩ <;> simp [S, freeRows,freeCols,allRows,allCols,row,col,and_comm,eq_comm]
  rw [hs, Finset.card_union_of_disjoint]
  apply Finset.disjoint_left.mpr
  intro v hv hw
  obtain ⟨c,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hw).1
  exact col_not_mem_allRows _ _ _ (Finset.mem_filter.mp hv).1

theorem fixedCount_le_147 {f : Mate} (hf : ValidMate graph f) : fixedCount f ≤ 147 := by
  classical
  let p (i : Index) : Prop := f (port i true) = port i true
  let m (i : Index) : Prop := f (port i false) = port i false
  let r (i : Index) := (freeRows f i).card
  let c (i : Index) := (freeCols f i).card
  have hloc (i : Index) := local_bounds
    (bit (crosses f i true)) (bit (crosses f i false)) (r i) (c i) (bit (p i)) (bit (m i))
    (by unfold bit; split <;> omega) (by unfold bit; split <;> omega)
    (block_balance hf i) (port_exclusion i true) (port_exclusion i false)
    (freePort_count i) (if_freeRow_few_cols hf i) (if_freeRow_cols_are_ports hf i)
  have hnoMix : ∀ i j, i ≠ hub → j ≠ hub → group i = group j → p i → ¬ m j := by
    intro i j hi hj hg hp hm
    by_cases he : i = j
    · subst j
      have h := (hloc i).2.2.2
      rw [show bit (p i) = 1 by simp [bit,hp], show bit (m i) = 1 by simp [bit,hm]] at h
      omega
    · exact hf.uncoveredIndependent _ _ hp hm ⟨by decide, arc_of_same_group hi hj hg he⟩
  have hsum := total_excess_le_two (selectedArcs f) hub group p m (fun i => excess (r i) (c i))
    (fun a h ha hb => arc_stays (selected_permitted hf a h) ha hb)
    hnoMix
    (fun i hn => by
      rw [out_count_eq,in_count_eq hf]
      exact (hloc i).1 (by simp [bit,hn]))
    (fun i hn => by
      rw [out_count_eq,in_count_eq hf]
      exact (hloc i).2.1 (by simp [bit,hn]))
    (by rw [out_count_eq,in_count_eq hf]; exact (hloc hub).2.2.1)
  have hn : Fintype.card Index = 145 := by decide
  have hfx : (fixedCount f : ℤ) = ∑ i : Index, ((r i : ℤ) + (c i : ℤ)) := by
    exact_mod_cast fixedCount_local_sum f
  simp only [excess, Finset.sum_sub_distrib, ← hfx, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, hn, mul_one] at hsum
  omega

theorem every_maximal_matching_at_least_3479 {M : graph.Subgraph}
    (hM : MaximalMatching M) : 3479 ≤ matchingSize M := by
  have hfixed := fixedCount_le_147 (mate_valid hM)
  have hbal := matched_unmatched_balance hM.1
  rw [vertex_count] at hbal
  omega

theorem witness_rhs : RHS (Fintype.card Vertex) 24 = 3479 - 1/96 := by
  rw [vertex_count]
  norm_num [RHS]

theorem conjecture1_numerical_false : ¬ NumericalConjecture := by
  intro h
  obtain ⟨M,hM,hbound⟩ := h graph 24 (by decide) graph_connected graph_regular
  have hc := every_maximal_matching_at_least_3479 hM
  have hq : (3479 : ℚ) ≤ (matchingSize M : ℚ) := by exact_mod_cast hc
  rw [witness_rhs] at hbound
  linarith

#print axioms fixedCount_le_147
#print axioms every_maximal_matching_at_least_3479
#print axioms conjecture1_numerical_false

end BasteMatching
