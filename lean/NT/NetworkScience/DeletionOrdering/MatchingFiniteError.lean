import NT.NetworkScience.DeletionOrdering.MatchingReveal
import NT.NetworkScience.DeletionOrdering.MatchingConcrete
import NT.NetworkScience.DeletionOrdering.LocalError

open Finset Filter
open scoped BigOperators Topology Classical

namespace Newman
noncomputable section

namespace Match
namespace History

variable {A I : Type*} [Fintype A] [DecidableEq I]
  {color : A→I} {M : I→I→ℕ} (H : History color M)

def allType (color : A→I) (i : I) : Finset A :=
  Finset.univ.filter (fun a => color a=i)

def lockedType (i : I) : Finset A := H.locked.filter (fun a => color a=i)

lemma freeType_eq_sdiff (i : I) : H.freeType i = allType color i \ H.locked := by
  ext a
  simp [freeType,allType,and_comm]

lemma lockedType_eq_inter (i : I) : H.lockedType i = H.locked ∩ allType color i := by
  ext a
  simp [lockedType,allType]

lemma freeType_card (i : I) :
    (H.freeType i).card=(allType color i).card-(H.lockedType i).card := by
  rw [H.freeType_eq_sdiff,Finset.card_sdiff,H.lockedType_eq_inter]

lemma lockedType_card_le (i : I) : (H.lockedType i).card ≤ H.locked.card :=
  Finset.card_filter_le _ _

lemma lockedCount_le_lockedType (i j : I) : H.lockedCount i j ≤ (H.lockedType i).card := by
  exact Finset.card_le_card (fun _ h => Finset.mem_filter.mpr
    ⟨(Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2.1⟩)

lemma lockedCount_le_table (i j : I) : H.lockedCount i j ≤ M i j := by
  rw [← H.reference.2.counts i j]
  exact Finset.card_le_card (fun _ h => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2⟩)

lemma table_le_type (H : History color M) (i j : I) : M i j ≤ (allType color i).card := by
  rw [← H.reference.2.counts i j]
  exact Finset.card_le_card (fun _ h => Finset.mem_filter.mpr
    ⟨Finset.mem_univ _,(Finset.mem_filter.mp h).2.1⟩)

/-- Quantitative comparison with the full unexposed row. No assumptions
on how the already exposed pairs were selected are needed. -/
theorem conditional_class_error {a : A} {i : I} (ha : a∈H.freeType i) (j : I) :
    |((H.classCompletions a j).card:ℝ)/Fintype.card H.Completion -
       (M i j:ℝ)/(allType color i).card| ≤
    ((H.lockedType i).card:ℝ)/(H.freeType i).card := by
  have hN : 0<(allType color i).card := Finset.card_pos.mpr
    ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp ha).2.2⟩⟩
  have hfree : 0<(H.freeType i).card := Finset.card_pos.mpr ⟨a,ha⟩
  rw [H.freeType_card] at hfree
  have hlt := Nat.sub_pos_iff_lt.mp hfree
  rw [H.conditional_class_probability ha j,H.freeType_card,freeCount,
    Nat.cast_sub hlt.le,Nat.cast_sub (H.lockedCount_le_table i j)]
  exact exposure_ratio_error (Nat.cast_pos.mpr hN) (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (H.table_le_type i j)) (Nat.cast_nonneg _)
    (Nat.cast_le.mpr (H.lockedCount_le_lockedType i j)) (Nat.cast_lt.mpr hlt)

lemma candidates_card_lower (a : A) (j : I) :
    (allType color j).card - H.locked.card - 1 ≤ (H.candidates a j).card := by
  have hf := H.freeType_card j
  have hs := H.lockedType_card_le j
  have hc : (H.freeType j).card ≤ (H.candidates a j).card+1 := by
    by_cases ha : a∈H.freeType j
    · rw [candidates,Finset.card_erase_of_mem ha]
      omega
    · rw [candidates,Finset.erase_eq_of_notMem ha]
      omega
  omega

#print axioms conditional_class_error

end History
end Match

namespace Pairing

def rowRate (i : Type3) : ℕ := ![120000,165000,15000] i

def stubColorEquiv {n : ℕ} (i : Type3) :
    {p : Stub n // stubColor p=i} ≃ Fin (vertices n i) × Fin (degree i) where
  toFun p := (p.2 ▸ p.1.2)
  invFun x := ⟨⟨i,x⟩,rfl⟩
  left_inv p := by
    rcases p with ⟨⟨i',x⟩,h⟩
    change i'=i at h
    subst i'
    rfl
  right_inv _ := rfl

lemma fullType_card (n : ℕ) (i : Type3) :
    (Match.History.allType (stubColor (n := n)) i).card=rowRate i*n := by
  unfold Match.History.allType
  rw [← Fintype.card_subtype,Fintype.card_congr (stubColorEquiv i),Fintype.card_prod]
  fin_cases i <;> norm_num [vertices,rowRate,degree,excess] <;> ring

lemma poolRow_rate (plus : Bool) (n : ℕ) (i : Type3) :
    (∑ j, poolCounts plus n i j) = rowRate i*n := by
  rw [pool_row]
  fin_cases i <;> norm_num [vertices,rowRate,degree,excess] <;> ring

lemma rowRate_lower (i : Type3) : 15000≤rowRate i := by
  fin_cases i <;> decide

/-- Uniform conditional comparison for either exact finite mixing
table, allowing every previous exposure to be chosen adaptively. -/
theorem finite_matching_class_error (plus : Bool) {n : ℕ} (hn : n≠0)
    (H : Match.History (stubColor (n := n)) (poolCounts plus n))
    {a : Stub n} {i : Type3} (ha : a∈H.freeType i) (j : Type3) :
    |((H.classCompletions a j).card:ℝ)/Fintype.card H.Completion -
      (if plus then assortative else disassortative) i j/marginal i| ≤
    ((H.lockedType i).card:ℝ)/(H.freeType i).card := by
  rw [← pool_conditional_ratio plus hn i j,poolRow_rate,← fullType_card]
  exact H.conditional_class_error ha j

/-- A collision with a set of already visited vertices has conditional
probability at most five times its size divided by the available pool.
This includes returning to a vertex by a different stub. -/
theorem finite_matching_collision_bound (plus : Bool) {n : ℕ}
    (H : Match.History (stubColor (n := n)) (poolCounts plus n))
    {a : Stub n} (ha : a∉H.locked) (j : Type3)
    (visited : Finset (Vertex n)) (hn : (H.classCompletions a j).Nonempty)
    {B : ℕ} (hB : H.locked.card≤B) (hsize : B+1<15000*n) :
    ((H.badCompletions a j (stubsOver visited)).card:ℝ)/(H.classCompletions a j).card ≤
      (5*(visited.card:ℝ))/(15000*(n:ℝ)-B-1) := by
  letI : DecidableEq (Stub n) := Classical.decEq _
  rw [H.bad_partner_probability ha j (stubsOver visited) hn]
  have hden : (15000:ℝ)*(n:ℝ)-B-1>0 := by
    have hh : ((B+1:ℕ):ℝ) < ((15000*n:ℕ):ℝ) := Nat.cast_lt.mpr hsize
    push_cast at hh
    linarith
  have hc := H.candidates_card_lower a j
  rw [fullType_card] at hc
  have hh := Nat.mul_le_mul_right n (rowRate_lower j)
  have hden' : (15000:ℝ)*(n:ℝ)-B-1 ≤ ((H.candidates a j).card:ℝ) := by
    have h : 15000*n-B-1 ≤ (H.candidates a j).card := by omega
    have h₁ : B≤15000*n := by omega
    have h₂ : 1≤15000*n-B := by omega
    exact_mod_cast h
  have hnum : (((H.candidates a j)∩stubsOver visited).card:ℝ) ≤ 5*(visited.card:ℝ) := by
    exact_mod_cast (Finset.card_le_card Finset.inter_subset_right).trans (stubsOver_card visited)
  calc
    _ ≤ (5*(visited.card:ℝ))/(H.candidates a j).card :=
      div_le_div_of_nonneg_right hnum (Nat.cast_nonneg _)
    _ ≤ (5*(visited.card:ℝ))/(15000*(n:ℝ)-B-1) :=
      div_le_div_of_nonneg_left (by positivity) hden hden'

#print axioms finite_matching_class_error
#print axioms finite_matching_collision_bound

end Pairing
end
end Newman
