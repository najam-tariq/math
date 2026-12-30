import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Union
import Mathlib.Tactic

namespace ComparableSorting

open Finset
open scoped BigOperators

noncomputable section

variable {A B : Type*} [DecidableEq B]

def consEmbedding (b : B) : List B ↪ List B :=
  ⟨List.cons b,fun _ _ h => (List.cons.inj h).2⟩

/-- The possible complete greedy paths. At each step the process may
choose any unused allowed column for the next row. -/
def completions (N : A → Finset B) : List A → Finset B → Finset (List B)
  | [], _ => {[]}
  | i::l, C => (N i ∩ C).biUnion fun b =>
      (completions N l (C.erase b)).map (consEmbedding b)

def pathWeight (N : A → Finset B) : List A → Finset B → List B → ℝ
  | [], _, [] => 1
  | i::l, C, b::s => pathWeight N l (C.erase b) s / ((N i ∩ C).card:ℝ)
  | _, _, _ => 0

def pathLogCost (N : A → Finset B) : List A → Finset B → List B → ℝ
  | i::l, C, b::s => Real.log ((N i ∩ C).card:ℝ) + pathLogCost N l (C.erase b) s
  | _, _, _ => 0

theorem pathWeight_pos (N : A → Finset B) (rows : List A) (C : Finset B)
    (path : List B) (h : path ∈ completions N rows C) : 0<pathWeight N rows C path := by
  induction rows generalizing C path with
  | nil => simp [completions] at h; subst path; simp [pathWeight]
  | cons i rows ih =>
    obtain ⟨b,hb,hp⟩ := Finset.mem_biUnion.mp h
    obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp hp
    have hc : 0 < ((N i ∩ C).card:ℝ) := by exact_mod_cast (Finset.card_pos.mpr ⟨b,hb⟩)
    exact div_pos (ih _ _ hs) hc

/-- All complete paths have total weight at most one. Failure branches
simply expend no weight at their leaves. -/
theorem greedy_weight_budget (N : A → Finset B) (rows : List A) (C : Finset B) :
    (∑ s ∈ completions N rows C, pathWeight N rows C s)≤1 := by
  induction rows generalizing C with
  | nil => simp [completions,pathWeight]
  | cons i rows ih =>
    rw [completions,Finset.sum_biUnion]
    · have he (b : B) :
          (∑ s ∈ (completions N rows (C.erase b)).map (consEmbedding b), pathWeight N (i::rows) C s)
            = (∑ s ∈ completions N rows (C.erase b), pathWeight N rows (C.erase b) s) /
              ((N i∩C).card:ℝ) := by
          rw [Finset.sum_map,Finset.sum_div]
          rfl
      simp_rw [he]
      calc
        _ ≤ ∑ _ ∈ N i∩C, (1:ℝ)/((N i∩C).card:ℝ) := by
          apply Finset.sum_le_sum
          intro b _
          exact div_le_div_of_nonneg_right (ih _) (Nat.cast_nonneg _)
        _ ≤ _ := by
          by_cases h : (N i∩C).Nonempty
          · have hn : ((N i∩C).card:ℝ)≠0 := by exact_mod_cast (Finset.card_pos.mpr h).ne'
            simp [nsmul_eq_mul,one_div,hn]
          · simp [Finset.not_nonempty_iff_eq_empty.mp h]
    · intro a ha b hb hne
      apply Finset.disjoint_left.mpr
      intro path ha' hb'
      obtain ⟨s,hs,he⟩ := Finset.mem_map.mp ha'
      obtain ⟨t,ht,hf⟩ := Finset.mem_map.mp hb'
      exact hne (List.cons.inj (he.trans hf.symm)).1

theorem pathLogCost_eq_neg_log (N : A → Finset B) (rows : List A) (C : Finset B)
    (path : List B) (h : path ∈ completions N rows C) :
    pathLogCost N rows C path = -Real.log (pathWeight N rows C path) := by
  induction rows generalizing C path with
  | nil =>
    simp [completions] at h
    subst path
    simp [pathLogCost,pathWeight]
  | cons i rows ih =>
    obtain ⟨b,hb,hp⟩ := Finset.mem_biUnion.mp h
    obtain ⟨s,hs,rfl⟩ := Finset.mem_map.mp hp
    have hc : 0 < ((N i ∩ C).card:ℝ) := by exact_mod_cast (Finset.card_pos.mpr ⟨b,hb⟩)
    change Real.log ((N i∩C).card:ℝ)+pathLogCost N rows (C.erase b) s =
      -Real.log (pathWeight N rows (C.erase b) s / ((N i∩C).card:ℝ))
    rw [Real.log_div (pathWeight_pos _ _ _ _ hs).ne' hc.ne',ih _ _ hs]
    ring

/-- Applying log x ≤ x-1 to |S| times each path weight gives the usual
finite entropy bound without a separate probabilistic formalization. -/
theorem log_card_le_total_neg_log {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (w : ι → ℝ) (hp : ∀ i∈S, 0<w i) (hw : (∑ i ∈ S, w i)≤1) :
    (S.card:ℝ)*Real.log (S.card:ℝ)≤∑ i ∈ S, -Real.log (w i) := by
  have hM : 0<(S.card:ℝ) := by exact_mod_cast (Finset.card_pos.mpr hS)
  have h : (∑ i ∈ S, Real.log ((S.card:ℝ)*w i)) ≤
      ∑ i ∈ S, ((S.card:ℝ)*w i-1) :=
    Finset.sum_le_sum fun i hi => Real.log_le_sub_one_of_pos (mul_pos hM (hp i hi))
  have he : (∑ i ∈ S, Real.log ((S.card:ℝ)*w i)) =
      (S.card:ℝ)*Real.log (S.card:ℝ) + ∑ i ∈ S,Real.log (w i) := by
    have hh : (∑ i ∈ S, Real.log ((S.card:ℝ)*w i)) =
        ∑ i ∈ S, (Real.log (S.card:ℝ)+Real.log (w i)) := by
      apply Finset.sum_congr rfl
      intro i hi
      exact Real.log_mul hM.ne' (hp i hi).ne'
    rw [hh,sum_add_distrib,sum_const,nsmul_eq_mul]
  rw [he,sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul,mul_one] at h
  have hh := mul_le_mul_of_nonneg_left hw hM.le
  rw [Finset.sum_neg_distrib]
  linarith only [h,hh]

#print axioms greedy_weight_budget
#print axioms log_card_le_total_neg_log

end
end ComparableSorting
