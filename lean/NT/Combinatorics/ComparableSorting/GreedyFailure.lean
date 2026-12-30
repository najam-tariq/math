import NT.Combinatorics.ComparableSorting.GreedyWeights

namespace ComparableSorting

open Finset
open scoped BigOperators

noncomputable section

variable {A B : Type*} [DecidableEq B] (N : A→Finset B)

/-- One genuinely selectable sequence leads to a row with no available
column. A complete-matching path cannot use its weight. -/
inductive GreedyFailure : List A → Finset B → Prop where
  | stuck (i : A) (tail : List A) (C : Finset B) (h : N i ∩ C=∅) :
      GreedyFailure (i::tail) C
  | next (i : A) (tail : List A) (C : Finset B) (b : B) (hb : b∈N i∩C)
      (h : GreedyFailure tail (C.erase b)) :
      GreedyFailure (i::tail) C

theorem greedy_weight_budget_strict {rows : List A} {C : Finset B}
    (h : GreedyFailure N rows C) :
    (∑ s ∈ completions N rows C, pathWeight N rows C s)<1 := by
  induction h with
  | stuck i tail C h =>
    simp [completions,h]
  | next i tail C b hb failure ih =>
    rw [completions,Finset.sum_biUnion]
    · have he (c : B) :
          (∑ s ∈ (completions N tail (C.erase c)).map (consEmbedding c), pathWeight N (i::tail) C s)
            = (∑ s ∈ completions N tail (C.erase c), pathWeight N tail (C.erase c) s) /
              ((N i∩C).card:ℝ) := by
          rw [Finset.sum_map,Finset.sum_div]
          rfl
      simp_rw [he]
      have hpos : 0<((N i∩C).card:ℝ) := by exact_mod_cast (Finset.card_pos.mpr ⟨b,hb⟩)
      calc
        _ < ∑ _ ∈ N i∩C, (1:ℝ)/((N i∩C).card:ℝ) := by
          apply Finset.sum_lt_sum
          · intro c _
            exact div_le_div_of_nonneg_right (greedy_weight_budget N tail (C.erase c)) hpos.le
          · exact ⟨b,hb,(div_lt_div_iff_of_pos_right hpos).mpr ih⟩
        _ = 1 := by simp [nsmul_eq_mul,one_div,hpos.ne']
    · intro a ha b hb hne
      apply Finset.disjoint_left.mpr
      intro path ha' hb'
      obtain ⟨s,_,he⟩ := Finset.mem_map.mp ha'
      obtain ⟨t,_,hf⟩ := Finset.mem_map.mp hb'
      exact hne (List.cons.inj (he.trans hf.symm)).1

theorem log_card_lt_total_neg_log {ι : Type*} (S : Finset ι) (hS : S.Nonempty)
    (w : ι → ℝ) (hp : ∀ i∈S, 0<w i) (hw : (∑ i ∈ S, w i)<1) :
    (S.card:ℝ)*Real.log (S.card:ℝ)<∑ i ∈ S, -Real.log (w i) := by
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
  have hh := mul_lt_mul_of_pos_left hw hM
  rw [Finset.sum_neg_distrib]
  linarith only [h,hh]

#print axioms greedy_weight_budget_strict
#print axioms log_card_lt_total_neg_log

end
end ComparableSorting
