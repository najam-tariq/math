import NT.NetworkScience.DeletionOrdering.MatchingReveal

open Finset
open scoped BigOperators Classical

namespace Newman
noncomputable section

namespace Match
namespace History

variable {A I : Type*} [Fintype A] [DecidableEq I]
  {color : A→I} {M : I→I→ℕ} (H : History color M)

def expectation (f : Full color M→ℝ) : ℝ :=
  (∑ p : H.Completion, f p.1)/Fintype.card H.Completion

def pairProbability (a b : A) : ℝ :=
  ((H.pairCompletions a b).card:ℝ)/Fintype.card H.Completion

def pairExpectation (a b : A) (f : Full color M→ℝ) : ℝ :=
  (∑ p∈H.pairCompletions a b, f p.1)/(H.pairCompletions a b).card

lemma pairProbability_nonneg (a b : A) : 0≤H.pairProbability a b := by
  unfold pairProbability
  positivity

lemma expectation_nonneg (f : Full color M→ℝ) (hf : ∀ p, 0≤f p) : 0≤H.expectation f :=
  div_nonneg (Finset.sum_nonneg fun p _ => hf p.1) (Nat.cast_nonneg _)

lemma expectation_const (c : ℝ) : H.expectation (fun _ => c)=c := by
  unfold expectation
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  have hc : (Fintype.card H.Completion:ℝ)≠0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

lemma expectation_le (f g : Full color M→ℝ) (h : ∀ p : H.Completion, f p.1≤g p.1) :
    H.expectation f ≤ H.expectation g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun p _ => h p) (Nat.cast_nonneg _)

lemma expectation_sum {B : Type*} (J : Finset B) (f : B→Full color M→ℝ) :
    H.expectation (fun p => ∑ b∈J, f b p) = ∑ b∈J, H.expectation (f b) := by
  unfold expectation
  rw [← Finset.sum_div,Finset.sum_comm]

lemma expectation_mul_const (x : ℝ) (f : Full color M→ℝ) :
    H.expectation (fun p => x*f p)=x*H.expectation f := by
  unfold expectation
  rw [← Finset.mul_sum,mul_div_assoc]

/-- Summing an observable over an exact-pair fiber gives the same sum
as summing it on the next completion space. -/
lemma sum_after_reveal (p : H.Completion) (a : A) (f : Full color M→ℝ) :
    (∑ q : (H.reveal p a).Completion, f q.1) =
      ∑ q∈H.pairCompletions a (H.perm p a), f q.1 := by
  have h := Fintype.sum_equiv (H.revealEquiv p a) (fun q => f q.1) (fun q => f q.1.1)
    (fun _ => rfl)
  rw [← Finset.sum_subtype (H.pairCompletions a (H.perm p a))
    (fun _ => by simp [pairCompletions]) (fun (q : H.Completion) => f q.1)] at h
  exact h

theorem pairExpectation_eq_reveal (p : H.Completion) (a : A) (f : Full color M→ℝ) :
    H.pairExpectation a (H.perm p a) f = (H.reveal p a).expectation f := by
  rw [pairExpectation, expectation, H.sum_after_reveal,H.reveal_completions_card]

/-- The elementary tower identity for uniform matching completions.
The pairing is sampled once; no replacement or extra independent
randomization at a later step is introduced. -/
theorem expectation_partition (a : A) (f : Full color M→ℝ) :
    H.expectation f = ∑ b : A, H.pairProbability a b * H.pairExpectation a b f := by
  have hs : (∑ b : A, ∑ p∈H.pairCompletions a b, f p.1) = ∑ p : H.Completion, f p.1 := by
    unfold pairCompletions
    simpa using (Finset.sum_fiberwise_eq_sum_filter (Finset.univ : Finset H.Completion)
      (Finset.univ : Finset A) (fun p => H.perm p a) (fun p => f p.1))
  rw [expectation,← hs,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : (H.pairCompletions a b).card=0
  · have he := Finset.card_eq_zero.mp h
    simp [pairProbability,pairExpectation,he]
  · have h' : ((H.pairCompletions a b).card:ℝ)≠0 := Nat.cast_ne_zero.mpr h
    unfold pairProbability pairExpectation
    field_simp

/-- A bound that holds in every feasible next history can be combined
using the exact one-step probabilities. -/
theorem expectation_le_of_revealed_bounds (a : A) (f : Full color M→ℝ) (bound : A→ℝ)
    (h : ∀ p : H.Completion, (H.reveal p a).expectation f ≤ bound (H.perm p a)) :
    H.expectation f ≤ ∑ b : A, H.pairProbability a b * bound b := by
  rw [H.expectation_partition]
  apply Finset.sum_le_sum
  intro b _
  by_cases hb : (H.pairCompletions a b).Nonempty
  · obtain ⟨p,hp⟩ := hb
    have he : H.perm p a=b := (Finset.mem_filter.mp hp).2
    apply mul_le_mul_of_nonneg_left _ (H.pairProbability_nonneg _ _)
    simpa only [he] using (le_of_eq_of_le (H.pairExpectation_eq_reveal p a f) (h p))
  · have hz : H.pairProbability a b=0 := by
      have he := Finset.not_nonempty_iff_eq_empty.mp hb
      simp [pairProbability,he]
    rw [hz,zero_mul,zero_mul]

lemma pairProbability_sum_one (a : A) : (∑ b : A,H.pairProbability a b)=1 := by
  unfold pairProbability
  rw [← Finset.sum_div,← Nat.cast_sum]
  unfold pairCompletions
  have he := Finset.sum_card_fiberwise_eq_card_filter
    (Finset.univ : Finset H.Completion) (Finset.univ : Finset A) (fun p => H.perm p a)
  simp only [Finset.mem_univ,Finset.filter_true,Finset.card_univ] at he
  rw [he,div_self]
  exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero

lemma pairExpectation_type (a b : A) (g : I→ℝ)
    (hb : (H.pairCompletions a b).Nonempty) :
    H.pairExpectation a b (fun p => g (color (p.1 a))) = g (color b) := by
  have hc : ((H.pairCompletions a b).card:ℝ)≠0 :=
    Nat.cast_ne_zero.mpr (Finset.card_ne_zero.mpr hb)
  unfold pairExpectation
  have he : (∑ p∈H.pairCompletions a b, g (color (p.1.1 a))) =
      ∑ _p∈H.pairCompletions a b, g (color b) := by
    apply Finset.sum_congr rfl
    intro p hp
    have h := (Finset.mem_filter.mp hp).2
    change g (color (H.perm p a))=_
    rw [h]
  rw [he,Finset.sum_const,nsmul_eq_mul,mul_comm, mul_div_cancel_right₀ _ hc]

theorem expectation_by_class [Fintype I] (a : A) (g : I→ℝ) :
    H.expectation (fun p => g (color (p.1 a))) =
      ∑ j : I, (((H.classCompletions a j).card:ℝ)/Fintype.card H.Completion)*g j := by
  have hs : (∑ j : I, ∑ p∈H.classCompletions a j, g (color (H.perm p a))) =
      ∑ p : H.Completion, g (color (H.perm p a)) := by
    unfold classCompletions
    simpa using (Finset.sum_fiberwise_eq_sum_filter (Finset.univ : Finset H.Completion)
       (Finset.univ : Finset I) (fun p => color (H.perm p a)) (fun p => g (color (H.perm p a))))
  unfold expectation
  change (∑ p : H.Completion, g (color (H.perm p a)))/_ = _
  rw [← hs,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro j _
  have he : (∑ p∈H.classCompletions a j, g (color (H.perm p a))) =
      ∑ _p∈H.classCompletions a j, g j := by
    apply Finset.sum_congr rfl
    intro p hp
    rw [(Finset.mem_filter.mp hp).2]
  rw [he,Finset.sum_const,nsmul_eq_mul,mul_div_right_comm]

theorem pairProbability_sum_type [Fintype I] (a : A) (g : I→ℝ) :
    (∑ b : A, H.pairProbability a b * g (color b)) =
      ∑ j : I, (((H.classCompletions a j).card:ℝ)/Fintype.card H.Completion)*g j := by
  rw [← H.expectation_by_class a g,H.expectation_partition a]
  apply Finset.sum_congr rfl
  intro b _
  by_cases hb : (H.pairCompletions a b).Nonempty
  · rw [H.pairExpectation_type a b g hb]
  · simp [pairProbability,Finset.not_nonempty_iff_eq_empty.mp hb]

#print axioms expectation_partition
#print axioms expectation_le_of_revealed_bounds

end History
end Match
end
end Newman
