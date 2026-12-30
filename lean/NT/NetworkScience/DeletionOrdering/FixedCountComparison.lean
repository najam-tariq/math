import NT.NetworkScience.DeletionOrdering.UniformFixedCounts

open Filter Finset
open scoped BigOperators Classical Topology

namespace Newman
noncomputable section
namespace SubsetSample

variable {A : Type*} [Fintype A] [DecidableEq A]

lemma sized_nonempty (r : Fin (Fintype.card A+1)) : Nonempty (Sized A r) := by
  apply Fintype.card_pos_iff.mp
  rw [sized_card]
  exact Nat.choose_pos (Nat.lt_succ_iff.mp r.2)

lemma iid_tail_mixture (p : ℝ) (P : ℕ→Prop) [DecidablePred P] :
    Retention.average (fun _ : A => p) ∅ (fun χ => if P (yesCount χ) then 1 else 0) =
      ∑ r : Fin (Fintype.card A+1), binomialWeight A p r*(if P r then 1 else 0) := by
  have he := iid_count_mixture p (fun S : Finset A => if P S.card then (1:ℝ) else 0)
  change (Retention.average (fun _ : A => p) ∅ (fun χ => if P (selected χ).card then (1:ℝ) else 0)) = _
  rw [he]
  apply Finset.sum_congr rfl
  intro r _
  letI := sized_nonempty r
  have hh : fixedSizeMean r (fun S : Finset A => if P S.card then (1:ℝ) else 0) =
      if P r then 1 else 0 := by
    unfold fixedSizeMean
    have h : (fun S : Sized A r => if P S.1.card then (1:ℝ) else 0) =
        (fun _ : Sized A r => if P r then (1:ℝ) else 0) := by funext S; rw [S.2]
    rw [h,FiniteAverage.mean_const]
  rw [hh]

/-- A tail of the iid size law transfers a one-sided monotone bound
to a uniform fixed size. No approximation or shift in the retention
rate enters this comparison. -/
theorem fixedSize_from_iid_tail (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (k : ℕ) (f : Finset A→ℝ) (hf : ∀ S, 0 ≤ f S)
    (P : ℕ→Prop) [DecidablePred P]
    (htail : (1:ℝ)/512 ≤ Retention.average (fun _ : A => p) ∅
      (fun χ => if P (yesCount χ) then 1 else 0))
    (hmean : ∀ r : Fin (Fintype.card A+1), P r → fixedSizeMean k f ≤ fixedSizeMean r f) :
    fixedSizeMean k f ≤ 512*Retention.average (fun _ : A => p) ∅ (fun χ => f (selected χ)) := by
  have hk := fixedSizeMean_nonneg (k := k) hf
  rw [iid_tail_mixture] at htail
  rw [iid_count_mixture]
  have h1 := mul_le_mul_of_nonneg_left htail hk
  have h2 :
      fixedSizeMean k f * (∑ r : Fin (Fintype.card A+1), binomialWeight A p r*(if P r then 1 else 0)) ≤
        ∑ r : Fin (Fintype.card A+1), binomialWeight A p r*fixedSizeMean r f := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro r _
    by_cases hr : P r
    · rw [if_pos hr,mul_one,mul_comm (fixedSizeMean k f)]
      exact mul_le_mul_of_nonneg_left (hmean r hr) (binomialWeight_nonneg hp₀ hp₁ r)
    · rw [if_neg hr,mul_zero,mul_zero]
      exact mul_nonneg (binomialWeight_nonneg hp₀ hp₁ r) (fixedSizeMean_nonneg hf)
  linarith only [h1,h2]

theorem fixedSize_increasing_bound (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (k : ℕ) (hm : (k:ℝ)=(Fintype.card A:ℝ)*p) (hv : 1 ≤ (Fintype.card A:ℝ)*(p*(1-p)))
    (f : Finset A→ℝ) (hf₀ : ∀ S,0 ≤ f S) (hf : Monotone f) :
    fixedSizeMean k f ≤ 512*Retention.average (fun _ : A => p) ∅ (fun χ => f (selected χ)) :=
  fixedSize_from_iid_tail p hp₀ hp₁ k f hf₀ (k ≤ ·)
    (Retention.both_size_tails p hp₀ hp₁ k hm hv).1
    (fun r hr => fixedSizeMean_monotone f hf hr (Nat.lt_succ_iff.mp r.2))

theorem fixedSize_decreasing_bound (p : ℝ) (hp₀ : 0 ≤ p) (hp₁ : p ≤ 1)
    (k : ℕ) (hm : (k:ℝ)=(Fintype.card A:ℝ)*p) (hv : 1 ≤ (Fintype.card A:ℝ)*(p*(1-p)))
    (f : Finset A→ℝ) (hf₀ : ∀ S,0 ≤ f S) (hf : Antitone f) :
    fixedSizeMean k f ≤ 512*Retention.average (fun _ : A => p) ∅ (fun χ => f (selected χ)) := by
  have hk : k ≤ Fintype.card A := by
    exact Nat.cast_le.mp (hm.trans_le (by simpa only [mul_one] using
      (mul_le_mul_of_nonneg_left hp₁ (Nat.cast_nonneg (α := ℝ) (Fintype.card A)))))
  exact fixedSize_from_iid_tail p hp₀ hp₁ k f hf₀ (· ≤ k)
    (Retention.both_size_tails p hp₀ hp₁ k hm hv).2 (fun r hr => fixedSizeMean_antitone f hf hr hk)

#print axioms fixedSize_increasing_bound
#print axioms fixedSize_decreasing_bound

end SubsetSample
end
end Newman
