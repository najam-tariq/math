import NT.NetworkScience.DeletionOrdering.ConfigurationExplosion

open Finset
open scoped BigOperators Classical

namespace Newman
noncomputable section
namespace Retention

variable {V : Type*} [Fintype V] [DecidableEq V]

def average (s : V→ℝ) (fixed : Finset V) (f : (V→Bool)→ℝ) : ℝ :=
  ∑ χ, weight s fixed χ*f χ

def bit (χ : V→Bool) (v : V) : ℝ := if χ v then 1 else 0

lemma average_const (s : V→ℝ) (fixed : Finset V) (c : ℝ) :
    average s fixed (fun _ => c)=c := by
  unfold average
  rw [← Finset.sum_mul,weight_sum,one_mul]

lemma average_add (s : V→ℝ) (fixed : Finset V) (f g : (V→Bool)→ℝ) :
    average s fixed (fun χ => f χ+g χ)=average s fixed f+average s fixed g := by
  simp only [average,mul_add,Finset.sum_add_distrib]

lemma average_sub (s : V→ℝ) (fixed : Finset V) (f g : (V→Bool)→ℝ) :
    average s fixed (fun χ => f χ-g χ)=average s fixed f-average s fixed g := by
  simp only [average,mul_sub,Finset.sum_sub_distrib]

lemma average_mul_const (s : V→ℝ) (fixed : Finset V) (f : (V→Bool)→ℝ) (c : ℝ) :
    average s fixed (fun χ => f χ*c)=average s fixed f*c := by
  simp only [average,Finset.sum_mul,mul_assoc]

lemma average_const_mul (s : V→ℝ) (fixed : Finset V) (f : (V→Bool)→ℝ) (c : ℝ) :
    average s fixed (fun χ => c*f χ)=c*average s fixed f := by
  simp only [average,Finset.mul_sum,mul_left_comm]

lemma average_sum {I : Type*} (s : V→ℝ) (fixed : Finset V) (T : Finset I) (f : I→(V→Bool)→ℝ) :
    average s fixed (fun χ => ∑ i ∈ T, f i χ)=∑ i ∈ T, average s fixed (f i) := by
  simp only [average,Finset.mul_sum]
  rw [Finset.sum_comm]

lemma average_mono (s : V→ℝ) (fixed : Finset V) (hs₀ : ∀ v, 0 ≤ s v) (hs₁ : ∀ v, s v ≤ 1)
    {f g : (V→Bool)→ℝ} (h : ∀ χ, f χ ≤ g χ) : average s fixed f ≤ average s fixed g :=
  Finset.sum_le_sum (fun χ _ => mul_le_mul_of_nonneg_left (h χ) (weight_nonneg s fixed χ hs₀ hs₁))

lemma average_fresh_bit (s : V→ℝ) (fixed : Finset V) (v : V) (hv : v ∉ fixed) :
    average s fixed (fun χ => bit χ v)=s v := by
  unfold average bit
  rw [expectation_fresh_coin s fixed hv (fun _ => (1:ℝ))]
  simp only [mul_one,weight_sum]

lemma average_two_bits (s : V→ℝ) {v w : V} (hvw : v ≠ w) :
    average s ∅ (fun χ => bit χ v*bit χ w)=s v*s w := by
  have he : (fun χ => bit χ v*bit χ w)=(fun χ => if χ v then bit χ w else 0) := by
    funext χ
    unfold bit
    split_ifs <;> ring
  rw [he,average,expectation_fresh_coin s ∅ (Finset.notMem_empty v) (fun χ => bit χ w)]
  exact congrArg (fun y => s v*y) (average_fresh_bit s (insert v ∅) w (by simpa using hvw.symm))

lemma bit_sq (χ : V→Bool) (v : V) : bit χ v*bit χ v=bit χ v := by
  unfold bit
  split_ifs <;> norm_num

lemma average_centered_prod (s : V→ℝ) (v w : V) :
    average s ∅ (fun χ => (bit χ v-s v)*(bit χ w-s w)) =
      if v=w then s v*(1-s v) else 0 := by
  have he : (fun χ => (bit χ v-s v)*(bit χ w-s w)) =
      (fun χ => bit χ v*bit χ w-bit χ v*s w-s v*bit χ w+s v*s w) := by
    funext χ
    ring
  rw [he,average_add,average_sub,average_sub,average_mul_const,average_const_mul,average_const,
    average_fresh_bit s ∅ v (Finset.notMem_empty v),average_fresh_bit s ∅ w (Finset.notMem_empty w)]
  by_cases h : v=w
  · subst w
    simp only [bit_sq,if_true]
    rw [average_fresh_bit s ∅ v (Finset.notMem_empty v)]
    ring
  · rw [if_neg h,average_two_bits s h]
    ring

/-- Tight finite variance identity for weighted independent site flags. -/
theorem weighted_centered_square (s c : V→ℝ) :
    average s ∅ (fun χ => (∑ v, c v*(bit χ v-s v))^2) =
      ∑ v, (c v)^2*s v*(1-s v) := by
  simp_rw [pow_two,Finset.sum_mul_sum]
  rw [average_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [average_sum]
  have he (w : V) :
      average s ∅ (fun χ => (c v*(bit χ v-s v))*(c w*(bit χ w-s w))) =
        (c v*c w)*(if v=w then s v*(1-s v) else 0) := by
    have hf : (fun χ => (c v*(bit χ v-s v))*(c w*(bit χ w-s w))) =
        (fun χ => (c v*c w)*((bit χ v-s v)*(bit χ w-s w))) := by funext χ; ring
    rw [hf,average_const_mul,average_centered_prod]
  simp_rw [he,mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,if_true]
  ring

/-- The probability of a deviation of at least δ is at most the
weighted Bernoulli variance divided by δ². -/
theorem weighted_deviation_bound (s c : V→ℝ)
    (hs₀ : ∀ v, 0 ≤ s v) (hs₁ : ∀ v, s v ≤ 1) {δ : ℝ} (hδ : 0<δ) :
    average s ∅ (fun χ => if δ ≤ |∑ v, c v*(bit χ v-s v)| then 1 else 0) ≤ (∑ v, (c v)^2*s v*(1-s v))/δ^2 := by
  have hδ₂ : 0<δ^2 := pow_pos hδ _
  rw [← weighted_centered_square,div_eq_mul_inv,← average_mul_const]
  apply average_mono s ∅ hs₀ hs₁
  intro χ
  rw [← div_eq_mul_inv]
  split_ifs with h
  · apply (le_div_iff₀ hδ₂).2
    rw [one_mul]
    simpa only [sq_abs] using (pow_le_pow_left₀ hδ.le h 2)
  · exact div_nonneg (sq_nonneg _) hδ₂.le

end Retention

namespace OneType

variable {A V : Type*} [Fintype A] [Fintype V] [DecidableEq V]

def expectedExplodedExcess (owner : A→V) (s : V→ℝ) : ℝ :=
  ∑ v, (s v*(degree owner v:ℝ)*((degree owner v:ℝ)-1)-(degree owner v:ℝ))

lemma exploded_centered (owner : A→V) (s : V→ℝ) (χ : V→Bool) :
    explodedExcess owner χ-expectedExplodedExcess owner s =
      ∑ v, ((degree owner v:ℝ)*((degree owner v:ℝ)-1))*(Retention.bit χ v-s v) := by
  rw [explodedExcess_eq]
  unfold expectedExplodedExcess
  have hn : (∑ v : V,(degree owner v:ℝ))=(Fintype.card A:ℝ) := by
    have h := sum_by_owner owner (fun _ => 1)
    simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,mul_one] at h
    exact h.symm
  rw [← hn,Finset.sum_sub_distrib]
  rw [sub_sub_sub_cancel_right,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro v _
  unfold Retention.bit
  split_ifs <;> ring

/-- Uniform across all degree profiles of maximum degree D, retaining
vertices independently concentrates the exploded moment. -/
theorem exploded_deviation_bound (owner : A→V) (s : V→ℝ) (D : ℕ)
    (hs₀ : ∀ v, 0 ≤ s v) (hs₁ : ∀ v, s v ≤ 1) (hD : ∀ v, degree owner v ≤ D)
    {δ : ℝ} (hδ : 0<δ) :
    Retention.average s ∅ (fun χ => if δ ≤ |explodedExcess owner χ-expectedExplodedExcess owner s|
      then 1 else 0) ≤ (Fintype.card V:ℝ)*(D:ℝ)^4/δ^2 := by
  simp_rw [exploded_centered]
  refine (Retention.weighted_deviation_bound s _ hs₀ hs₁ hδ).trans ?_
  apply div_le_div_of_nonneg_right _ (sq_nonneg δ)
  calc
    _ ≤ ∑ _v : V, (D:ℝ)^4 := by
      apply Finset.sum_le_sum
      intro v _
      have hd : (degree owner v:ℝ) ≤ D := Nat.cast_le.mpr (hD v)
      have h₀ : 0 ≤ (degree owner v:ℝ) := Nat.cast_nonneg _
      have hp : 0 ≤ (degree owner v:ℝ)*((degree owner v:ℝ)-1) := by
        by_cases hz : degree owner v=0
        · simp [hz]
        · exact mul_nonneg h₀ (sub_nonneg.mpr (by exact_mod_cast (Nat.pos_of_ne_zero hz)))
      have hc : (degree owner v:ℝ)*((degree owner v:ℝ)-1) ≤ (D:ℝ)^2 := by
        calc
          _ ≤ (degree owner v:ℝ)*(degree owner v:ℝ) :=
            mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) h₀
          _ ≤ _ := by rw [← pow_two]; exact pow_le_pow_left₀ h₀ hd 2
      have hp₂ := pow_le_pow_left₀ hp hc 2
      have hprob : s v*(1-s v) ≤ 1 := by
        calc
          _ ≤ s v*1 := mul_le_mul_of_nonneg_left (sub_le_self _ (hs₀ v)) (hs₀ v)
          _ ≤ _ := by simpa using hs₁ v
      have hz : 0 ≤ s v*(1-s v) := mul_nonneg (hs₀ v) (sub_nonneg.mpr (hs₁ v))
      rw [mul_assoc]
      calc
        _ ≤ ((D:ℝ)^2)^2*(s v*(1-s v)) := mul_le_mul_of_nonneg_right hp₂ hz
        _ ≤ ((D:ℝ)^2)^2*1 := mul_le_mul_of_nonneg_left hprob (sq_nonneg _)
        _ = _ := by ring
    _ = _ := by rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

#print axioms Retention.weighted_centered_square
#print axioms exploded_deviation_bound

end OneType
end
end Newman
