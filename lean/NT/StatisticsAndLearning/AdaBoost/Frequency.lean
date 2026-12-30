import NT.StatisticsAndLearning.AdaBoost.Clock

open Finset Filter Set
open scoped BigOperators Topology

namespace Breiman

private theorem even_two (n : ℕ) : Even (2*n) := ⟨n,by omega⟩
private theorem odd_two_add_one (n : ℕ) : ¬Even (2*n+1) := by
  rintro ⟨k,hk⟩
  omega

theorem bandCount_even_step (n : ℕ) :
    bandCount (2*n+1) =
      bandCount (2*n)+((cutIndex (2*n+1) : ℝ)-(cutIndex (2*n) : ℝ)) := by
  rw [bandCount_step,if_pos (even_two n)]

theorem bandCount_pair_step (n : ℕ) :
    bandCount (2*(n+1)) =
      bandCount (2*n)+((cutIndex (2*n+1) : ℝ)-(cutIndex (2*n) : ℝ)) := by
  rw [show 2*(n+1)=2*n+1+1 by omega,bandCount_step,if_neg (odd_two_add_one n),add_zero]
  exact bandCount_even_step n

noncomputable def clockError : ℝ := interceptBound+slope

theorem clockError_pos : 0 < clockError := add_pos intercept_pos slope_pos

theorem scaled_cut_even (n : ℕ) :
    |slope*(cutIndex (2*n) : ℝ)-(4 : ℝ)^n| ≤ clockError := by
  simpa only [pow_mul,show (2 : ℝ)^2=4 by norm_num,clockError] using cutIndex_error (2*n)

theorem scaled_cut_odd (n : ℕ) :
    |slope*(cutIndex (2*n+1) : ℝ)-2*(4 : ℝ)^n| ≤ clockError := by
  simpa only [pow_succ,pow_mul,show (2 : ℝ)^2=4 by norm_num, mul_comm (2 : ℝ),clockError] using
    cutIndex_error (2*n+1)

theorem evenBand_error (n : ℕ) :
    |slope*((cutIndex (2*n+1) : ℝ)-(cutIndex (2*n) : ℝ)) - (4 : ℝ)^n| ≤ 2*clockError := by
  have he := abs_le.mp (scaled_cut_even n)
  have ho := abs_le.mp (scaled_cut_odd n)
  rw [abs_le]
  exact ⟨by linarith [he.2,ho.1],by linarith [he.1,ho.2]⟩

noncomputable def countBaseError : ℝ := |slope*bandCount 0-1/3|

theorem scaled_count_even (n : ℕ) :
    |slope*bandCount (2*n)-(1/3 : ℝ)*4^n| ≤ countBaseError+2*clockError*(n : ℝ) := by
  induction n with
  | zero => simp [countBaseError]
  | succ n ih =>
    have he := abs_le.mp (evenBand_error n)
    have hn := abs_le.mp ih
    rw [bandCount_pair_step,pow_succ,Nat.cast_succ,abs_le]
    exact ⟨by linarith only [he.1,hn.1],by linarith only [he.2,hn.2]⟩

theorem scaled_count_odd (n : ℕ) :
    |slope*bandCount (2*n+1)-(4/3 : ℝ)*4^n| ≤ (countBaseError+2*clockError)+2*clockError*(n : ℝ) := by
  have he := abs_le.mp (evenBand_error n)
  have hn := abs_le.mp (scaled_count_even n)
  rw [bandCount_even_step,abs_le]
  exact ⟨by linarith only [he.1,hn.1],by linarith only [he.2,hn.2]⟩

theorem normalize_geometric {u : ℕ → ℝ} {L A B : ℝ}
    (h : ∀ n, |u n-L*4^n| ≤ A+B*(n : ℝ)) :
    Tendsto (fun n : ℕ => u n/4^n) atTop (𝓝 L) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h₀ : Tendsto (fun n : ℕ => 1/(4:ℝ)^n) atTop (𝓝 0) := by
    simpa only [pow_zero] using tendsto_pow_const_div_const_pow_of_one_lt 0 (by norm_num : (1 : ℝ)<4)
  have h₁ : Tendsto (fun n : ℕ => (n:ℝ)/(4:ℝ)^n) atTop (𝓝 0) := by
    simpa only [pow_one] using tendsto_pow_const_div_const_pow_of_one_lt 1 (by norm_num : (1 : ℝ)<4)
  have h₂ : Tendsto (fun n : ℕ => (A+B*(n:ℝ))/(4:ℝ)^n) atTop (𝓝 0) := by
    have ht := (h₀.const_mul A).add (h₁.const_mul B)
    have he : (fun n : ℕ => (A+B*(n:ℝ))/(4:ℝ)^n) =
        fun n : ℕ => A*(1/(4:ℝ)^n)+B*((n:ℝ)/(4:ℝ)^n) := by
      funext n
      ring
    rw [he]
    simpa only [mul_zero,zero_add] using ht
  apply squeeze_zero (fun n => norm_nonneg _) ?_ h₂
  intro n
  have hp : 0 < (4:ℝ)^n := by positivity
  have he : u n/(4:ℝ)^n - L = (u n-L*4^n)/(4:ℝ)^n := by
    field_simp [hp.ne']
  rw [Real.norm_eq_abs,he,abs_div,abs_of_pos hp]
  exact div_le_div_of_nonneg_right (h n) hp.le

noncomputable def fraction (n : ℕ) : ℝ :=
  (∑ k ∈ range n, positiveBatch k)/(n : ℝ)

theorem scaled_ratio (m n : ℕ) :
    ((slope*bandCount m)/(4:ℝ)^n) / ((slope*(cutIndex m : ℝ))/(4:ℝ)^n) = fraction (cutIndex m) := by
  unfold fraction bandCount
  by_cases h : cutIndex m = 0
  · simp [h]
  · have h' : (cutIndex m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h
    field_simp [slope_pos.ne',h',pow_ne_zero n (by norm_num : (4 : ℝ) ≠ 0)]

theorem fraction_even_tendsto :
    Tendsto (fun n : ℕ => fraction (cutIndex (2*n))) atTop (𝓝 (1/3 : ℝ)) := by
  have he := normalize_geometric scaled_count_even
  have hc := normalize_geometric (u := fun n => slope*(cutIndex (2*n) : ℝ)) (L := 1)
    (A := clockError) (B := 0) (fun n => by simpa only [one_mul,zero_mul,add_zero] using scaled_cut_even n)
  have hf := he.div hc one_ne_zero
  change Tendsto (fun n : ℕ => ((slope*bandCount (2*n))/(4:ℝ)^n) /
    ((slope*(cutIndex (2*n) : ℝ))/(4:ℝ)^n)) atTop _ at hf
  simpa only [scaled_ratio,div_one] using hf

theorem fraction_odd_tendsto :
    Tendsto (fun n : ℕ => fraction (cutIndex (2*n+1))) atTop (𝓝 (2/3 : ℝ)) := by
  have he := normalize_geometric scaled_count_odd
  have hc := normalize_geometric (u := fun n => slope*(cutIndex (2*n+1) : ℝ)) (L := 2)
    (A := clockError) (B := 0) (fun n => by simpa only [zero_mul,add_zero] using scaled_cut_odd n)
  have hf := he.div hc (by norm_num)
  rw [show (4/3 : ℝ)/2 = 2/3 by norm_num] at hf
  change Tendsto (fun n : ℕ => ((slope*bandCount (2*n+1))/(4:ℝ)^n) /
    ((slope*(cutIndex (2*n+1) : ℝ))/(4:ℝ)^n)) atTop _ at hf
  simpa only [scaled_ratio] using hf

theorem cuts_even_atTop : Tendsto (fun n : ℕ => cutIndex (2*n)) atTop atTop := by
  apply cutIndex_tendsto.comp
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop n] with m hm
  omega

theorem cuts_odd_atTop : Tendsto (fun n : ℕ => cutIndex (2*n+1)) atTop atTop := by
  apply cutIndex_tendsto.comp
  apply tendsto_atTop.2
  intro n
  filter_upwards [eventually_ge_atTop n] with m hm
  omega

#print axioms fraction_even_tendsto
#print axioms fraction_odd_tendsto

end Breiman
