import NT.NetworkScience.CascadeWindows.Poisson

open Real Finset Set
open scoped BigOperators Nat

namespace Watts

theorem exp_one_large : (5/2 : ℝ) < exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (x := 1) (by norm_num) 4
  norm_num [Finset.sum_range_succ, Nat.factorial_succ] at h
  linarith

theorem cdf_twenty : cdf 20 7 < 1/64 := by
  have h := cdf_upper (z := 20) (by norm_num) 7
  have hp : (5/2 : ℝ)^10 < exp 10 := by
    have hp := pow_lt_pow_left₀ exp_one_large (by norm_num) (show (10 : ℕ) ≠ 0 by decide)
    simpa only [← exp_nat_mul, Nat.cast_ofNat,mul_one] using hp
  have hh : (2 : ℝ)^6 * exp (-20/2) < 1/64 := by
    rw [show (-20:ℝ)/2 = -10 by norm_num,exp_neg,← div_eq_mul_inv,
      div_lt_iff₀ (exp_pos 10)]
    have ht : ((2 : ℝ)^6)*64 < exp 10 := (by norm_num : (2 : ℝ)^6*64 < (5/2 : ℝ)^10).trans hp
    linarith
  exact h.trans_lt hh

theorem cdf_late : cdf 4000 999 < 1/8000 := by
  have h := cdf_upper (z := 4000) (by norm_num) 999
  have hp : (2 : ℝ)^2000 < exp 2000 := by
    have hp := pow_lt_pow_left₀ (by linarith [exp_one_large] : (2 : ℝ) < exp 1)
      (by norm_num) (show (2000 : ℕ) ≠ 0 by decide)
    simpa only [← exp_nat_mul, Nat.cast_ofNat,mul_one] using hp
  have hh : (2 : ℝ)^(999-1 : ℕ) * exp (-4000/2) < 1/8000 := by
    rw [show (-4000:ℝ)/2 = -2000 by norm_num,exp_neg,← div_eq_mul_inv,
      div_lt_iff₀ (exp_pos 2000)]
    have ht : ((2 : ℝ)^998)*8000 < exp 2000 := by
      calc
        _ < (2 : ℝ)^998*2^13 := mul_lt_mul_of_pos_left (by norm_num) (by positivity)
        _ ≤ (2 : ℝ)^2000 := by rw [← pow_add]; exact pow_le_pow_right₀ (by norm_num) (by decide)
        _ < _ := hp
    have hs : (8000 : ℝ) * (1/8000 * exp 2000) = exp 2000 := by ring
    have he : (999 - 1 : ℕ) = 998 := by decide
    rw [he]
    linarith only [ht,hs]
  exact h.trans_lt hh

theorem witness_at_half : response witnessLaw (1/2) < 1 := by
  rw [witness_response_eq]
  have h₁ := cdf_le_one (z := 1/2) (by norm_num) 7
  have h₂ := cdf_le_one (z := 1/2) (by norm_num) 999
  have h₃ := (backgroundCDF_bounds (z := 1/2) (by norm_num)).2
  norm_num [beta] at *
  linarith

theorem witness_at_two : 1 < response witnessLaw 2 := by
  rw [witness_response_eq]
  have h₁ := cdf_lower (z := 2) (k := 7) (by norm_num) (by decide)
  have h₂ := cdf_nonneg (z := 2) (by norm_num) 999
  have h₃ := (backgroundCDF_bounds (z := 2) (by norm_num)).1
  norm_num [beta] at *
  linarith

theorem witness_at_twenty : response witnessLaw 20 < 1 := by
  rw [witness_response_eq]
  have h₂ := cdf_le_one (z := 20) (by norm_num) 999
  have h₃ := (backgroundCDF_bounds (z := 20) (by norm_num)).2
  norm_num [beta] at *
  linarith [cdf_twenty]

theorem witness_at_two_hundred : 1 < response witnessLaw 200 := by
  rw [witness_response_eq]
  have h₁ := cdf_nonneg (z := 200) (by norm_num) 7
  have h₂ := cdf_lower (z := 200) (k := 999) (by norm_num) (by decide)
  have h₃ := (backgroundCDF_bounds (z := 200) (by norm_num)).1
  norm_num [beta] at *
  linarith

theorem witness_at_four_thousand : response witnessLaw 4000 < 1 := by
  rw [witness_response_eq]
  have h₁ := cdf_mono (z := 4000) (a := 7) (b := 999) (by norm_num) (by decide)
  have h₃ := (backgroundCDF_bounds (z := 4000) (by norm_num)).2
  norm_num [beta] at *
  linarith [cdf_late]

theorem root_between {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a < b)
    (h : (f a < 1 ∧ 1 < f b) ∨ (f b < 1 ∧ 1 < f a)) :
    ∃ x ∈ Set.Ioo a b, f x = 1 := by
  have hsome : 1 ∈ f '' Icc a b := by
    rcases h with ⟨ha,hb⟩ | ⟨hb,ha⟩
    · exact intermediate_value_Icc hab.le hf.continuousOn ⟨ha.le,hb.le⟩
    · exact intermediate_value_Icc' hab.le hf.continuousOn ⟨hb.le,ha.le⟩
  obtain ⟨x,⟨ha,hb⟩,he⟩ := hsome
  have hxa : x ≠ a := by
    rintro rfl
    rcases h with h | h <;> linarith [h.1,h.2]
  have hxb : x ≠ b := by
    rintro rfl
    rcases h with h | h <;> linarith [h.1,h.2]
  exact ⟨x,⟨lt_of_le_of_ne ha (Ne.symm hxa),lt_of_le_of_ne hb hxb⟩,he⟩

theorem four_transition_intervals :
    (∃ x ∈ Set.Ioo (1/2) 2, response witnessLaw x=1) ∧
    (∃ x ∈ Set.Ioo 2 20, response witnessLaw x=1) ∧
    (∃ x ∈ Set.Ioo 20 200, response witnessLaw x=1) ∧
    (∃ x ∈ Set.Ioo 200 4000, response witnessLaw x=1) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact root_between (response_continuous _) (by norm_num) (Or.inl ⟨witness_at_half,witness_at_two⟩)
  · exact root_between (response_continuous _) (by norm_num) (Or.inr ⟨witness_at_twenty,witness_at_two⟩)
  · exact root_between (response_continuous _) (by norm_num) (Or.inl ⟨witness_at_twenty,witness_at_two_hundred⟩)
  · exact root_between (response_continuous _) (by norm_num) (Or.inr ⟨witness_at_four_thousand,witness_at_two_hundred⟩)

#print axioms four_transition_intervals

end Watts
