import NT.DynamicalSystems.InformationDimension.Rates

open Set Filter
open scoped Topology BigOperators

namespace FOY
noncomputable section

open Real

def binomialMass (p : ℝ) (k m : ℕ) : ℝ :=
  (k.choose m:ℝ) * p^m * (1-p)^(k-m)

theorem binomialMass_pos {p : ℝ} (hp : 0<p) (hp' : p<1) {k m : ℕ} (hm : m≤k) :
    0<binomialMass p k m := by
  have h : 0 < (k.choose m:ℝ) := by exact_mod_cast Nat.choose_pos hm
  have hq := sub_pos.mpr hp'
  unfold binomialMass
  positivity

def logFactRem (n : ℕ) := log (n.factorial : ℝ) - n*(log n-1) - log (2*n)/2

theorem logFactRem_eq (n : ℕ) : logFactRem n=log (Stirling.stirlingSeq n) := by
  unfold logFactRem
  rw [Stirling.log_stirlingSeq_formula]
  by_cases h : n=0
  · subst n
    simp
  · have hn : (n:ℝ)≠0 := by exact_mod_cast h
    rw [log_div hn (exp_pos _).ne',log_exp]
    ring

theorem logFactRem_bounds :
    ∃ C>0, ∀ n : ℕ, 0<n → |logFactRem n|≤C := by
  let L := log (sqrt π)
  let U := log (Stirling.stirlingSeq 1)
  refine ⟨|L|+|U|+1,by positivity,?_⟩
  intro n hn
  have he := logFactRem_eq n
  have hl : L ≤ logFactRem n := by
    rw [he]
    exact log_le_log (sqrt_pos.2 pi_pos) (Stirling.sqrt_pi_le_stirlingSeq hn.ne')
  have hu : logFactRem n ≤ U := by
    rw [he]
    obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have h := Stirling.log_stirlingSeq'_antitone (Nat.zero_le m)
    exact h
  exact abs_le.mpr ⟨by linarith only [hl,neg_abs_le L,abs_nonneg U],
    by linarith only [hu,le_abs_self U,abs_nonneg L]⟩

theorem log_choose {k m : ℕ} (hm : m≤k) :
    log (k.choose m:ℝ)=log (k.factorial :ℝ)-log (m.factorial :ℝ)-log ((k-m).factorial :ℝ) := by
  have h := Nat.choose_mul_factorial_mul_factorial hm
  have h' : (k.choose m:ℝ) * (m.factorial :ℝ) * ((k-m).factorial :ℝ) = (k.factorial :ℝ) := by exact_mod_cast h
  have hp₀ : 0 < (k.choose m:ℝ) := by exact_mod_cast Nat.choose_pos hm
  have hp₁ : 0 < (m.factorial :ℝ) := by exact_mod_cast Nat.factorial_pos m
  have hp₂ : 0 < ((k-m).factorial :ℝ) := by exact_mod_cast Nat.factorial_pos (k-m)
  have he := congrArg log h'
  rw [log_mul (mul_pos hp₀ hp₁).ne' hp₂.ne',log_mul hp₀.ne' hp₁.ne'] at he
  linarith only [he]

theorem nat_ratio_compl {k m : ℕ} (hm : m≤k) (hk : 0<k) :
    1-(m:ℝ)/k=((k-m:ℕ):ℝ)/k := by
  have hk' : (k:ℝ)≠0 := by exact_mod_cast hk.ne'
  rw [Nat.cast_sub hm]
  field_simp [hk']

theorem entropy_split {p : ℝ} {k m : ℕ} (h₁ : 0 < m) (h₂ : m < k) :
    (k:ℝ)*KL p ((m:ℝ)/k) =
      (m:ℝ)*(log m-log k-log p) + ((k-m:ℕ):ℝ)*(log ((k-m:ℕ):ℝ)-log k-log (1-p)) := by
  have hk : 0<k := h₁.trans h₂
  have hm : (m:ℝ)≠0 := by exact_mod_cast h₁.ne'
  have hk' : (k:ℝ)≠0 := by exact_mod_cast hk.ne'
  have hl : 0 < k-m := Nat.sub_pos_of_lt h₂
  have hl' : ((k-m:ℕ):ℝ)≠0 := by exact_mod_cast hl.ne'
  rw [KL,nat_ratio_compl h₂.le hk,log_div hm hk',log_div hl' hk']
  field_simp [hk']

theorem log_binomial_closed {p : ℝ} (hp : 0<p) (hp' : p<1) {k m : ℕ} (h₁ : 0 < m) (h₂ : m < k) :
    log (binomialMass p k m) =
      -(k:ℝ)*KL p ((m:ℝ)/k)
      + (logFactRem k-logFactRem m-logFactRem (k-m))
      + (log (2*k:ℝ)-log (2*m:ℝ)-log (2*((k-m:ℕ):ℝ)))/2 := by
  unfold binomialMass
  have hchoose : 0 < (k.choose m:ℝ) := by exact_mod_cast Nat.choose_pos h₂.le
  rw [log_mul (mul_pos hchoose (pow_pos hp _)).ne' (pow_pos (sub_pos.mpr hp') _).ne',
    log_mul hchoose.ne' (pow_pos hp _).ne',log_pow,log_pow,log_choose h₂.le]
  have he := entropy_split (p := p) h₁ h₂
  have hl : ((k-m:ℕ):ℝ)=(k:ℝ)-m := Nat.cast_sub h₂.le
  rw [neg_mul,he]
  unfold logFactRem
  rw [hl]
  ring

theorem log_binomial_lower {p : ℝ} (hp : 0<p) (hp' : p<1) :
    ∃ C>0, ∀ {k m : ℕ}, 0 < m → m < k →
      -(k:ℝ)*KL p ((m:ℝ)/k)-log (2*k:ℝ)/2-C ≤ log (binomialMass p k m) := by
  obtain ⟨C,hC,h⟩ := logFactRem_bounds
  refine ⟨3*C,by positivity,fun {k m} hm hk => ?_⟩
  rw [log_binomial_closed hp hp' hm hk]
  have hm' : 0 < (m:ℝ) := by exact_mod_cast hm
  have hl' : 0 < ((k-m:ℕ):ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hk
  have hmK : (m:ℝ)≤(k:ℝ) := by exact_mod_cast hk.le
  have hlK : ((k-m:ℕ):ℝ)≤(k:ℝ) := by exact_mod_cast Nat.sub_le k m
  have hmk := log_le_log (show 0<2*(m:ℝ) by positivity) (mul_le_mul_of_nonneg_left hmK (by norm_num))
  have hlk := log_le_log (show 0<2*((k-m:ℕ):ℝ) by positivity) (mul_le_mul_of_nonneg_left hlK (by norm_num))
  have e₀ := (abs_le.mp (h k (hm.trans hk))).1
  have e₁ := (abs_le.mp (h m hm)).2
  have e₂ := (abs_le.mp (h (k-m) (Nat.sub_pos_of_lt hk))).2
  linarith only [hmk,hlk,e₀,e₁,e₂]

def wordSum {k : ℕ} (s : Finset (Fin k)) (a₀ a₁ : ℝ) :=
  ∑ j : Fin k, if j∈s then a₁ else a₀

theorem wordSum_eq {k : ℕ} (s : Finset (Fin k)) (a₀ a₁ : ℝ) :
    wordSum s a₀ a₁ = k*a₀+(a₁-a₀)*s.card := by
  unfold wordSum
  have h (j : Fin k) : (if j∈s then a₁ else a₀) = a₀+(if j∈s then a₁-a₀ else 0) := by
    by_cases hj : j∈s <;> simp [hj]
  simp_rw [h,Finset.sum_add_distrib]
  simp
  ring

def weight {k : ℕ} (p : ℝ) (s : Finset (Fin k)) :=
  p^s.card*(1-p)^(k-s.card)

theorem weight_binomial (p : ℝ) (k m : ℕ) :
    (∑ s∈(Finset.univ : Finset (Fin k)).powersetCard m, weight p s) = binomialMass p k m := by
  have hsum : ∀ s∈(Finset.univ : Finset (Fin k)).powersetCard m,
      weight p s=p^m*(1-p)^(k-m) := fun _ h => by
    simp [weight,(Finset.mem_powersetCard.mp h).2]
  rw [Finset.sum_congr rfl hsum,Finset.sum_const,Finset.card_powersetCard,Finset.card_univ,Fintype.card_fin]
  simp [binomialMass,nsmul_eq_mul,mul_assoc]

/-- Every word of the specified type has the same total cost; the
strict overshoot bound excludes a stop before the last symbol. -/
theorem same_stopping_level {P : Params} (hA : P.a₀≤P.a₁) {k m : ℕ} {t : ℝ}
    (hL : t ≤ (k:ℝ)*P.a₀+P.d*m) (hU : (k:ℝ)*P.a₀+P.d*m < t+P.a₀)
    {s : Finset (Fin k)} (hs : s.card=m) :
    t≤wordSum s P.a₀ P.a₁ ∧
    ∀ z : Fin k, (∑ j ∈ Finset.Iio z, if j∈s then P.a₁ else P.a₀) < t := by
  have h := wordSum_eq s P.a₀ P.a₁
  rw [hs,← Params.d] at h
  refine ⟨h.symm ▸ hL,?_⟩
  intro z
  let f (j : Fin k) := if j∈s then P.a₁ else P.a₀
  have hf (j : Fin k) : P.a₀≤f j := by unfold f; split; exact hA; exact le_rfl
  have hz : z∉Finset.Iio z := by simp
  have hsub : insert z (Finset.Iio z) ⊆ Finset.univ := Finset.subset_univ _
  have hsum := Finset.sum_le_sum_of_subset_of_nonneg hsub
    (f := f) (fun j _ _ => (P.a₀_pos.le.trans (hf j)))
  rw [Finset.sum_insert hz] at hsum
  change f z+(∑ j∈Finset.Iio z, f j)≤wordSum s P.a₀ P.a₁ at hsum
  rw [h] at hsum
  linarith only [hf z,hsum,hU]

#print axioms log_binomial_lower
#print axioms same_stopping_level
#print axioms weight_binomial

end
end FOY
