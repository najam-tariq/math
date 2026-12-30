import NT.NetworkScience.DeletionOrdering.SubsetPatterns

open Filter
open scoped Topology BigOperators

namespace Newman
noncomputable section

namespace SubsetSample

/-- Probability of a specified ordered include/exclude pattern in a
uniform sample of size K from N labels. -/
def patternRatio (N K a b : ℕ) : ℝ :=
  (Nat.choose (N-a-b) (K-a):ℝ)/Nat.choose N K

theorem patternRatio_desc {N K a b : ℕ} (hK : K ≤ N) (ha : a ≤ K) (hb : b ≤ N-K) :
    patternRatio N K a b =
      ((K.descFactorial a:ℝ)*((N-K).descFactorial b:ℝ))/(N.descFactorial (a+b):ℝ) := by
  have hab : a+b ≤ N := by omega
  have hc : K-a ≤ N-a-b := by omega
  have hcb : N-a-b-(K-a)=N-K-b := by omega
  have hcn : N-(a+b)=N-a-b := by omega
  have hn₀ : (N.choose K:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hK).ne'
  have hd₀ : (N.descFactorial (a+b):ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (fun h => (Nat.descFactorial_eq_zero_iff_lt.mp h).not_ge hab)
  unfold patternRatio
  apply (div_eq_div_iff hn₀ hd₀).2
  let F : ℝ := ((K-a).factorial:ℝ)*((N-K-b).factorial:ℝ)
  have hF : F ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hSmall : ((N-a-b).choose (K-a):ℝ)*((K-a).factorial:ℝ)*((N-K-b).factorial:ℝ) =
      ((N-a-b).factorial:ℝ) := by
    exact_mod_cast hcb ▸ Nat.choose_mul_factorial_mul_factorial hc
  have hN : ((N-a-b).factorial:ℝ)*(N.descFactorial (a+b):ℝ)=(N.factorial:ℝ) := by
    exact_mod_cast hcn ▸ Nat.factorial_mul_descFactorial hab
  have hA : ((K-a).factorial:ℝ)*(K.descFactorial a:ℝ)=(K.factorial:ℝ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial ha
  have hB : ((N-K-b).factorial:ℝ)*((N-K).descFactorial b:ℝ)=((N-K).factorial:ℝ) := by
    exact_mod_cast Nat.factorial_mul_descFactorial hb
  have hBig : (N.choose K:ℝ)*(K.factorial:ℝ)*((N-K).factorial:ℝ)=(N.factorial:ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hK
  apply mul_left_cancel₀ hF
  calc
    _ = (((N-a-b).choose (K-a):ℝ)*((K-a).factorial:ℝ)*((N-K-b).factorial:ℝ))*
        (N.descFactorial (a+b):ℝ) := by dsimp [F]; ring
    _ = (N.factorial:ℝ) := by rw [hSmall,hN]
    _ = (N.choose K:ℝ)*(((K-a).factorial:ℝ)*(K.descFactorial a:ℝ))*
        (((N-K-b).factorial:ℝ)*((N-K).descFactorial b:ℝ)) := by rw [hA,hB,hBig]
    _ = _ := by dsimp [F]; ring

theorem normalized_desc_tendsto (K : ℕ) (hK : 0<K) (r : ℕ) :
    Tendsto (fun n : ℕ => ((K*n).descFactorial r:ℝ)/(n:ℝ)^r) atTop (𝓝 ((K:ℝ)^r)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hr : Tendsto (fun n : ℕ => (K:ℝ)-(r:ℝ)/(n:ℝ)) atTop (𝓝 (K:ℝ)) := by
      have hh := (tendsto_inv_atTop_zero : Tendsto (fun x : ℝ => x⁻¹) atTop (𝓝 0)).comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
      simpa only [div_eq_mul_inv,mul_zero,sub_zero] using tendsto_const_nhds.sub (hh.const_mul (r:ℝ))
    rw [pow_succ]
    apply (ih.mul hr).congr'
    filter_upwards [eventually_ge_atTop (r+1)] with n hn
    have hnk : r ≤ K*n := (by omega : r ≤ n).trans (by simpa using Nat.mul_le_mul_right n hK)
    have hnz : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub hnk,pow_succ]
    field_simp <;> ring

/-- Fixed sets of inclusions and exclusions converge to independent
Bernoulli pattern probabilities when both the chosen and the unchosen
populations grow linearly. -/
theorem patternRatio_tendsto (N K a b : ℕ) (hk : 0<K) (hK : K<N) :
    Tendsto (fun n : ℕ => patternRatio (N*n) (K*n) a b) atTop
      (𝓝 (((K:ℝ)/N)^a*(1-(K:ℝ)/N)^b)) := by
  have hNK : 0<N-K := by omega
  have hN : 0<N := by omega
  have hnpos : (N:ℝ)>0 := Nat.cast_pos.mpr hN
  have hNum := (normalized_desc_tendsto K hk a).mul (normalized_desc_tendsto (N-K) hNK b)
  have hDen := normalized_desc_tendsto N hN (a+b)
  have hh := hNum.div hDen (pow_ne_zero _ hnpos.ne')
  have hEq : (K:ℝ)^a * ((N-K:ℕ):ℝ)^b/(N:ℝ)^(a+b) =
      ((K:ℝ)/N)^a*(1-(K:ℝ)/N)^b := by
    have he : ((N:ℝ)-(K:ℝ))/(N:ℝ)=1-(K:ℝ)/(N:ℝ) := by
      rw [sub_div,div_self hnpos.ne']
    rw [← he,Nat.cast_sub hK.le,pow_add,div_pow,div_pow,div_mul_div_comm]
  rw [hEq] at hh
  apply hh.congr'
  filter_upwards [eventually_ge_atTop (a+b+1)] with n hn
  have han : a ≤ K*n := (by omega : a ≤ n).trans (by simpa using Nat.mul_le_mul_right n hk)
  have hbn : b ≤ (N-K)*n := (by omega : b ≤ n).trans (by simpa using Nat.mul_le_mul_right n hNK)
  have hkn : K*n ≤ N*n := Nat.mul_le_mul_right n hK.le
  have he : N*n-K*n=(N-K)*n := (Nat.sub_mul N K n).symm
  have hnz : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [patternRatio_desc hkn han (he.symm ▸ hbn),he]
  change ((((K*n).descFactorial a:ℝ)/(n:ℝ)^a) *
    ((((N-K)*n).descFactorial b:ℝ)/(n:ℝ)^b)) /
      (((N*n).descFactorial (a+b):ℝ)/(n:ℝ)^(a+b)) = _
  rw [div_mul_div_comm,← pow_add,
    div_div_div_cancel_right₀ (pow_ne_zero _ hnz)]

#print axioms patternRatio_desc
#print axioms patternRatio_tendsto

end SubsetSample
end
end Newman
