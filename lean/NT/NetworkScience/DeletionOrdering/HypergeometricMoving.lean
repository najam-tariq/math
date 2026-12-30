import NT.NetworkScience.DeletionOrdering.HypergeometricLimit

open Filter
open scoped Topology

namespace Newman
noncomputable section
namespace SubsetSample

/-- Strictly positive density on the linear scale implies that any
fixed finite number of requested labels eventually fits. -/
lemma eventually_le_of_ratio_pos (K : ℕ→ℕ) (p : ℝ) (hp : 0<p)
    (hK : Tendsto (fun n : ℕ => (K n:ℝ)/(n:ℝ)) atTop (𝓝 p)) (r : ℕ) :
    ∀ᶠ n in atTop, r ≤ K n := by
  have hhalf : 0<p/2 := by linarith
  have hlt : ∀ᶠ n in atTop, p/2<(K n:ℝ)/(n:ℝ) :=
    (tendsto_order.1 hK).1 _ (by linarith)
  have hN : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [hlt,hN.eventually (eventually_ge_atTop ((r:ℝ)/(p/2))),eventually_ge_atTop 1]
    with n hn hnr hn₁
  have hpos : 0<(n:ℝ) := Nat.cast_pos.mpr hn₁
  have he := (div_le_iff₀ hhalf).1 hnr
  have hKn := (lt_div_iff₀ hpos).1 hn
  exact (Nat.cast_le (α := ℝ)).mp (show (r:ℝ) ≤ (K n:ℝ) by linarith only [he,hKn])

theorem normalized_desc_moving (K : ℕ→ℕ) (p : ℝ) (hp : 0<p)
    (hK : Tendsto (fun n : ℕ => (K n:ℝ)/(n:ℝ)) atTop (𝓝 p)) (r : ℕ) :
    Tendsto (fun n : ℕ => ((K n).descFactorial r:ℝ)/(n:ℝ)^r) atTop (𝓝 (p^r)) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hInv : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hsmall : Tendsto (fun n : ℕ => (r:ℝ)/(n:ℝ)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv,mul_zero] using hInv.const_mul (r:ℝ)
    have hfactor : Tendsto (fun n : ℕ => (K n:ℝ)/(n:ℝ)-(r:ℝ)/(n:ℝ)) atTop (𝓝 p) := by
      simpa only [sub_zero] using hK.sub hsmall
    rw [pow_succ]
    apply (ih.mul hfactor).congr'
    filter_upwards [eventually_le_of_ratio_pos K p hp hK r,eventually_ge_atTop 1] with n hr hn
    have hn₀ : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [Nat.descFactorial_succ,Nat.cast_mul,Nat.cast_sub hr,pow_succ]
    field_simp <;> ring

/-- A fixed finite internal-label pattern has its Bernoulli limit even
when the exact row and diagonal counts vary with the system size.
This form can be used after proving mixing-table concentration. -/
theorem patternRatio_moving (N K : ℕ→ℕ) (a b : ℕ) (p q : ℝ) (hp : 0<p) (hpq : p<q)
    (hle : ∀ᶠ n in atTop, K n ≤ N n)
    (hK : Tendsto (fun n : ℕ => (K n:ℝ)/(n:ℝ)) atTop (𝓝 p))
    (hN : Tendsto (fun n : ℕ => (N n:ℝ)/(n:ℝ)) atTop (𝓝 q)) :
    Tendsto (fun n : ℕ => patternRatio (N n) (K n) a b) atTop
      (𝓝 ((p/q)^a*(1-p/q)^b)) := by
  have hq := hp.trans hpq
  have hqp : 0<q-p := sub_pos.mpr hpq
  have hR : Tendsto (fun n : ℕ => ((N n-K n:ℕ):ℝ)/(n:ℝ)) atTop (𝓝 (q-p)) := by
    apply (hN.sub hK).congr'
    filter_upwards [hle] with n hn
    rw [Nat.cast_sub hn,sub_div]
  have hNum := (normalized_desc_moving K p hp hK a).mul
    (normalized_desc_moving (fun n => N n-K n) (q-p) hqp hR b)
  have hDen := normalized_desc_moving N q hq hN (a+b)
  have hh := hNum.div hDen (pow_ne_zero _ hq.ne')
  have hEq : p^a*(q-p)^b/q^(a+b)=(p/q)^a*(1-p/q)^b := by
    have he : (q-p)/q=1-p/q := by rw [sub_div,div_self hq.ne']
    rw [← he,div_pow,div_pow,div_mul_div_comm,pow_add]
  rw [hEq] at hh
  apply hh.congr'
  filter_upwards [hle,eventually_le_of_ratio_pos K p hp hK a,
    eventually_le_of_ratio_pos (fun n => N n-K n) (q-p) hqp hR b,eventually_ge_atTop 1]
    with n hn ha hb hn₁
  have hnz : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [patternRatio_desc hn ha hb]
  change ((((K n).descFactorial a:ℝ)/(n:ℝ)^a) *
    (((N n-K n).descFactorial b:ℝ)/(n:ℝ)^b)) /
      (((N n).descFactorial (a+b):ℝ)/(n:ℝ)^(a+b)) = _
  rw [div_mul_div_comm,← pow_add,div_div_div_cancel_right₀ (pow_ne_zero _ hnz)]

#print axioms patternRatio_moving

end SubsetSample
end
end Newman
