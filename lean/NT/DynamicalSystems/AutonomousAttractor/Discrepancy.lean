import NT.DynamicalSystems.AutonomousAttractor.ResponseGraph

namespace AutonomousStrange

open Filter Set Function
open scoped BigOperators Topology NNReal

variable {X : Type*} [MetricSpace X]

noncomputable def increment (F : X→X) (ρ : ℝ) (h : X→ℝ) (x y : X) (n : ℕ) : ℝ :=
  (ρ⁻¹)^(n+1)*(h ((F^[n]) x)-h ((F^[n]) y))

noncomputable def discrepancy (F : X ≃ₜ X) (ρ : ℝ) (h : X→ℝ) (x y : X) : ℝ :=
  (responseGraph F ρ h x-responseGraph F ρ h y)+∑' n, increment F ρ h x y n

omit [MetricSpace X] in
theorem increment_geometric_bound (F : X→X) {ρ k A : ℝ}
    (hρ : 0<ρ) {h : X→ℝ} {x y : X}
    (hb : ∀ n, |h ((F^[n]) x)-h ((F^[n]) y)|≤A*k^n) (n : ℕ) :
    |increment F ρ h x y n|≤(ρ⁻¹*A)*(k/ρ)^n := by
  rw [increment,abs_mul,abs_of_pos (pow_pos (inv_pos.mpr hρ) _)]
  calc
    _ ≤ (ρ⁻¹)^(n+1)*(A*k^n) := mul_le_mul_of_nonneg_left (hb n) (pow_nonneg (inv_nonneg.mpr hρ.le) _)
    _ = _ := by rw [div_eq_mul_inv,pow_succ',mul_pow]; ring

omit [MetricSpace X] in theorem increment_summable (F : X→X) {ρ k A : ℝ}
    (hρ : 0<ρ) (hk : 0≤k) (hkr : k<ρ) {h : X→ℝ} {x y : X}
    (hb : ∀ n, |h ((F^[n]) x)-h ((F^[n]) y)|≤A*k^n) :
    Summable (increment F ρ h x y) := by
  apply Summable.of_norm_bounded
    ((summable_geometric_of_lt_one (div_nonneg hk hρ.le) ((div_lt_one hρ).mpr hkr)).mul_left _)
  intro n
  rw [Real.norm_eq_abs]
  exact increment_geometric_bound F hρ hb n

theorem normalized_difference_partial (F : X ≃ₜ X) {ρ M : ℝ} (hρ : 0<ρ) (hρ₁ : ρ<1)
    (h : X→ℝ) (hM : ∀ x, |h x|≤M) (x y : X) (n : ℕ) :
    (ρ⁻¹)^n*(responseGraph F ρ h ((F^[n]) x)-responseGraph F ρ h ((F^[n]) y))=
      (responseGraph F ρ h x-responseGraph F ρ h y)+∑ i ∈ Finset.range n, increment F ρ h x y i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',
      responseGraph_equation F hρ.le hρ₁ h hM,responseGraph_equation F hρ.le hρ₁ h hM,
      Finset.sum_range_succ,increment,← add_assoc,← ih]
    have he : (ρ⁻¹)^(n+1)*ρ=(ρ⁻¹)^n := by
      rw [pow_succ, mul_assoc,inv_mul_cancel₀ hρ.ne',mul_one]
    generalize hx : responseGraph F ρ h ((F^[n]) x)=A
    generalize hy : responseGraph F ρ h ((F^[n]) y)=B
    generalize hx' : h ((F^[n]) x)=a
    generalize hy' : h ((F^[n]) y)=b
    generalize hz : (ρ⁻¹)^(n+1)=C at *
    generalize hz' : (ρ⁻¹)^n=D at *
    linear_combination (A-B)*he

/-- The bilateral sum is the limit of normalized forward graph
differences. The entire negative-time part is the graph's initial
difference, and the positive-time sum is shown absolutely summable. -/
theorem normalized_difference_limit (F : X ≃ₜ X) {ρ M : ℝ} (hρ : 0<ρ) (hρ₁ : ρ<1)
    (h : X→ℝ) (hM : ∀ x, |h x|≤M) (x y : X)
    (hs : Summable (increment F ρ h x y)) :
    Tendsto (fun n => (ρ⁻¹)^n*(responseGraph F ρ h ((F^[n]) x)-
       responseGraph F ρ h ((F^[n]) y))) atTop (𝓝 (discrepancy F ρ h x y)) := by
  simp only [normalized_difference_partial F hρ hρ₁ h hM x y]
  exact hs.hasSum.tendsto_sum_nat.const_add _

/-- A nonzero bilateral response discrepancy obstructs Lipschitz
regularity whenever the two base trajectories approach faster than
the response contraction. -/
theorem response_not_lipschitz_of_discrepancy (F : X ≃ₜ X)
    {ρ M k A : ℝ} (hρ : 0<ρ) (hρ₁ : ρ<1) (hk : 0≤k) (hkr : k<ρ)
    (h : X→ℝ) (hM : ∀ x, |h x|≤M) {x y : X}
    (hd : ∀ n, dist ((F^[n]) x) ((F^[n]) y)≤A*k^n)
    (hs : Summable (increment F ρ h x y))
    (hnz : discrepancy F ρ h x y≠0) :
    ¬∃ L : ℝ≥0, LipschitzWith L (responseGraph F ρ h) := by
  rintro ⟨L,hL⟩
  let w := fun n => (ρ⁻¹)^n*(responseGraph F ρ h ((F^[n]) x)-responseGraph F ρ h ((F^[n]) y))
  have h0 : Tendsto w atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_abs_lt_one
      (show |k/ρ|<1 by rw [abs_of_nonneg (div_nonneg hk hρ.le)]; exact (div_lt_one hρ).mpr hkr)
    have hs' : Tendsto (fun n => ((L:ℝ)*A)*(k/ρ)^n) atTop (𝓝 0) := by
      simpa only [mul_zero] using hpow.const_mul ((L:ℝ)*A)
    apply squeeze_zero_norm' _ hs'
    filter_upwards with n
    have hb := hL.dist_le_mul ((F^[n]) x) ((F^[n]) y)
    rw [Real.dist_eq] at hb
    change |(ρ⁻¹)^n*(responseGraph F ρ h ((F^[n]) x)-
      responseGraph F ρ h ((F^[n]) y))| ≤ ((L:ℝ)*A)*(k/ρ)^n
    rw [abs_mul,abs_of_nonneg (pow_nonneg (inv_nonneg.mpr hρ.le) _)]
    calc
      _ ≤ (ρ⁻¹)^n*((L:ℝ)*dist ((F^[n]) x) ((F^[n]) y)) :=
        mul_le_mul_of_nonneg_left hb (pow_nonneg (inv_nonneg.mpr hρ.le) _)
      _ ≤ (ρ⁻¹)^n*((L:ℝ)*(A*k^n)) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hd n) L.coe_nonneg) (pow_nonneg (inv_nonneg.mpr hρ.le) _)
      _ = _ := by rw [div_eq_mul_inv,mul_pow]; ring
  exact hnz (tendsto_nhds_unique (normalized_difference_limit F hρ hρ₁ h hM x y hs) h0)

#print axioms normalized_difference_limit
#print axioms response_not_lipschitz_of_discrepancy

end AutonomousStrange
