import NT.DynamicalSystems.AutonomousAttractor.ClockRoofExpansion

namespace AutonomousStrange

open Set Filter
open scoped BigOperators Topology ENNReal
noncomputable section

theorem cosineRoof_smooth {q : ℕ→ℕ} (hq : StrictMono q) (c : ℝ) :
    ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (cosineRoof q c) := by
  unfold cosineRoof
  apply ContDiff.add contDiff_const
  apply ContDiff.mul contDiff_const
  let a (i : ℕ) := 2*Real.pi*(q i:ℝ)
  simp_rw [← mul_assoc]
  change ContDiff ℝ (↑(⊤ : ℕ∞) : WithTop ℕ∞) (fun x => ∑' i, clockWeight q i*Real.cos (a i*x))
  refine contDiff_tsum (𝕜 := ℝ) (f := fun i (x : ℝ) => clockWeight q i*Real.cos (a i*x))
    (v := fun k i => clockWeight q i*(a i)^k) ?_ ?_ ?_
  · intro i
    exact contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))
  · intro k _
    have h := ((Real.summable_pow_mul_exp_neg_nat_mul k
      (r:=1) (by norm_num)).comp_injective hq.injective).mul_left ((2*Real.pi)^k)
    apply h.congr
    intro i
    unfold clockWeight a
    simp only [Function.comp_apply,neg_one_mul,mul_pow]
    ring
  · intro k i x _
    rw [norm_iteratedFDeriv_eq_norm_iteratedDeriv,iteratedDeriv_const_mul_field,
      iteratedDeriv_comp_const_mul (@Real.contDiff_cos k) (a i)]
    have ha : 0≤a i := by unfold a; positivity
    simp only [Real.norm_eq_abs,abs_mul,abs_of_pos (weight_pos q i),
      abs_of_nonneg (pow_nonneg ha k)]
    simpa only [mul_assoc] using
      (mul_le_of_le_one_right (mul_nonneg (weight_pos q i).le (pow_nonneg ha k))
        (Real.abs_iteratedDeriv_cos_le_one k (a i*x)))

theorem cosineRoof_abs_sub_one {q : ℕ→ℕ} (hq : StrictMono q) (c x : ℝ) :
    |cosineRoof q c x-1|≤|c| * ∑' i, clockWeight q i := by
  let f (i : ℕ) := clockWeight q i*Real.cos (2*Real.pi*((q i:ℝ)*x))
  have h (i : ℕ) : ‖f i‖≤clockWeight q i := by
    simp only [f,Real.norm_eq_abs,abs_mul,abs_of_pos (weight_pos q i)]
    exact mul_le_of_le_one_right (weight_pos q i).le (Real.abs_cos_le_one _)
  have hs := Summable.of_nonneg_of_le (fun i => norm_nonneg (f i)) h (weight_summable hq)
  change |1+c*∑' i, f i - 1| ≤ _
  rw [add_sub_cancel_left,abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg c)
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum h (weight_summable hq))

theorem cosineRoof_bounded_positive {q : ℕ→ℕ} (hq : StrictMono q) :
    ∃ c₀>0, ∀ c, |c|≤c₀ → ∀ x, cosineRoof q c x∈Icc (1/2) (3/2) := by
  let C := ∑' i, clockWeight q i
  have hC : 0≤C := tsum_nonneg fun i => (weight_pos q i).le
  have hpos : 0<1+C := by linarith
  let c₀ := (2*(1+C))⁻¹
  refine ⟨c₀,inv_pos.mpr (mul_pos (by norm_num) hpos),?_⟩
  intro c hc x
  have hbound : |c| * C≤1/2 := by
    calc
      _ ≤ |c| * (1+C) := mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
      _ ≤ c₀*(1+C) := mul_le_mul_of_nonneg_right hc hpos.le
      _ = _ := by unfold c₀; field_simp [hpos.ne']
  have h := (cosineRoof_abs_sub_one hq c x).trans hbound
  have he := abs_le.mp h
  exact ⟨by linarith only [he.1],by linarith only [he.2]⟩

#print axioms cosineRoof_smooth
#print axioms cosineRoof_bounded_positive

end
end AutonomousStrange
