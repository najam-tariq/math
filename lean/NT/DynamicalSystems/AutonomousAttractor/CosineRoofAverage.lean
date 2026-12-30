import NT.DynamicalSystems.AutonomousAttractor.ClockRoofExpansion
import Mathlib.Analysis.Normed.Group.Tannery

namespace AutonomousStrange

open Filter
open scoped Topology BigOperators
noncomputable section

theorem clockCharacter_ne_one_of_irrational {x : ℝ} (hx : Irrational x) :
    clockCharacter x≠1 := by
  intro he
  have hc : AddCircle.toCircle (x:UnitAddCircle)=AddCircle.toCircle (0:UnitAddCircle) := by
    rw [AddCircle.toCircle_zero,AddCircle.toCircle_apply_mk,div_one]
    apply Subtype.ext
    change Complex.exp ((↑(2*Real.pi*x):ℂ)*Complex.I)=1
    rw [mul_comm]
    exact he
  have hz := (AddCircle.injective_toCircle (one_ne_zero : (1:ℝ)≠0)) hc
  obtain ⟨n,hn⟩ := (AddCircle.coe_eq_zero_iff (p := (1:ℝ))).mp hz
  exact hx.ne_int n (by simpa only [zsmul_eq_mul,mul_one] using hn.symm)

theorem orbitCosine_bound_of_irrational {β : ℝ} (hβ : Irrational β)
    {q : ℕ} (hq : 0<q) (x : ℝ) (N : ℕ) :
    |orbitCosine β q N x|≤2/‖clockCharacter ((q:ℝ)*β)-1‖ := by
  let z := clockCharacter ((q:ℝ)*β)
  let S := ∑ l ∈ Finset.range N, z^l
  have hz : z≠1 := clockCharacter_ne_one_of_irrational
    ((irrational_natCast_mul_iff).2 ⟨hq.ne',hβ⟩)
  have hDen : 0<‖z-1‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
  have hsum : S*(z-1)=z^N-1 := geom_sum_mul z N
  have hn := congrArg norm hsum
  rw [norm_mul] at hn
  have hNumer : ‖z^N-1‖≤2 := calc
    _ ≤ ‖z^N‖+‖(1:ℂ)‖ := norm_sub_le _ _
    _ = _ := by simp [norm_pow,z,clockCharacter_norm]; norm_num
  have hSum : ‖S‖≤2/‖z-1‖ := (le_div_iff₀ hDen).mpr (hn.trans_le hNumer)
  rw [orbitCosine_complex]
  refine (Complex.abs_re_le_norm _).trans ?_
  change ‖clockCharacter ((q:ℝ)*x)*S‖≤2/‖z-1‖
  rw [norm_mul,clockCharacter_norm,one_mul]
  exact hSum

theorem orbitCosine_average_zero {β : ℝ} (hβ : Irrational β)
    {q : ℕ} (hq : 0<q) (x : ℝ) :
    Tendsto (fun N : ℕ => orbitCosine β q N x/(N:ℝ)) atTop (𝓝 0) := by
  let A := (2:ℝ)/‖clockCharacter ((q:ℝ)*β)-1‖
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (tendsto_const_div_atTop_nhds_zero_nat (-A)) (tendsto_const_div_atTop_nhds_zero_nat A)
  · exact Eventually.of_forall fun N => div_le_div_of_nonneg_right
      (abs_le.mp (orbitCosine_bound_of_irrational hβ hq x N)).1 (Nat.cast_nonneg _)
  · exact Eventually.of_forall fun N => div_le_div_of_nonneg_right
      (abs_le.mp (orbitCosine_bound_of_irrational hβ hq x N)).2 (Nat.cast_nonneg _)

/-- Every clock phase has asymptotic mean roof one for the actual cosine
roof. This is an all-return limit and does not require a typical phase. -/
theorem roofSum_average_one {q : ℕ→ℕ} (hq : StrictMono q)
    (hPos : ∀ i, 0<q i) {β : ℝ} (hβ : Irrational β) (c x : ℝ) :
    Tendsto (fun N : ℕ => roofSum q β c N x/(N:ℝ)) atTop (𝓝 1) := by
  let F (N i : ℕ) := clockWeight q i * (orbitCosine β (q i) N x/(N:ℝ))
  have hF (i : ℕ) : Tendsto (fun N : ℕ => F N i) atTop (𝓝 (0:ℝ)) := by
    simpa only [F,mul_zero] using (orbitCosine_average_zero hβ (hPos i) x).const_mul (clockWeight q i)
  have hDom : ∀ᶠ N : ℕ in atTop, ∀ i, ‖F N i‖≤clockWeight q i := by
    filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN i
    have hp : (0:ℝ)<(N:ℝ) := by exact_mod_cast hN
    change ‖clockWeight q i * (orbitCosine β (q i) N x/(N:ℝ))‖≤clockWeight q i
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (weight_pos q i),abs_div,abs_of_pos hp]
    exact mul_le_of_le_one_right (weight_pos q i).le
      ((div_le_one₀ hp).mpr (orbitCosine_abs_le β x (q i) N))
  have hSum : Tendsto (fun N : ℕ => ∑' i, F N i) atTop (𝓝 (0:ℝ)) := by
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence (weight_summable hq) hF hDom
  have hFinal := (hSum.const_mul c).const_add (1:ℝ)
  rw [mul_zero,add_zero] at hFinal
  apply hFinal.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with N hN
  have hn : (N:ℝ)≠0 := by exact_mod_cast hN.ne'
  rw [roofSum_eq hq,add_div,div_self hn, mul_div_assoc]
  congr 2
  simp only [F,← mul_div_assoc,tsum_div_const]

#print axioms roofSum_average_one

end
end AutonomousStrange
