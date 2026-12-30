import Witness.LanfordScalarLinearizingCoordinate
import Mathlib.Topology.UniformSpace.UniformApproximation

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology NNReal
noncomputable section

/-- The quantitative inverse distortion keeps the limiting phase continuous
and strictly increasing throughout the full closed inverse interval. -/
theorem inverse_phase_continuous_strictMono
    {f b κ : ℝ → ℝ} {r lam C : ℝ} (hr : 0 < r) (hLam : (7:ℝ)/2 ≤ lam)
    (hC : 0 ≤ C)
    (hD : ∀ x y : ℝ, |x| ≤ r → |y| ≤ r →
      |f x-f y-lam*(x-y)| ≤ (1:ℝ)/100*|x-y|)
    (hInv : ∀ x : ℝ, |x| ≤ r → f (b x)=x ∧ |b x| ≤ (lam-1/100)⁻¹*|x|)
    (hErr : ∀ x : ℝ, |x| ≤ r → ∀ n : ℕ,
      |lam^n*(b^[n]) x-κ x| ≤ C*x^2*(lam*((lam-1/100)⁻¹)^2)^n) :
    ContinuousOn b (Icc (-r) r) ∧ ContinuousOn κ (Icc (-r) r) ∧
      StrictMonoOn κ (Icc (-r) r) := by
  let A := lam-1/100
  let B := lam+1/100
  let ρ := lam*(A⁻¹)^2
  have hA₁ : 1 < A := by dsimp [A]; linarith only [hLam]
  have hA : 0 < A := zero_lt_one.trans hA₁
  have hB : 0 < B := by dsimp [B]; linarith only [hLam]
  have hlam : 0 < lam := by linarith only [hLam]
  have hρ₁ : ρ < lam/B := by
    dsimp only [ρ]
    rw [inv_pow,←div_eq_mul_inv,div_lt_div_iff₀ (sq_pos_of_pos hA) hB]
    apply mul_lt_mul_of_pos_left _ hlam
    dsimp [A,B]
    nlinarith only [hLam,sq_nonneg (lam-7/2)]
  have hρ₀ : 0 ≤ ρ := mul_nonneg hlam.le (sq_nonneg _)
  have hρ : ρ < 1 := hρ₁.trans ((div_lt_one hB).2 (by dsimp [B]; linarith))
  have hbMap : MapsTo b (Icc (-r) r) (Icc (-r) r) := by
    intro x hx
    apply abs_le.mp
    exact ((hInv x (abs_le.mpr hx)).2.trans
      (mul_le_of_le_one_left (abs_nonneg x) ((inv_lt_one₀ hA).2 hA₁).le)).trans (abs_le.mpr hx)
  have hPair (x y : ℝ) (hx : x ∈ Icc (-r) r) (hy : y ∈ Icc (-r) r) (hxy : x ≤ y) :
      b x ≤ b y ∧ A*(b y-b x) ≤ y-x ∧ y-x ≤ B*(b y-b x) := by
    have hh := hD (b y) (b x) (abs_le.mpr (hbMap hy)) (abs_le.mpr (hbMap hx))
    rw [(hInv y (abs_le.mpr hy)).1,(hInv x (abs_le.mpr hx)).1] at hh
    have hM : b x ≤ b y := by
      by_contra! hh'
      rw [abs_of_neg (sub_neg.mpr hh')] at hh
      have h := (abs_le.mp hh).2
      have hprod := mul_neg_of_pos_of_neg hA (sub_neg.mpr hh')
      dsimp [A] at hprod
      linarith only [h,hprod,hxy]
    rw [abs_of_nonneg (sub_nonneg.mpr hM)] at hh
    have ⟨hl,hu⟩ := abs_le.mp hh
    exact ⟨hM,by dsimp [A]; linarith only [hl],by dsimp [B]; linarith only [hu]⟩
  let L : ℝ≥0 := ⟨A⁻¹,inv_nonneg.mpr hA.le⟩
  have hbL : LipschitzOnWith L b (Icc (-r) r) := by
    rw [lipschitzOnWith_iff_norm_sub_le]
    have haux (x y : ℝ) (hx : x ∈ Icc (-r) r) (hy : y ∈ Icc (-r) r) (hxy : x ≤ y) :
        |b y-b x| ≤ A⁻¹*|y-x| := by
      obtain ⟨hb,hl,_⟩ := hPair x y hx hy hxy
      rw [abs_of_nonneg (sub_nonneg.mpr hb),abs_of_nonneg (sub_nonneg.mpr hxy),←div_eq_inv_mul]
      exact (le_div_iff₀ hA).2 (by simpa only [mul_comm] using hl)
    intro x hx y hy
    simp only [Real.norm_eq_abs, L, NNReal.coe_mk]
    rcases le_total x y with h | h
    · rw [abs_sub_comm (b x),abs_sub_comm x]
      exact haux x y hx hy h
    · exact haux y x hy hx h
  have hbC := hbL.continuousOn
  have hErrR (x : ℝ) (hx : x ∈ Icc (-r) r) (n : ℕ) :
      |lam^n*(b^[n]) x-κ x| ≤ (C*r^2)*ρ^n := by
    refine (hErr x (abs_le.mpr hx) n).trans ?_
    have hs := pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) 2
    rw [sq_abs] at hs
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs hC) (pow_nonneg hρ₀ _)
  have hR : Tendsto (fun n : ℕ => C*r^2*ρ^n) atTop (𝓝 0) := by
    have h := tendsto_pow_atTop_nhds_zero_of_abs_lt_one (show |ρ| < 1 by rwa [abs_of_nonneg hρ₀])
    simpa only [mul_zero] using h.const_mul (C*r^2)
  have hUni : TendstoUniformlyOn (fun (n : ℕ) (x : ℝ) => lam^n*(b^[n]) x) κ atTop (Icc (-r) r) := by
    refine Metric.tendstoUniformlyOn_iff.mpr (fun ε hε => ?_)
    filter_upwards [hR.eventually (gt_mem_nhds hε)] with n hn x hx
    rw [Real.dist_eq,abs_sub_comm]
    exact (hErrR x hx n).trans_lt hn
  refine ⟨hbC,hUni.continuousOn (Filter.Eventually.of_forall
    (fun n => (hbC.iterate hbMap n).const_mul (lam^n))).frequently,?_⟩
  intro x hx y hy hxy
  let l := lam/B
  have hl : 0 < l := div_pos hlam hB
  have hK (n : ℕ) : (b^[n]) x ≤ (b^[n]) y ∧
      (B⁻¹)^n*(y-x) ≤ (b^[n]) y-(b^[n]) x := by
    induction n with
    | zero => exact ⟨hxy.le,by simp⟩
    | succ n ih =>
      have ⟨hl',_,hr'⟩ := hPair _ _ (hbMap.iterate n hx) (hbMap.iterate n hy) ih.1
      simp only [iterate_succ_apply']
      refine ⟨hl',?_⟩
      have ht : (b^[n]) y-(b^[n]) x ≤ B*((b ((b^[n]) y))-(b ((b^[n]) x))) := hr'
      rw [pow_succ]
      rw [mul_comm ((B⁻¹)^n) (B⁻¹),mul_assoc,←div_eq_inv_mul,div_le_iff₀ hB]
      exact (ih.2.trans ht).trans_eq (mul_comm _ _)
  have hScale (n : ℕ) : l^n*(y-x) ≤ lam^n*(b^[n]) y-lam^n*(b^[n]) x := by
    have hh := mul_le_mul_of_nonneg_left (hK n).2 (pow_nonneg hlam.le n)
    simpa only [l,div_eq_mul_inv,mul_pow,mul_assoc,mul_sub] using hh
  by_contra! hnκ
  have hBound (n : ℕ) : l^n*(y-x) ≤ (2*C*r^2)*ρ^n := by
    have hX := (abs_le.mp (hErrR x hx n)).1
    have hY := (abs_le.mp (hErrR y hy n)).2
    linarith only [hScale n,hX,hY,hnκ]
  have hRatio : |ρ/l| < 1 := by
    rw [abs_of_nonneg (div_nonneg hρ₀ hl.le)]
    exact (div_lt_one hl).2 hρ₁
  have hS : Tendsto (fun n : ℕ => (2*C*r^2)*(ρ/l)^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hRatio).const_mul (2*C*r^2)
  obtain ⟨n,hn⟩ := (hS.eventually (gt_mem_nhds (sub_pos.mpr hxy))).exists
  have hh := hBound n
  have hLower : y-x ≤ (2*C*r^2)*(ρ/l)^n := by
    rw [div_pow,←mul_div_assoc,le_div_iff₀ (pow_pos hl _),mul_comm (y-x)]
    exact hh
  exact (not_le_of_gt hn) hLower

#print axioms inverse_phase_continuous_strictMono

end
end FeigenbaumTangency
