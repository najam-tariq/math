import Witness.LanfordTightRealSlope

namespace FeigenbaumTangency
open Set Filter
open scoped Topology
noncomputable section

/-- A comparison of finite real orbit segments in the old supremum
norm. The compared maps only need to remain self-maps of the old
interval; closeness supplies their scale guards. -/
theorem lanford_real_weak_shadowing
    {N : ℕ} {p : ℕ→WienerCoeffs} {F : ℕ→ℝ→ℝ} {δ : ℝ} (hδ : 0≤δ)
    (hp : ∀ n≤N, p n∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hP : ∀ n<N, lanfordWeightedReturn (p n)=p (n+1))
    (hF : ∀ n<N, MapsTo (F n) (Icc (-1:ℝ) 1) (Icc (-1:ℝ) 1))
    (hStep : ∀ n<N, EqOn (F (n+1)) (normalizedRealReturn (F n)) (Icc (-1:ℝ) 1))
    (hNear : ∀ x∈Icc (-1:ℝ) 1, |F 0 x-lanfordRealCoeffMap (p 0) x|≤δ)
    (hWindow : (21:ℝ)^N*δ≤(1:ℝ)/1000) :
    ∀ n≤N, ∀ x∈Icc (-1:ℝ) 1, |F n x-lanfordRealCoeffMap (p n) x|≤(21:ℝ)^n*δ := by
  intro n
  induction n with
  | zero =>
    intro _ x hx
    simpa only [pow_zero,one_mul] using hNear x hx
  | succ n ih =>
    intro hn x hx
    have hn' := Nat.lt_of_succ_le hn
    have hMid : (21:ℝ)^n*δ≤(1:ℝ)/1000 :=
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤21) hn'.le) hδ).trans hWindow
    let G := lanfordRealCoeffMap (p n)
    have hw : |F n 1-G 1|≤(21:ℝ)^n*δ := ih hn'.le 1 (by norm_num)
    have hFG : |F n 1|≤|F n 1-G 1|+|G 1| := by
      simpa only [sub_zero] using abs_sub_le (F n 1) (G 1) 0
    have hGF : |G 1|≤|F n 1-G 1|+|F n 1| := by
      simpa only [sub_zero,abs_sub_comm (G 1) (F n 1)] using abs_sub_le (G 1) (F n 1) 0
    have hD := lanfordUnweight_domain_of_weighted_dist (hp n hn'.le)
    have hScale : |G 1|=lanfordWienerScale (lanfordUnweight (p n)) := by
      change |lanfordRealCoeffMap (p n) 1|=_
      rw [lanfordRealCoeffMap_endpoint,lanfordWienerScale,lanfordUnweight_zero,
        show 1-(p n) 0/10=-((p n) 0/10-1) by ring,abs_neg]
      apply abs_of_nonneg
      have hh := hD.scale_interval.1
      change (399:ℝ)/1000≤lanfordUnweight (p n) 0-1 at hh
      rw [lanfordUnweight_zero] at hh
      linarith only [hh]
    have hA := hD.scale_interval
    rw [←hScale] at hA
    have hL : (39:ℝ)/100≤|F n 1| := by linarith only [hA.1,hGF,hw,hMid]
    have hU : |F n 1|≤(41:ℝ)/100 := by linarith only [hA.2,hFG,hw,hMid]
    have hNext : lanfordWeightedReturn (p n)∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) := by
      rw [hP n hn']
      exact hp (n+1) hn
    have h := lanford_real_weak_comparison_of_ball (hp n hn'.le) hNext (hF n hn') hL hU
      (ih hn'.le) hx
    have hRef := lanfordWeightedReturn_real_intertwines hD (abs_le.mpr hx)
    rw [←hStep n hn' hx,←hRef,hP n hn'] at h
    rw [pow_succ,mul_comm ((21:ℝ)^n),mul_assoc]
    exact h

/-- The one-step factor is compatible with a quadratic input error at
the inverse expanding scale: the amplified error still tends to zero. -/
theorem lanford_quadratic_shadowing_rate {l C : ℝ} (h : 21<l^2) :
    Tendsto (fun n : ℕ => C*(21/l^2)^n) atTop (𝓝 0) := by
  have h0 : 0<(l^2) := (by norm_num : (0:ℝ)<21).trans h
  have hc : |21/l^2|<1 := by
    rw [abs_of_nonneg (by positivity)]
    exact (div_lt_one h0).2 h
  simpa only [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hc).const_mul C

#print axioms lanford_real_weak_shadowing
#print axioms lanford_quadratic_shadowing_rate

end
end FeigenbaumTangency
