import NT.DynamicalSystems.InformationDimension.ObservedWindow

open Set Filter Asymptotics
open scoped Topology

namespace FOY
noncomputable section
open Real

theorem rounded_entropy_replace (P : Params) (hd : 0≤P.d) :
    ∀ᶠ r in atTop,
      (kCount P r:ℝ)*KL P.p (roundedQ P r) ≤
        r^4*(KL P.p (roundedQ P r)/P.a (roundedQ P r))+1 := by
  have hp : P.p∈Ioo (0:ℝ) 1 := ⟨P.p_pos,P.p_lt_one⟩
  have hQ := (roundedQ_punctured P hd).mono_right nhdsWithin_le_nhds
  have hdKL := (KL_smoothOn (n := 0) P.p).continuousOn.continuousAt (Ioo_mem_nhds hp.1 hp.2)
  have hKL := hdKL.tendsto.comp hQ
  rw [KL_zero] at hKL
  have hReq := hQ (Ioo_mem_nhds hp.1 hp.2)
  have hSmall := hKL.abs.eventually_lt_const (by norm_num : |(0:ℝ)|<1)
  filter_upwards [hReq,hSmall,rounded_cost_bounds P] with r hReq hSmall hCost
  let q := roundedQ P r
  let k : ℝ := kCount P r
  have ha : P.a₀≤P.a q := by unfold Params.a; linarith only [mul_nonneg hd hReq.1.le]
  have hpos := P.a₀_pos.trans_le ha
  have hEq : k*KL P.p q=r^4*(KL P.p q/P.a q)+(k*P.a q-r^4)*(KL P.p q/P.a q) := by
    field_simp [hpos.ne']
    ring
  have hw : |(k*P.a q-r^4)*(KL P.p q/P.a q)|≤1 := by
    rw [abs_mul,abs_of_nonneg (sub_nonneg.mpr hCost.2.2.1),abs_div,abs_of_pos hpos]
    have hh : |KL P.p q|/P.a q ≤ 1/P.a₀ := by
      exact (div_le_div_of_nonneg_right hSmall.le hpos.le).trans
        (div_le_div_of_nonneg_left (by norm_num) P.a₀_pos ha)
    calc
      _ ≤ P.a₀*(1/P.a₀) :=
        mul_le_mul (by linarith only [hCost.2.2.2]) hh (div_nonneg (abs_nonneg _) hpos.le) P.a₀_pos.le
      _ = _ := by field_simp [P.a₀_pos.ne']
  change k*KL P.p q≤_
  linarith only [hEq,(abs_le.mp hw).2]

theorem rounded_log_count (P : Params) (hd : 0≤P.d) :
    ∀ᶠ r in atTop, log (2*(kCount P r:ℝ)) ≤
      4*log r+log (2*(1/P.a₀+1)) := by
  have hQL := (roundedQ_punctured P hd).mono_right nhdsWithin_le_nhds
  have hReq := hQL (Ioo_mem_nhds P.p_pos P.p_lt_one)
  filter_upwards [hReq,rounded_cost_bounds P,eventually_ge_atTop (1:ℝ)] with r hq hc hr
  have hk : 0 < (kCount P r:ℝ) := by exact_mod_cast hc.1.trans hc.2.1
  have ha : P.a₀≤P.a (roundedQ P r) := by
    unfold Params.a
    linarith only [mul_nonneg hd hq.1.le]
  have hK := (mul_le_mul_of_nonneg_left ha hk.le).trans hc.2.2.2.le
  have hR : 1≤r^4 := one_le_pow₀ hr
  have hUpper : (kCount P r:ℝ)≤(1/P.a₀+1)*r^4 := by
    have h := mul_le_mul_of_nonneg_left hR P.a₀_pos.le
    have h' := (le_div_iff₀ P.a₀_pos).mpr hK
    apply h'.trans
    rw [show (1/P.a₀+1)*r^4=((1+P.a₀)*r^4)/P.a₀ by field_simp [P.a₀_pos.ne']]
    apply div_le_div_of_nonneg_right _ P.a₀_pos.le
    nlinarith only [h]
  have hc : 0< (2:ℝ)*(1/P.a₀+1) := by positivity [P.a₀_pos]
  have hr₀ : 0<r := by linarith
  calc
    _ ≤ log (2*((1/P.a₀+1)*r^4)) :=
      log_le_log (by positivity) (mul_le_mul_of_nonneg_left hUpper (by norm_num))
    _ = _ := by rw [← mul_assoc,log_mul hc.ne' (pow_ne_zero _ hr₀.ne'),log_pow]; ring

namespace Observed

variable {P : Params} (M : Observed P)

/-- Under the three stated moment and rare-bin premises for the
observed law, both parts of the published-window failure follow:
every point of the bin is in the wider standardized window, and
its observed mass exceeds the matched Gaussian by an exponential
factor in the fourth root of the information scale. -/
theorem relative_window_failure_of_observed (hd : 0≤P.d) (hK : P.K≠0) (hΓ : P.cubic≠0) :
    ∃ c W : ℝ, 0<c ∧ ∀ᶠ r in atTop,
      (∀ y∈M.bin r, (y-M.mean r)^2/M.var r≤W*r^2) ∧
      exp (c*r) ≤ M.mass r / normalMass (M.mean r) (M.var r) (M.lower r) (M.upper r) := by
  obtain ⟨Cw,W,hCw⟩ := M.gauss_window_controls hd hK
  obtain ⟨Cb,hCb,hb⟩ := log_binomial_lower P.p_pos P.p_lt_one
  let B := M.loErr+M.hiErr
  have hB : 0<B := add_pos_of_nonneg_of_pos M.loErr_nonneg M.hiErr_pos
  let L := log (2*(1/P.a₀+1))/2+Cb+log 2+1+log B+Cw
  let c := |P.cubic|/4
  have hc : 0<c := div_pos (abs_pos.mpr hΓ) (by norm_num)
  have hLog : ∀ᶠ r : ℝ in atTop, L+2*log r≤c*r := by
    have hT : Tendsto (fun r : ℝ => (L+2*log r)/r) atTop (𝓝 0) := by
      have h₀ : Tendsto (fun r : ℝ => L/r) atTop (𝓝 0) := by
        simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero : Tendsto (fun r : ℝ=>r⁻¹) _ _).const_mul L
      have h₁ := (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).const_mul (2:ℝ)
      simpa [add_div,mul_div_assoc] using h₀.add h₁
    filter_upwards [hT.eventually_lt_const hc,eventually_gt_atTop (0:ℝ)] with r h hr
    exact ((div_lt_iff₀ hr).mp h).le
  refine ⟨c,W,hc,?_⟩
  filter_upwards [hCw,rounded_cost_bounds P,M.bin_lower,
    rounded_entropy_replace P hd,rounded_log_count P hd,rounded_window_gap P hd hK hΓ,hLog]
    with r hw hCount hP hEnt hCountLog hGap hLog
  let G := normalMass (M.mean r) (M.var r) (M.lower r) (M.upper r)
  have hLen : M.upper r-M.lower r=B := by unfold upper lower; dsimp [B]; ring
  have hEnds : M.lower r<M.upper r := by linarith only [hLen,hB]
  have hG : 0<G := normalMass_pos (by linarith only [hw.1]) hEnds
  let gaussRate := (P.drift (roundedQ P r)-P.h)^2/(2*P.varianceRate)
  have hGu : G≤B*exp (Cw-r^4*gaussRate) := by
    have h := normalMass_upper hw.1 hEnds.le (fun y hy => (hw.2 y hy).1)
    rw [hLen,neg_sub] at h
    exact h
  have hGlog : log G≤log B+Cw-r^4*gaussRate := by
    have hh := log_le_log hG hGu
    rw [log_mul hB.ne' (exp_pos _).ne',log_exp] at hh
    linarith only [hh]
  have hBinomial := binomialMass_pos P.p_pos P.p_lt_one hCount.2.1.le
  change binomialMass P.p (kCount P r) (mCount P r)/2 ≤ M.mass r at hP
  have hM : 0<M.mass r := (div_pos hBinomial (by norm_num)).trans_le hP
  have hMlog := log_le_log (div_pos hBinomial (by norm_num : 0 < (2:ℝ))) hP
  rw [log_div hBinomial.ne' (by norm_num : (2:ℝ)≠0)] at hMlog
  have hWlog := hb hCount.1 hCount.2.1
  change -(kCount P r:ℝ)*KL P.p (roundedQ P r)-log (2*(kCount P r:ℝ))/2-Cb ≤
    log (binomialMass P.p (kCount P r) (mCount P r)) at hWlog
  have hR : r^4*(gaussRate-KL P.p (roundedQ P r)/P.a (roundedQ P r))≥2*c*r := by
    change r^4*comparisonRate P (roundedQ P r) ≤ -(|P.cubic|/2)*r at hGap
    unfold comparisonRate at hGap
    dsimp [gaussRate,c]
    nlinarith only [hGap]
  refine ⟨fun y hy => (hw.2 y hy).2,?_⟩
  apply (le_log_iff_exp_le (div_pos hM hG)).mp
  change c*r≤log (M.mass r/G)
  rw [log_div hM.ne' hG.ne']
  dsimp [L] at hLog
  nlinarith only [hGlog,hMlog,hWlog,hEnt,hCountLog,hR,hLog]

#print axioms relative_window_failure_of_observed

end Observed
end
end FOY
