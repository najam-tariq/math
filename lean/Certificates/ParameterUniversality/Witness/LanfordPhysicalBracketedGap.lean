import Witness.LanfordBracketedGap
import Witness.LanfordActualPhysicalCenters

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

/-- A single Appendix A shape has genuine negative bracketed centers
with the square-root adjacent-gap ratio. The sequence is not selected
by the first-new rule. -/
theorem exists_lanford_physical_bracketed_gap :
    ∃ lam : ℝ, (4669201609101:ℝ)/10^12 ≤ lam ∧ lam ≤ (4669201609105:ℝ)/10^12 ∧
      ∀ᶠ eps in 𝓝[>] (0:ℝ), ∃ pStar∈Ioo (0:ℝ) 1, ∃ f critical cutoff,
        AppendixAShape f critical cutoff ∧ ∃ τ B : ℕ → ℝ,
          Tendsto τ atTop (𝓝 0) ∧ (∀ n, B n=physicalParameter pStar eps (τ n)) ∧
          Tendsto B atTop (𝓝 pStar) ∧
          (∀ᶠ n in atTop, B n∈Ioo (0:ℝ) pStar ∧ B n<B (n+1) ∧
            minimalPeriod (fun x => B n*f x) critical=2^(n+33)) ∧
          Tendsto (gapRatio B) atTop (𝓝 (Real.sqrt lam)) := by
  classical
  obtain ⟨p,hp,hNewton,F,a,ψ,W,U,q,B,g,v,b,P,Φ,hLo,hHi,hFlow,hSmooth,hOdd,hAn,c,hc,hAc,hAm,hEnd,hPre,_⟩ :=
    exists_lanford_actual_uniform_depth32_endpoint
  have hpB := Metric.ball_subset_closedBall hp
  let A := g.trialAmplitude c
  let r := (Real.sqrt g.lam)⁻¹
  let G := oddQuadraticConjugate F v Φ
  let T := fun (n : ℕ) (s : ℝ) => -A s*r^n
  have hA (s : ℝ) (hs : s∈lanfordTrialBracket) : 0<A s :=
    ((g.trialAmplitude_spec hpB hNewton hc).2.2 s hs).1
  obtain ⟨δ,hδ,hCont⟩ := hAn.analytic_raw_critical_iterates
    B.branch.scale_pos B.branch.scale_lt_one
    (by rw [B.chart.evenF]; exact B.branch.right_endpoint) B.branch.right_endpoint B.chart.old_mapsTo
  have hlam : 1 < g.lam := by linarith only [g.lam_lower]
  have hsqrt : 1 < Real.sqrt g.lam := by rw [←Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hlam
  have hr : 0 < r := inv_pos.mpr (zero_lt_one.trans hsqrt)
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hsqrt
  have hPow : Tendsto (fun n : ℕ => r^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rwa [abs_of_pos hr])
  have hTail : Tendsto (fun n : ℕ => A lanfordDepth32High*r^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hPow.const_mul (A lanfordDepth32High)
  have horder : lanfordDepth32Low≤lanfordDepth32High := by norm_num [lanfordDepth32Low,lanfordDepth32High]
  have hl : lanfordDepth32Low∈lanfordTrialBracket := left_mem_Icc.mpr horder
  have hu : lanfordDepth32High∈lanfordTrialBracket := right_mem_Icc.mpr horder
  obtain ⟨_,_,_,hLow,hHigh,_,_⟩ := lanford_phase_certified_depth32_bracket hpB hNewton g
  have hEvery : ∀ᶠ n in atTop, ∃ s∈Ioo lanfordDepth32Low lanfordDepth32High,
      minimalPeriod (G (T n s)) (0:ℝ)=2^(n+33) := by
    filter_upwards [hPre,hEnd (1/10^9) (by norm_num),hTail.eventually (gt_mem_nhds hδ)] with n hn hnEnd hTime
    have hMaps : MapsTo (T n) lanfordTrialBracket (Metric.ball 0 δ) := by
      intro s hs
      rw [Metric.mem_ball,Real.dist_eq,sub_zero]
      dsimp only [T]
      rw [abs_mul,abs_neg,abs_of_pos (hA s hs),abs_of_nonneg (pow_nonneg hr.le n)]
      exact (mul_le_mul_of_nonneg_right (hAm.monotoneOn hs hu hs.2) (pow_nonneg hr.le n)).trans_lt hTime
    have hTC : ContinuousOn (T n) lanfordTrialBracket := hAc.neg.mul_const _
    have hC (m : ℕ) : ContinuousOn (fun s => ((G (T n s))^[m]) 0) lanfordTrialBracket :=
      (hCont m).continuousOn.comp hTC hMaps
    have ha := (abs_le.mp (hnEnd (-1) (by norm_num) _ hl)).2
    have hb := (abs_le.mp (hnEnd (-1) (by norm_num) _ hu)).1
    rw [neg_one_mul] at ha hb
    have hL : finiteNormalizedTimeReturn G (n+32) (T n lanfordDepth32Low) 1 < 0 := by
      dsimp only [G,T,A,r]
      linarith only [hLow,ha]
    have hH : 0 < finiteNormalizedTimeReturn G (n+32) (T n lanfordDepth32High) 1 := by
      dsimp only [G,T,A,r]
      linarith only [hHigh,hb]
    exact exact_center_of_signed_endpoint_bracket horder (by omega) hC
      (by simpa only [neg_one_mul] using hn (-1) (by norm_num)) hL hH
  obtain ⟨N,hN⟩ := eventually_atTop.mp hEvery
  let s := fun n : ℕ => if hn : N≤n then (hN n hn).choose else lanfordDepth32Low
  let τ := fun n => T n (s n)
  have hCenters : ∀ᶠ n in atTop, s n∈lanfordTrialBracket ∧ minimalPeriod (G (τ n)) (0:ℝ)=2^(n+33) := by
    filter_upwards [eventually_ge_atTop N] with n hn
    have hh := (hN n hn).choose_spec
    dsimp only [τ,s]
    rw [dif_pos hn]
    exact ⟨Ioo_subset_Icc_self hh.1,hh.2⟩
  have hτNeg : ∀ᶠ n in atTop, τ n<0 := hCenters.mono fun n hn =>
    mul_neg_of_neg_of_pos (neg_neg_of_pos (hA _ hn.1)) (pow_pos hr n)
  have hτ : Tendsto τ atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hCenters, hTail.eventually (gt_mem_nhds hε)] with n hn ht
    rw [Real.dist_eq,sub_zero]
    dsimp only [τ,T]
    rw [abs_mul,abs_neg,abs_of_pos (hA _ hn.1),abs_of_nonneg (pow_nonneg hr.le n)]
    exact (mul_le_mul_of_nonneg_right (hAm.monotoneOn hn.1 hu hn.1.2) (pow_nonneg hr.le n)).trans_lt ht
  have hFa : a < F a := by linarith only [B.scale_interval.2,B.anchor]
  have hq : q ∈ Ioo (0:ℝ) 1 :=
    ⟨(by norm_num : (0:ℝ)<53/100).trans B.repelling_domain.1,B.repelling_domain.2⟩
  obtain ⟨right,hRight,hCore⟩ := B.branch.shapeCore_of_repeller
    B.chart hFlow hFa B.peak hq B.repelling_fixed B.repelling_slope
  have hb0 : (-1:ℝ) ≤ (-1-a)/2 := by linarith only [B.branch.scale_lt_one]
  have hbS : (-1-a)/2 < -a := by linarith only [B.branch.scale_lt_one]
  have hRealize := exists_appendixA_with_analytic_conjugate_returns hCore hAn hFlow
    B.branch.scale_pos B.branch.scale_lt_one
    (by rw [B.chart.evenF]; exact B.branch.right_endpoint) B.branch.right_endpoint
    hb0 hbS B.chart.old_mapsTo hSmooth hOdd
  refine ⟨g.lam,hLo,hHi,?_⟩
  filter_upwards [hRealize,self_mem_nhdsWithin] with eps hReal (heps : 0<eps)
  obtain ⟨pStar,hpStar,rightCut,hCut,f,cutoff,hShape,_,hRet⟩ := hReal
  let m := physicalParameter pStar eps
  let critical := embedding P pStar eps 0
  have hP0 : m 0=pStar := by simp [m,physicalParameter]
  have ht : Tendsto (fun n => m (τ n)) atTop (𝓝 pStar) := by
    rw [←hP0]
    exact (physicalParameter_hasDerivAt pStar eps).continuousAt.tendsto.comp hτ
  have hU : ∀ ε > 0, ∀ᶠ n in atTop, ∀ x∈lanfordTrialBracket,
      |finiteNormalizedTimeReturn G (n+32) (T n x) 1 - lanfordRealCoeffMap (g.orbit 32 x) 1|≤ε := by
    intro ε hε
    filter_upwards [hEnd ε hε] with n hn
    simpa only [neg_one_mul] using hn (-1) (by norm_num)
  have hPrevious : ∀ᶠ n in atTop, ∀ x∈lanfordTrialBracket, ∀ j<n+32,
      finiteNormalizedTimeReturn G j (T n x) 1<0 := by
    filter_upwards [hPre] with n hn
    simpa only [neg_one_mul] using hn (-1) (by norm_num)
  have hPeriods : ∀ᶠ n in atTop, s n∈lanfordTrialBracket ∧
      IsPeriodicPt (G (τ n)) (2^(n+33)) (0:ℝ) := by
    filter_upwards [hCenters] with n hn
    refine ⟨hn.1,?_⟩
    rw [←hn.2]
    exact isPeriodicPt_minimalPeriod _ _
  obtain ⟨hO,hGap⟩ := g.bracketed_negative_gap hpB hNewton hc
    (physicalParameter_hasDerivAt pStar eps) (div_pos hpStar.1 heps)
    s hU hPrevious hPeriods
  refine ⟨pStar,hpStar,f,critical,cutoff,hShape,τ,fun n => m (τ n),hτ,fun _ => rfl,ht,?_,hGap⟩
  filter_upwards [hO,hCenters,hτNeg,hτ.eventually hRet] with n hn hcenter hneg hRealn
  have hLt : m (τ n)<pStar := by
    change pStar*Real.exp (τ n/eps)<pStar
    have hh := Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos hneg heps)
    simpa only [mul_one] using mul_lt_mul_of_pos_left hh hpStar.1
  have hMin : minimalPeriod (G (τ n)) (0:ℝ)=minimalPeriod (fun x => m (τ n)*f x) critical :=
    minimalPeriod_eq_minimalPeriod_iff.mpr hRealn.2
  exact ⟨⟨hRealn.1.1,hLt⟩,hn,hMin.symm.trans hcenter.2⟩

#print axioms exists_lanford_physical_bracketed_gap

end
end FeigenbaumTangency
