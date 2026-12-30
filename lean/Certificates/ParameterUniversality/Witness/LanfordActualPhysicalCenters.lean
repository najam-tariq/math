import Witness.LanfordActualSignedCenters
import Witness.ShapeCoreFromBranch

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

/-- The physical multiplier of one fixed Appendix A shape has exact
centers on both signed branches, with every raw return equation
identified on a common time neighborhood. -/
theorem exists_lanford_actual_appendixA_centers :
    ∃ (F v : ℝ → ℝ) (Φ : ℝ → ℝ → ℝ) (lam : ℝ) (A : ℝ → ℝ),
      (4669201609101:ℝ)/10^12 ≤ lam ∧ lam ≤ (4669201609105:ℝ)/10^12 ∧
      ContinuousOn A lanfordTrialBracket ∧ StrictMonoOn A lanfordTrialBracket ∧
      (∀ s ∈ lanfordTrialBracket, 0 < A s) ∧
      A lanfordDepth32High*(Real.sqrt lam)⁻¹ < A lanfordDepth32Low ∧
      (∃ δ > 0, ∀ m : ℕ, AnalyticOnNhd ℝ
        (fun t => ((oddQuadraticConjugate F v Φ t)^[m]) 0) (Metric.ball 0 δ)) ∧
      ∀ᶠ eps in 𝓝[>] (0:ℝ), ∃ pStar ∈ Ioo (0:ℝ) 1, ∃ (f : ℝ → ℝ) (critical cutoff : ℝ),
        AppendixAShape f critical cutoff ∧
        (∀ᶠ t in 𝓝 (0:ℝ), ∀ m : ℕ,
          IsPeriodicPt (oddQuadraticConjugate F v Φ t) m 0 ↔
            IsPeriodicPt (fun x => physicalParameter pStar eps t*f x) m critical) ∧
        (∃ η > 0, ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, |d|=1 → ∀ s ∈ lanfordTrialBracket,
          let t := d*A s*((Real.sqrt lam)⁻¹)^n
          let H := finiteNormalizedTimeReturn (oddQuadraticConjugate F v Φ) (n+32) t
          let M := fun x => physicalParameter pStar eps t*f x
          |H 1|<η → (IsPeriodicPt M (2^(n+34)) critical ↔ IsPeriodicPt M (2^(n+33)) critical)) ∧
        (∃ radius > 0, ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, |d|=1 → ∀ u ∈ lanfordTrialBracket,
          IsPeriodicPt (fun x => physicalParameter pStar eps (d*A u*((Real.sqrt lam)⁻¹)^n)*f x)
            (2^(n+33)) critical →
          ∀ s ∈ lanfordTrialBracket, |s-u|<radius →
            let M := fun x => physicalParameter pStar eps (d*A s*((Real.sqrt lam)⁻¹)^n)*f x
            (IsPeriodicPt M (2^(n+34)) critical ↔ IsPeriodicPt M (2^(n+33)) critical)) ∧
        ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, |d|=1 →
          ∃ s ∈ Ioo lanfordDepth32Low lanfordDepth32High,
            let p := physicalParameter pStar eps (d*A s*((Real.sqrt lam)⁻¹)^n)
            p ∈ Ioo 0 1 ∧ minimalPeriod (fun x => p*f x) critical=2^(n+33) := by
  obtain ⟨u,ν,F,a,ψ,W,U,q,B,v,b,P,Φ,lam,A,hLo,hHi,hFlow,hSmooth,hOdd,hAn,hAc,hAm,hApos,hSep,hExclude,hNb,hRoots⟩ :=
    exists_lanford_actual_signed_centers_with_flow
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
  have hAna := hAn.analytic_raw_critical_iterates
    B.branch.scale_pos B.branch.scale_lt_one
    (by rw [B.chart.evenF]; exact B.branch.right_endpoint) B.branch.right_endpoint B.chart.old_mapsTo
  refine ⟨F,v,Φ,lam,A,hLo,hHi,hAc,hAm,hApos,hSep,hAna,?_⟩
  let r := (Real.sqrt lam)⁻¹
  have hlam : 1 < lam := (by norm_num : (1:ℝ)<4669201609101/10^12).trans_le hLo
  have hsqrt : 1 < Real.sqrt lam := by rw [←Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hlam
  have hr0 : 0 ≤ r := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hsqrt
  have hPow : Tendsto (fun n : ℕ => r^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rwa [abs_of_nonneg hr0])
  have hTail : Tendsto (fun n : ℕ => A lanfordDepth32High*r^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hPow.const_mul (A lanfordDepth32High)
  have horder : lanfordDepth32Low ≤ lanfordDepth32High := by norm_num [lanfordDepth32Low,lanfordDepth32High]
  have hH : lanfordDepth32High ∈ lanfordTrialBracket := right_mem_Icc.mpr horder
  filter_upwards [hRealize] with eps hReal
  obtain ⟨pStar,hpStar,rightCut,hRightCut,f,cutoff,hShape,_,hRet⟩ := hReal
  let critical := embedding P pStar eps 0
  obtain ⟨δ,hδ,hLocal⟩ := Metric.mem_nhds_iff.mp hRet
  have time_in_ball (n : ℕ) (hNear : A lanfordDepth32High*r^n<δ) (d : ℝ) (hd : |d|=1)
      (s : ℝ) (hs : s ∈ lanfordTrialBracket) : d*A s*r^n ∈ Metric.ball 0 δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_mul,abs_mul,hd,one_mul,
      abs_of_pos (hApos s hs),abs_of_nonneg (pow_nonneg hr0 n)]
    exact (mul_le_mul_of_nonneg_right (hAm.monotoneOn hs hH hs.2) (pow_nonneg hr0 n)).trans_lt hNear
  refine ⟨pStar,hpStar,f,critical,cutoff,hShape,hRet.mono (fun _ ht => ht.2),?_,?_,?_⟩
  · obtain ⟨η,hη,hEx⟩ := hExclude
    refine ⟨η,hη,?_⟩
    filter_upwards [hEx,hTail.eventually (gt_mem_nhds hδ)] with n hn hNear d hd s hs
    have ht := time_in_ball n hNear d hd s hs
    have hEvery := (hLocal ht).2
    dsimp only
    intro h
    exact (hEvery _).symm.trans ((hn d hd s hs h).trans (hEvery _))
  · obtain ⟨radius,hRadius,hN⟩ := hNb
    refine ⟨radius,hRadius,?_⟩
    filter_upwards [hN,hTail.eventually (gt_mem_nhds hδ)] with n hn hNear d hd u hu hPer s hs hClose
    have hAtU := (hLocal (time_in_ball n hNear d hd u hu)).2
    have hAtS := (hLocal (time_in_ball n hNear d hd s hs)).2
    have hRawU := (hAtU _).2 hPer
    exact (hAtS _).symm.trans ((hn d hd u hu hRawU s hs hClose).trans (hAtS _))
  · filter_upwards [hRoots,hTail.eventually (gt_mem_nhds hδ)] with n hn hNear d hd
    obtain ⟨s,hs,hPeriod⟩ := hn d hd
    let t := d*A s*r^n
    have ht : t ∈ Metric.ball 0 δ := time_in_ball n hNear d hd s (Ioo_subset_Icc_self hs)
    obtain ⟨hp,hEvery⟩ := hLocal ht
    let p := physicalParameter pStar eps t
    have hMin : minimalPeriod (oddQuadraticConjugate F v Φ t) (0:ℝ) =
        minimalPeriod (fun x => p*f x) critical := minimalPeriod_eq_minimalPeriod_iff.mpr hEvery
    exact ⟨s,hs,hp,hMin.symm.trans hPeriod⟩

/-- Choosing any center in each negative bracket gives an ordered
physical sequence. Its distances to the central multiplier have the
square-root geometric scale, up to fixed positive factors. -/
theorem exists_lanford_ordered_physical_centers :
    ∃ lam : ℝ, (4669201609101:ℝ)/10^12 ≤ lam ∧ lam ≤ (4669201609105:ℝ)/10^12 ∧
      ∀ᶠ eps in 𝓝[>] (0:ℝ), 0 < eps ∧
        ∃ pStar ∈ Ioo (0:ℝ) 1, ∃ (f : ℝ → ℝ) (critical cutoff : ℝ),
        AppendixAShape f critical cutoff ∧ ∃ (N : ℕ) (B : ℕ → ℝ),
          StrictMono B ∧ Tendsto B atTop (𝓝 pStar) ∧
          (∀ n : ℕ, B n ∈ Ioo 0 pStar ∧ minimalPeriod (fun x => B n*f x) critical=2^(N+n+33)) ∧
          ∃ C₁ > 0, ∃ C₂ > 0, ∀ᶠ n : ℕ in atTop,
            C₁*((Real.sqrt lam)⁻¹)^n ≤ pStar-B n ∧ pStar-B n ≤ C₂*((Real.sqrt lam)⁻¹)^n := by
  obtain ⟨_,_,_,lam,A,hLo,hHi,_,hAm,hApos,hSep,_,hExist⟩ := exists_lanford_actual_appendixA_centers
  let r := (Real.sqrt lam)⁻¹
  have hlam : 1 < lam := (by norm_num : (1:ℝ)<4669201609101/10^12).trans_le hLo
  have hsqrt : 1 < Real.sqrt lam := by rw [←Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hlam
  have hr : 0 < r := inv_pos.mpr (zero_lt_one.trans hsqrt)
  have hr1 : r < 1 := inv_lt_one_of_one_lt₀ hsqrt
  have hord : lanfordDepth32Low ≤ lanfordDepth32High := by norm_num [lanfordDepth32Low,lanfordDepth32High]
  have hL : lanfordDepth32Low ∈ lanfordTrialBracket := left_mem_Icc.mpr hord
  have hH : lanfordDepth32High ∈ lanfordTrialBracket := right_mem_Icc.mpr hord
  refine ⟨lam,hLo,hHi,?_⟩
  filter_upwards [hExist,self_mem_nhdsWithin] with eps hs hEps
  have heps : 0 < eps := hEps
  obtain ⟨pStar,hpStar,f,critical,cutoff,hShape,_,_,_,hRoots⟩ := hs
  obtain ⟨N,hN⟩ := eventually_atTop.1 hRoots
  have hChoose (n : ℕ) := hN (N+n) (Nat.le_add_right N n) (-1) (by norm_num)
  choose s hs hDomain hPeriod using hChoose
  let τ := fun n => -A (s n)*r^(N+n)
  let par := physicalParameter pStar eps
  let B := fun n => par (τ n)
  have hBr (n : ℕ) : s n ∈ lanfordTrialBracket := Ioo_subset_Icc_self (hs n)
  have hAL (n : ℕ) : A lanfordDepth32Low ≤ A (s n) := hAm.monotoneOn hL (hBr n) (hs n).1.le
  have hAH (n : ℕ) : A (s n) ≤ A lanfordDepth32High := hAm.monotoneOn (hBr n) hH (hs n).2.le
  have hTneg (n : ℕ) : τ n < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos (hApos (s n) (hBr n))) (pow_pos hr _)
  have hτmono : StrictMono τ := by
    apply strictMono_nat_of_lt_succ
    intro n
    have h : A (s (n+1))*r^(N+(n+1)) < A (s n)*r^(N+n) := calc
      _ ≤ A lanfordDepth32High*r^(N+(n+1)) := mul_le_mul_of_nonneg_right (hAH (n+1)) (pow_nonneg hr.le _)
      _ = (A lanfordDepth32High*r)*r^(N+n) := by rw [show N+(n+1)=N+n+1 by omega,pow_succ']; ring
      _ < A lanfordDepth32Low*r^(N+n) := mul_lt_mul_of_pos_right hSep (pow_pos hr _)
      _ ≤ _ := mul_le_mul_of_nonneg_right (hAL n) (pow_nonneg hr.le _)
    simpa only [τ,neg_mul] using neg_lt_neg h
  have hOrd := physicalParameter_strictMono hpStar.1 heps
  have h0 : par 0=pStar := by simp [par,physicalParameter]
  let lo := A lanfordDepth32Low*r^N
  let hi := A lanfordDepth32High*r^N
  have hlo : 0 < lo := mul_pos (hApos _ hL) (pow_pos hr _)
  have hhi : 0 < hi := mul_pos (hApos _ hH) (pow_pos hr _)
  have hWin (n : ℕ) : lo*r^n ≤ -τ n ∧ -τ n ≤ hi*r^n := by
    dsimp only [lo,hi,τ]
    rw [neg_mul,neg_neg,pow_add]
    constructor
    · rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (hAL n) (by positivity)
    · rw [mul_assoc]; exact mul_le_mul_of_nonneg_right (hAH n) (by positivity)
  have hPow : Tendsto (fun n : ℕ => r^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rwa [abs_of_nonneg hr.le])
  have hUpper : Tendsto (fun n : ℕ => hi*r^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hPow.const_mul hi
  have hτ0 : Tendsto τ atTop (𝓝 0) := by
    have hh := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hUpper
      (fun n => neg_nonneg.mpr (hTneg n).le) (fun n => (hWin n).2)
    simpa only [neg_zero,neg_neg] using hh.neg
  have hDer := physicalParameter_hasDerivAt pStar eps
  have hB0 : Tendsto B atTop (𝓝 pStar) := by
    rw [←h0]
    exact hDer.continuousAt.tendsto.comp hτ0
  refine ⟨heps,pStar,hpStar,f,critical,cutoff,hShape,N,B,hOrd.comp hτmono,hB0,?_,?_⟩
  · intro n
    have hBn : 0 < B n := by simpa only [B,par,τ,r,neg_one_mul] using (hDomain n).1
    refine ⟨⟨hBn,(hOrd (hTneg n)).trans_eq h0⟩,?_⟩
    simpa only [B,par,τ,r,neg_one_mul] using hPeriod n
  · let d := pStar/eps
    have hd : 0 < d := div_pos hpStar.1 heps
    have hτp : Tendsto τ atTop (𝓝[≠] (0:ℝ)) := tendsto_nhdsWithin_iff.mpr
      ⟨hτ0,Eventually.of_forall (fun n => (hTneg n).ne)⟩
    have hSlope : Tendsto (fun n => slope par 0 (τ n)) atTop (𝓝 d) := hDer.tendsto_slope.comp hτp
    have hEq (n : ℕ) : slope par 0 (τ n)=(pStar-B n)/(-τ n) := by
      rw [slope_def_field,sub_zero,h0,div_neg,←neg_div,neg_sub]
    refine ⟨(d/2)*lo,by positivity, (2*d)*hi,by positivity,?_⟩
    filter_upwards [hSlope.eventually (Ioo_mem_nhds (show d/2<d by linarith only [hd])
      (show d<2*d by linarith only [hd]))] with n hn
    rw [hEq] at hn
    have hDen : 0 < -τ n := neg_pos.mpr (hTneg n)
    have hlN := (lt_div_iff₀ hDen).1 hn.1
    have huN := (div_lt_iff₀ hDen).1 hn.2
    constructor
    · rw [mul_assoc]
      exact (mul_le_mul_of_nonneg_left (hWin n).1 (by positivity)).trans hlN.le
    · rw [mul_assoc]
      exact huN.le.trans (mul_le_mul_of_nonneg_left (hWin n).2 (by positivity))

#print axioms exists_lanford_actual_appendixA_centers
#print axioms exists_lanford_ordered_physical_centers

end
end FeigenbaumTangency
