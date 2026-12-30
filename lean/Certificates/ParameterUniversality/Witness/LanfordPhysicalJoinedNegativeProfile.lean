import Witness.LanfordJoinedNegativeProfile
import Witness.LanfordFirstNewFromBrackets
import Witness.LanfordPhysicalRegularPeak

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
open LanfordGrid
noncomputable section

/-- Realize the unique negative bracketed centers, the square-root gap
law, and the verified exclusions in a single physical Appendix A shape.
A complete bulk cover upgrades this very sequence to first-new roots. -/
theorem exists_lanford_physical_joined_negative_profile_of_reference {I : Set ℝ}
    (hI : IsCompact I) (hIpos : I⊆Ioc (0:ℝ) lanfordDepth32High)
    (hRef : LanfordShellReference I) :
    ∃ (lam : ℝ) (A : ℝ→ℝ) (l : ℝ),
      (4669201609101:ℝ)/10^12≤lam ∧ lam≤(4669201609105:ℝ)/10^12 ∧
      l∈Ioo (0:ℝ) (89/1000) ∧ A l=A lanfordDepth32High*(Real.sqrt lam)⁻¹ ∧
      ∀ᶠ eps in 𝓝[>] (0:ℝ), 0<eps ∧ ∃ pStar∈Ioo (0:ℝ) 1,
        ∃ f critical cutoff, AppendixAShape f critical cutoff ∧ deriv (deriv f) critical<0 ∧
          ∃ roots : ℕ→ℝ,
            let P := fun n s => physicalParameter pStar eps (-A s*((Real.sqrt lam)⁻¹)^n)
            let B := fun n => P n (roots n)
            Tendsto B atTop (𝓝 pStar) ∧ Tendsto (gapRatio B) atTop (𝓝 (Real.sqrt lam)) ∧
            ∀ᶠ n : ℕ in atTop,
              roots n∈lanfordTrialBracket ∧ B n∈Ioo (0:ℝ) pStar ∧ B n<B (n+1) ∧
              minimalPeriod (fun x => B n*f x) critical=2^(n+33) ∧
              (∀ s∈lanfordTrialBracket,
                IsPeriodicPt (fun x => P n s*f x) (2^(n+33)) critical ↔ s=roots n) ∧
              (∀ s∈lanfordPhysicalSharpExclusion l I,
                ¬IsPeriodicPt (fun x => P n s*f x) (2^(n+34)) critical) ∧
              (∀ s∈lanfordExtendedCrossing,
                IsPeriodicPt (fun x => P n s*f x) (2^(n+34)) critical ↔
                IsPeriodicPt (fun x => P n s*f x) (2^(n+33)) critical) ∧
              (Icc ((8923:ℝ)/100000) ((2057:ℝ)/5000)⊆I →
                firstNewAfter (fun p x => p*f x) critical (2^(n+34)) (B n) (B (n+1))) := by
  obtain ⟨p,hp,hN,F,a,ψ,W,U,q,B,g,v,b,P,hΦ,hLo,hHi,hFlow,hSmooth,hOdd,hAn,c,hc,⟨D⟩⟩ :=
    exists_lanford_certified_negative_family
  have hpB := Metric.ball_subset_closedBall hp
  let G := oddQuadraticConjugate F v hΦ
  let A := g.trialAmplitude c
  let r := (Real.sqrt g.lam)⁻¹
  let l := g.previousAmplitude lanfordDepth32High
  let T := fun n s => -A s*r^n
  obtain ⟨hl,hSeam,roots,hU,hPre,hRaw⟩ := D.joined_negative_profile_of_reference hpB hN hc hLo hHi hI hIpos hRef
  let time := fun n => T n (roots n)
  let J := Icc (0:ℝ) (5/12)
  have hTrial : lanfordTrialBracket⊆J :=
    Icc_subset_Icc (by norm_num [lanfordDepth32Low]) (by norm_num [lanfordDepth32High])
  obtain ⟨hAC,_,_,hApos⟩ := g.trialAmplitude_extended hpB hN hc
  obtain ⟨M,hM⟩ := (isCompact_Icc : IsCompact J).exists_bound_of_continuousOn hAC
  have hsqrt : 1<Real.sqrt g.lam := by
    rw [←Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by linarith only [hLo])
  have hr : 0<r := inv_pos.mpr (zero_lt_one.trans hsqrt)
  have hr₁ : r<1 := inv_lt_one_of_one_lt₀ hsqrt
  have hPow : Tendsto (fun n : ℕ => r^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rwa [abs_of_pos hr])
  have hR : Tendsto (fun n : ℕ => M*r^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hPow.const_mul M
  have hTime : Tendsto time atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hRaw,hR.eventually (gt_mem_nhds hε)] with n hn hNear
    rw [Real.dist_eq,sub_zero]
    change |-A (roots n)*r^n|<ε
    rw [abs_mul,abs_neg,abs_of_nonneg (pow_nonneg hr.le _)]
    exact (mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hM _ (hTrial hn.1))
      (pow_nonneg hr.le _)).trans_lt hNear
  have hFa : a<F a := by linarith only [B.scale_interval.2,B.anchor]
  have hq : q∈Ioo (0:ℝ) 1 :=
    ⟨(by norm_num : (0:ℝ)<53/100).trans B.repelling_domain.1,B.repelling_domain.2⟩
  obtain ⟨right,_,hCore⟩ := B.branch.shapeCore_of_repeller
    B.chart hFlow hFa B.peak hq B.repelling_fixed B.repelling_slope
  have hRealize := exists_appendixA_with_analytic_conjugate_returns hCore hAn hFlow
    B.branch.scale_pos B.branch.scale_lt_one
    (by rw [B.chart.evenF]; exact B.branch.right_endpoint) B.branch.right_endpoint
    (by linarith only [B.branch.scale_lt_one]) (by linarith only [B.branch.scale_lt_one])
    B.chart.old_mapsTo hSmooth hOdd
  refine ⟨g.lam,A,l,hLo,hHi,hl,hSeam,?_⟩
  filter_upwards [hRealize,self_mem_nhdsWithin] with eps he hε
  have heps : 0<eps := hε
  obtain ⟨pStar,hpStar,rightCut,hCut,f,cutoff,hShape,hAgree,hRet⟩ := he
  let critical := embedding P pStar eps 0
  let m := physicalParameter pStar eps
  have hM₀ : m 0=pStar := by simp [m,physicalParameter]
  have hT : Tendsto (fun n => m (time n)) atTop (𝓝 pStar) := by
    rw [←hM₀]
    exact (physicalParameter_hasDerivAt pStar eps).continuousAt.tendsto.comp hTime
  have hPer : ∀ᶠ n : ℕ in atTop, roots n∈lanfordTrialBracket ∧
      IsPeriodicPt (G (T n (roots n))) (2^(n+33)) 0 := by
    filter_upwards [hRaw] with n hn
    refine ⟨hn.1,?_⟩
    rw [←hn.2.1]
    exact isPeriodicPt_minimalPeriod _ _
  obtain ⟨hOrd,hGap⟩ := g.bracketed_negative_gap hpB hN hc
    (physicalParameter_hasDerivAt pStar eps) (div_pos hpStar.1 heps) roots hU hPre hPer
  obtain ⟨δ,hδ,hδEq⟩ := Metric.mem_nhds_iff.mp hRet
  have hNear : ∀ᶠ n : ℕ in atTop, time n∈Metric.ball (0:ℝ) δ :=
    hTime.eventually (Metric.ball_mem_nhds _ hδ)
  have hNearNext := (tendsto_add_atTop_nat 1).eventually hNear
  have hQuadratic : deriv (deriv f) critical<0 :=
    hCore.regular_physical_peak hpStar.1 heps (zero_lt_one.trans hCut.1) hShape hAgree
  refine ⟨heps,pStar,hpStar,f,critical,cutoff,hShape,hQuadratic,roots,hT,hGap,?_⟩
  filter_upwards [hRaw,hOrd,hNear,hNearNext,hR.eventually (gt_mem_nhds hδ)]
    with n hn hOrder hnNear hnNext hLate
  obtain ⟨hBr,hExact,hUnique,hNo,hInh,hFirst⟩ := hn
  have hBridge (s : ℝ) (hs : s∈J) (j : ℕ) :
      IsPeriodicPt (G (T n s)) j 0 ↔ IsPeriodicPt (fun x => m (T n s)*f x) j critical := by
    have ht : T n s∈Metric.ball (0:ℝ) δ := by
      rw [Metric.mem_ball,Real.dist_eq,sub_zero]
      change |-A s*r^n|<δ
      rw [abs_mul,abs_neg,abs_of_nonneg (pow_nonneg hr.le _)]
      exact (mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hM s hs)
        (pow_nonneg hr.le _)).trans_lt hLate
    exact (hδEq ht).2 j
  have hNeg : time n<0 := by
    have ha := hApos (roots n) (hTrial hBr) (by
      have h := hBr.1
      norm_num [lanfordDepth32Low] at h
      linarith)
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos ha) (pow_pos hr _)
  have hMlt : m (time n)<pStar :=
    (physicalParameter_strictMono hpStar.1 heps hNeg).trans_eq hM₀
  have hPhysical := hδEq hnNear
  have hMin : minimalPeriod (G (time n)) (0:ℝ)=minimalPeriod (fun x => m (time n)*f x) critical :=
    minimalPeriod_eq_minimalPeriod_iff.mpr hPhysical.2
  refine ⟨hBr,⟨hPhysical.1.1,hMlt⟩,hOrder,hMin.symm.trans hExact,?_,?_,?_,?_⟩
  · intro s hs
    exact (hBridge s (hTrial hs) _).symm.trans (hUnique s hs)
  · intro s hs hPer
    have hsJ : s∈J := by
      rcases hs with hx | hx | hx
      · exact ⟨hl.1.le.trans hx.1,hx.2.trans (by norm_num)⟩
      · have hh := hIpos hx
        exact ⟨hh.1.le,hh.2.trans (by norm_num [lanfordDepth32High])⟩
      · exact ⟨(by norm_num : (0:ℝ)≤2057/5000).trans hx.1,hx.2.trans (by norm_num)⟩
    exact hNo s hs ((hBridge s hsJ _).2 hPer)
  · intro s hs
    have hsJ : s∈J := ⟨(by norm_num : (0:ℝ)≤2057/5000).trans hs.1,hs.2⟩
    exact (hBridge s hsJ _).symm.trans ((hInh s hs).trans (hBridge s hsJ _))
  · intro hFull
    exact first_new_at_physical_of_time hpStar.1 heps hnNear hnNext
      (fun t ht => (hδEq ht).2 _) (hFirst hFull)

theorem exists_lanford_physical_joined_negative_profile {I : Set ℝ}
    (hI : IsCompact I) (hIpos : I⊆Ioc (0:ℝ) lanfordDepth32High)
    (hCover : ∀ z∈I, ∃ (s T : ℝ) (ts : ℕ→ForwardGridTube)
      (vs : ℕ→Row) (e : ℕ→ℝ) (k : ℕ),
      WorkingShellReplay s T ts vs e k ∧ z∈Icc (s-T) (s+T)) :
    ∃ (lam : ℝ) (A : ℝ→ℝ) (l : ℝ),
      (4669201609101:ℝ)/10^12≤lam ∧ lam≤(4669201609105:ℝ)/10^12 ∧
      l∈Ioo (0:ℝ) (89/1000) ∧ A l=A lanfordDepth32High*(Real.sqrt lam)⁻¹ ∧
      ∀ᶠ eps in 𝓝[>] (0:ℝ), 0<eps ∧ ∃ pStar∈Ioo (0:ℝ) 1,
        ∃ f critical cutoff, AppendixAShape f critical cutoff ∧ deriv (deriv f) critical<0 ∧
          ∃ roots : ℕ→ℝ,
            let P := fun n s => physicalParameter pStar eps (-A s*((Real.sqrt lam)⁻¹)^n)
            let B := fun n => P n (roots n)
            Tendsto B atTop (𝓝 pStar) ∧ Tendsto (gapRatio B) atTop (𝓝 (Real.sqrt lam)) ∧
            ∀ᶠ n : ℕ in atTop,
              roots n∈lanfordTrialBracket ∧ B n∈Ioo (0:ℝ) pStar ∧ B n<B (n+1) ∧
              minimalPeriod (fun x => B n*f x) critical=2^(n+33) ∧
              (∀ s∈lanfordTrialBracket,
                IsPeriodicPt (fun x => P n s*f x) (2^(n+33)) critical ↔ s=roots n) ∧
              (∀ s∈lanfordPhysicalSharpExclusion l I,
                ¬IsPeriodicPt (fun x => P n s*f x) (2^(n+34)) critical) ∧
              (∀ s∈lanfordExtendedCrossing,
                IsPeriodicPt (fun x => P n s*f x) (2^(n+34)) critical ↔
                IsPeriodicPt (fun x => P n s*f x) (2^(n+33)) critical) ∧
              (Icc ((8923:ℝ)/100000) ((2057:ℝ)/5000)⊆I →
                firstNewAfter (fun p x => p*f x) critical (2^(n+34)) (B n) (B (n+1))) :=
  exists_lanford_physical_joined_negative_profile_of_reference hI hIpos
    (lanford_shell_reference_of_cover hCover)

#print axioms exists_lanford_physical_joined_negative_profile_of_reference
#print axioms exists_lanford_physical_joined_negative_profile

end
end FeigenbaumTangency
