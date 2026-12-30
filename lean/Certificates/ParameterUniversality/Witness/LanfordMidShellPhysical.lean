import Witness.LanfordMidShellEntry
import Witness.ShapeCoreFromBranch

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section
open LanfordGrid LanfordGrid.MidShellPoint

/-- An exclusion itinerary over a compact positive inward interval
transports to the physical multiplier for the same signed-family flow. -/
theorem exists_lanford_physical_exclusion_of_reference {I : Set ℝ}
    (hI : IsCompact I) (hIpos : I ⊆ Ioc (0:ℝ) lanfordDepth32High)
    (hReference : ∀ {p : WienerCoeffs} (g : LanfordCertifiedPhaseGraph p),
      p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) → lanfordWeightedNewton p=p →
      (∀ n<32, ∀ s∈I, let H := lanfordRealCoeffMap (g.orbit n s)
        H 1<0 ∧ StrictOldReturnWindow H ∧
        EqOn (normalizedRealReturn H) (lanfordRealCoeffMap (g.orbit (n+1) s)) (Icc (-1:ℝ) 1)) ∧
      ∀ s∈I, let H := lanfordRealCoeffMap (g.orbit 32 s)
        H 1∈Ioo (-1:ℝ) 0 ∧ H (H 1)∈Ioo (0:ℝ) 1 ∧ (H^[4]) 0<0) :
    ∃ (lam : ℝ) (A : ℝ → ℝ),
      (4669201609101:ℝ)/10^12 ≤ lam ∧ lam ≤ (4669201609105:ℝ)/10^12 ∧
      ∀ᶠ eps in 𝓝[>] (0:ℝ), ∃ pStar ∈ Ioo (0:ℝ) 1, ∃ (f : ℝ → ℝ) (critical cutoff : ℝ),
        AppendixAShape f critical cutoff ∧
        ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, |d|=1 → ∀ s ∈ I,
          let p := physicalParameter pStar eps (d*A s*((Real.sqrt lam)⁻¹)^n)
          p∈Ioo 0 1 ∧ ¬ IsPeriodicPt (fun x => p*f x) (2^(n+34)) critical := by
  obtain ⟨p,hp,hNewton,F,a,ψ,W,U,q,B,g,v,b,P,Φ,hLo,hHi,hFlow,hSmooth,hOdd,hAn,
    c,hc,β,hβ,_,hLocal,hPrefix,_⟩ := exists_lanford_actual_signed_uniform_local_phase
  let A := g.trialAmplitude c
  let r := (Real.sqrt g.lam)⁻¹
  have hpB := Metric.ball_subset_closedBall hp
  have hIwide : I ⊆ Icc (0:ℝ) lanfordDepth32High := fun _ h =>
    Ioc_subset_Icc_self (hIpos h)
  obtain ⟨hBefore,hRef⟩ := hReference g hpB hNewton
  have hShell := g.actual_raw_shell_exclusion hpB hNewton hI hIpos hc hβ hLocal hPrefix hBefore hRef
  have hSigned : ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, |d|=1 → ∀ s ∈ I,
      ¬ IsPeriodicPt (oddQuadraticConjugate F v Φ (d*A s*r^n)) (2^(n+34)) (0:ℝ) := by
    filter_upwards [hShell 1 (by norm_num),hShell (-1) (by norm_num)] with n hnP hnN d hd
    by_cases h : 0≤d
    · rw [abs_of_nonneg h] at hd
      simpa only [hd] using hnP
    · rw [abs_of_neg (lt_of_not_ge h)] at hd
      have hd' : d= -1 := neg_eq_iff_eq_neg.mp hd
      simpa only [hd'] using hnN
  have hAc : ContinuousOn A I := by
    have hLin : Continuous g.seedCoord := by
      unfold LanfordCertifiedPhaseGraph.seedCoord lanfordDepth32Input
      exact (((continuous_const.mul continuous_id).div_const _).neg).mul_const _
    have hMap : MapsTo g.seedCoord I (Icc (-lanfordPhaseRadius) lanfordPhaseRadius) :=
      fun s hs => abs_le.mp ((g.broad_seed_preparation hpB hNewton).2 s (hIwide hs)).1
    exact ((g.phase_continuous.comp hLin.continuousOn hMap).div_const c).sqrt
  obtain ⟨U,hU⟩ := hI.exists_bound_of_continuousOn hAc
  have hlam₁ := g.lam_lower
  have hlam : 1<g.lam := by linarith only [hlam₁]
  have hsqrt : 1<Real.sqrt g.lam := by rw [←Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one hlam
  have hr0 : 0≤r := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hr1 : r<1 := inv_lt_one_of_one_lt₀ hsqrt
  have hPow : Tendsto (fun n : ℕ => r^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rwa [abs_of_nonneg hr0])
  have hT : Tendsto (fun n : ℕ => U*r^n) atTop (𝓝 0) := by
    simpa only [mul_zero] using hPow.const_mul U
  have hFa : a<F a := by linarith only [B.scale_interval.2,B.anchor]
  have hq : q∈Ioo (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ)<53/100).trans B.repelling_domain.1,B.repelling_domain.2⟩
  obtain ⟨right,_,hCore⟩ := B.branch.shapeCore_of_repeller
    B.chart hFlow hFa B.peak hq B.repelling_fixed B.repelling_slope
  have hRealize := exists_appendixA_with_analytic_conjugate_returns hCore hAn hFlow
    B.branch.scale_pos B.branch.scale_lt_one
    (by rw [B.chart.evenF]; exact B.branch.right_endpoint) B.branch.right_endpoint
    (by linarith only [B.branch.scale_lt_one]) (by linarith only [B.branch.scale_lt_one])
    B.chart.old_mapsTo hSmooth hOdd
  refine ⟨g.lam,A,hLo,hHi,?_⟩
  filter_upwards [hRealize] with eps hReal
  obtain ⟨pStar,hpStar,rightCut,hRightCut,f,cutoff,hShape,_,hRet⟩ := hReal
  let critical := embedding P pStar eps 0
  obtain ⟨δ,hδ,hLocal⟩ := Metric.mem_nhds_iff.mp hRet
  refine ⟨pStar,hpStar,f,critical,cutoff,hShape,?_⟩
  filter_upwards [hSigned,hT.eventually (gt_mem_nhds hδ)] with n hn hNear d hd s hs
  let t := d*A s*r^n
  have ht : t∈Metric.ball 0 δ := by
    rw [Metric.mem_ball,Real.dist_eq,sub_zero]
    dsimp only [t]
    rw [abs_mul,abs_mul,hd,one_mul,abs_of_nonneg (pow_nonneg hr0 n)]
    exact (mul_le_mul_of_nonneg_right (by simpa only [Real.norm_eq_abs] using hU s hs)
      (pow_nonneg hr0 n)).trans_lt hNear
  obtain ⟨hp,hEvery⟩ := hLocal ht
  exact ⟨hp,fun h => hn d hd s hs ((hEvery _).2 h)⟩

/-- A completed midpoint replay excludes the next raw period on both
signed windows of one physical Appendix A multiplier shape. -/
theorem exists_lanford_mid_shell_physical_exclusion_of_replay
    (hSteps : ∀ j < 16, ∃ L ε η,
      LanfordAffineStep (tube j).center (Point.weightedRow (vector j)) (tube (j+1)).center
        (Point.weightedRow (vector (j+1))) (1/20000) ((rad j:ℝ)/(unit:ℝ))
        ((MidShellPoint.error j:ℝ)/(unit:ℝ)) ((MidShellPoint.error (j+1):ℝ)/(unit:ℝ)) L ε η)
    (hGuards : ∀ j < 16, (tube j).Guards) :
    ∃ (lam : ℝ) (A : ℝ → ℝ),
      (4669201609101:ℝ)/10^12 ≤ lam ∧ lam ≤ (4669201609105:ℝ)/10^12 ∧
      ∀ᶠ eps in 𝓝[>] (0:ℝ), ∃ pStar ∈ Ioo (0:ℝ) 1, ∃ (f : ℝ → ℝ) (critical cutoff : ℝ),
        AppendixAShape f critical cutoff ∧
        ∀ᶠ n : ℕ in atTop, ∀ d : ℝ, |d|=1 → ∀ s ∈ lanfordMidShellInterval,
          let p := physicalParameter pStar eps (d*A s*((Real.sqrt lam)⁻¹)^n)
          p∈Ioo 0 1 ∧ ¬ IsPeriodicPt (fun x => p*f x) (2^(n+34)) critical := by
  apply exists_lanford_physical_exclusion_of_reference isCompact_Icc ?_ (fun g hp hN => ?_)
  · intro x hx
    exact ⟨(by norm_num : (0:ℝ)<11/50-1/20000).trans_le hx.1,
      hx.2.trans (by norm_num [lanfordDepth32High])⟩
  · exact ⟨mid_shell_reference_of_replay g hp hN hSteps hGuards,mid_shell_raw_sign_of_replay g hp hN hSteps⟩

#print axioms exists_lanford_physical_exclusion_of_reference
#print axioms exists_lanford_mid_shell_physical_exclusion_of_replay

end
end FeigenbaumTangency
