import Witness.LanfordScaledEndpointComparison

namespace FeigenbaumTangency
open Set Function Filter Polynomial
open scoped Topology
noncomputable section

/-- Replace the finite-depth coefficient by its proven limit,
uniformly in the small scaled interval. -/
theorem scaled_endpoint_comparison_with_limit (H : ℕ→ℝ→ℝ) (cN : ℕ→ℝ) {a c β K M r : ℝ}
    (hβ : 0≤β) (hM : 0≤M) (hr : r∈Ico (0:ℝ) 1)
    (hc : Tendsto cN atTop (𝓝 c))
    (hApprox : ∀ᶠ n in atTop, ∀ τ : ℝ, |τ|≤β →
      |H n τ-(a+(τ^2/2)*cN n)|≤K*τ^4+M*|τ|^3*r^n) :
    ∀ ε>0, ∀ᶠ n in atTop, ∀ τ : ℝ, |τ|≤β →
      |H n τ-(a+(τ^2/2)*c)|≤K*τ^4+ε*τ^2 := by
  intro ε hε
  have hrT := tendsto_pow_atTop_nhds_zero_of_abs_lt_one
    (show |r|<1 by rw [abs_of_nonneg hr.1]; exact hr.2)
  have hm : Tendsto (fun n : ℕ => M*β*r^n) atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_zero] using hrT.const_mul (M*β)
  filter_upwards [hApprox,hc.eventually (Metric.ball_mem_nhds c hε),
    hm.eventually (gt_mem_nhds (half_pos hε))] with n hn hc' hm'
  intro τ hτ
  have hl : |cN n-c|≤ε := by
    have hc'' : cN n∈Metric.ball c ε := hc'
    rw [Metric.mem_ball,Real.dist_eq] at hc''
    exact hc''.le
  have he : M*|τ|^3*r^n≤(ε/2)*τ^2 := by
    calc
      _ = (M*|τ| *r^n)*τ^2 := by rw [←sq_abs τ]; ring
      _ ≤ (M*β*r^n)*τ^2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ hM) (pow_nonneg hr.1 _)) (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hm'.le (sq_nonneg _)
  have hCoeff : |(τ^2/2)*(cN n-c)|≤(ε/2)*τ^2 := by
    rw [abs_mul,abs_of_nonneg (div_nonneg (sq_nonneg _) (by norm_num))]
    exact (mul_le_mul_of_nonneg_left hl (by positivity)).trans_eq (by ring)
  rw [show H n τ-(a+(τ^2/2)*c)=(H n τ-(a+(τ^2/2)*cN n))+(τ^2/2)*(cN n-c) by ring]
  exact ((abs_add_le _ _).trans (add_le_add ((hn τ hτ).trans (add_le_add le_rfl he)) hCoeff)).trans_eq
    (by ring)

/-- The actual signed time family admits a uniform quadratic endpoint
profile, with an error quartic in the scaled time and an asymptotically
vanishing quadratic error. Either sign of its coefficient is realizable. -/
theorem exists_lanford_actual_scaled_endpoint_profile :
    ∃ p∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000), lanfordWeightedNewton p=p ∧
      ∃ F a ψ W U q, ∃ _B : LanfordBranchSetup (p 0) (fun n => p (n+1)) F a ψ W U q,
        ∃ (N : (ℝ→ℝ) →ₗ[ℝ] ℝ) (e : WienerCoeffs) (lam : ℝ),
          (7:ℝ)/2≤lam ∧ e 0≠0 ∧ FeigenbaumMapNormalData F (realFeigenbaumCantor F a) N 4 ∧
          ∀ dir : ℝ, dir≠0 →
            ∃ ψ' W' U' : ℝ→ℝ,
              SquarePushforwardChart F ψ' W' U' (-a) 1 ∧ TangencyRightBranch F ψ' a ∧
              ∃ (g : ℝ[X]) (b P : ℝ→ℝ) (Φ : ℝ→ℝ→ℝ),
                let v := fun x => g.eval x
                PositiveOddDirection F ψ' (Icc (-a) 1) v b ∧
                AnalyticOnNhd ℝ b (Icc (-a) 1) ∧
                PositiveVelocityFlow (v-b) (-a) 1 P Φ ∧ AnalyticQuadraticConjugateData F v b Φ ∧
                let G := oddQuadraticConjugate F v Φ
                let c := (-(e 0/10))*N (familySecondTimeJet G)
                0 < dir*c ∧
                ∃ β>0, ∃ K≥0, ∀ ε>0, ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ|≤β →
                  let t := τ*((Real.sqrt lam)⁻¹)^n
                  |finiteNormalizedTimeReturn G n t 1-(F 1+(τ^2/2)*c)|≤K*τ^4+ε*τ^2 := by
  obtain ⟨p,hp,hFix,F,a,ψ,W,U,q,B,N,L,ell,e,lam,hLam,hLv,hHead,hAv,hStable,
    hN,_,hAgree,_,_,hFamilies⟩ := exists_lanford_actual_signed_analytic_tangency
  let HB := lanford_enclosure_of_weighted_dist (Metric.mem_ball.mp hp).le
  have hFixed := B.fixed_equation_of_weighted_fixed (Metric.mem_ball.mp hp).le hFix
  have hlam : 0<lam := by linarith only [hLam]
  have hBig : (99:ℝ)/100 < lam := by linarith only [hLam]
  have hLam' : 1<lam := by linarith only [hLam]
  obtain ⟨D,hD,hDpow⟩ := hStable (99/100) (by norm_num)
  obtain ⟨B₄,hB₄,hB₄pow⟩ := @full_iterate_growth_of_stable (CompletedOldRealJets 4)
    (completedOldRealJetSubmodule 4).normedAddCommGroup (completedOldRealJets_normedSpace 4)
    (B.realJetLinearReturn 4) L (oldCoeffJetLinear e) lam (99/100) D hlam
    ⟨by norm_num,hBig.le⟩ (by linarith only [hD]) hLv hAv hDpow
  obtain ⟨B₃,hB₃,hB₃pow⟩ := B.real_third_jet_power_growth HB (by linarith only [hLam])
    (by linarith only [hB₄]) hB₄pow
  refine ⟨p,hp,hFix,F,a,ψ,W,U,q,B,N,e,lam,hLam,hHead,hN,fun dir hdir => ?_⟩
  obtain ⟨W',ψ',U',C',R',g,b,P,Φ,hDir,hBA,hFlow,hD',hSign⟩ :=
    hFamilies (dir*(-(e 0/10))) (mul_ne_zero hdir (neg_ne_zero.mpr (div_ne_zero hHead (by norm_num))))
  let G := oddQuadraticConjugate F (fun x => g.eval x) Φ
  let c := (-(e 0/10))*N (familySecondTimeJet G)
  let cN := fun n => familySecondTimeJet (finiteNormalizedTimeReturn G n) 1 /lam^n
  let r := (Real.sqrt lam)⁻¹
  have hPos : 0<dir*c := by
    change 0 < dir*((-(e 0/10))*N (familySecondTimeJet G))
    rw [← mul_assoc]
    exact hSign
  have hS : 1<Real.sqrt lam := by
    nlinarith only [Real.sq_sqrt hlam.le,Real.sqrt_nonneg lam,hLam]
  have hr : r∈Ico (0:ℝ) 1 :=
    ⟨inv_nonneg.mpr (Real.sqrt_nonneg _),(inv_lt_one₀ (zero_lt_one.trans hS)).2 hS⟩
  have hc : Tendsto cN atTop (𝓝 c) :=
    B.signed_family_endpoint_acceleration_limit hFixed hD' hDir.smooth_v hDir.smooth_b N hN L e
      hBig hLv hAv ⟨D,hDpow⟩ hAgree
  obtain ⟨β,hβ,K,hK,M,hM,hApprox⟩ := B.signed_scaled_endpoint_quartic_comparison HB hFixed hD'
    hDir.smooth_v hDir.smooth_b hLam' hB₃ hB₃pow
  exact ⟨ψ',W',U',C',R',g,b,P,Φ,hDir,hBA,hFlow,hD',hPos,β,hβ,K,hK,
    scaled_endpoint_comparison_with_limit (fun n τ => finiteNormalizedTimeReturn G n (τ*r^n) 1)
      cN hβ.le hM hr hc hApprox⟩

#print axioms scaled_endpoint_comparison_with_limit
#print axioms exists_lanford_actual_scaled_endpoint_profile
end
end FeigenbaumTangency
