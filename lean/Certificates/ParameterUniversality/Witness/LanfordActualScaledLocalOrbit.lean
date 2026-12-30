import Witness.LanfordScaledLocalOrbit
import Witness.LanfordCompletedTimeCurve

namespace FeigenbaumTangency
open Set Function Filter Polynomial
open scoped Topology
noncomputable section

private theorem input_quadratic_norm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Z : ℝ→X} {h : X} {C t : ℝ} (hC : 0≤C) (ht : |t|≤1)
    (hR : ‖Z t-(t^2/2) • h‖≤C*|t|^3) :
    ‖Z t‖≤(‖h‖/2+C)*t^2 := by
  have h₁ := norm_add_le (Z t-(t^2/2) • h) ((t^2/2) • h)
  rw [sub_add_cancel] at h₁
  have h₂ : C*|t|^3≤C*t^2 := by
    rw [←sq_abs t,pow_succ]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _) ht) hC
  refine h₁.trans ((add_le_add (hR.trans h₂) le_rfl).trans_eq ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sq_nonneg t) (by norm_num))]
  ring

/-- Uniform local control of the actual normalized time family at
t = τ λ^{-n/2} through all n renormalizations, for small fixed |τ|. -/
theorem LanfordBranchSetup.signed_family_stays_local_at_scaled_time
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U v b : ℝ→ℝ} {a q : ℝ} {Φ : ℝ→ℝ→ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (HB : LanfordCoefficientEnclosure u ν)
    (hFix : EqOn (normalizedRealReturn F) F (Icc (-1:ℝ) 1))
    (D : AnalyticQuadraticConjugateData F v b Φ)
    {lam P : ℝ} (hLam : 1<lam) (hP₀ : 1≤P)
    (hP : ∀ x : CompletedOldRealJets 3, ∀ n : ℕ,
      ‖((B.realJetLinearReturn 3)^[n]) x‖≤P*lam^n*‖x‖) :
    ∃ β>0, ∃ C≥0, ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ|≤β →
      let t := τ*((Real.sqrt lam)⁻¹)^n
      ∃ w : ℕ → oldSmoothEvenDirections,
        ∀ k≤n,
          EqOn (finiteNormalizedTimeReturn (oddQuadraticConjugate F v Φ) k t) (F+(w k).val)
            (Icc (-1:ℝ) 1) ∧ oldDirectionJetNorm 4 (w k)≤C*lam^k*t^2 ∧
          finiteNormalizedTimeReturn (oddQuadraticConjugate F v Φ) k t 1 < 0 ∧
          minimalPeriod (oddQuadraticConjugate F v Φ t) 0 ≠ 2^(k+1) ∧
          oldDirectionJetNorm 4 (w k)≤(1:ℝ)/10 := by
  obtain ⟨σ,hσ,C,hC,hOrb⟩ := B.real_adapted_scaled_orbit HB hFix hLam hP₀ hP
  obtain ⟨Z,h,M,_,_,_,_,hM,hEq,_,hRem⟩ := B.signed_family_completed_time_curve D 4
  let Q := ‖oldRealJetDense 4 h‖/2+M
  have hQ : 0≤Q := by dsimp [Q]; positivity
  have hQp : 0<Q+1 := by linarith only [hQ]
  let B₀ := C*Q
  have hB₀ : 0≤B₀ := mul_nonneg (by linarith only [hC]) hQ
  have hB₀p : 0<B₀+1 := by linarith only [hB₀]
  let β := min 1 (min (Real.sqrt (σ/(Q+1))) (Real.sqrt ((1/10)/(B₀+1))))
  have hβ : 0<β := lt_min zero_lt_one (lt_min (Real.sqrt_pos.2 (div_pos hσ hQp))
    (Real.sqrt_pos.2 (div_pos (by norm_num) hB₀p)))
  let r := (Real.sqrt lam)⁻¹
  have hlam : 0<lam := by linarith only [hLam]
  have hS : 1<Real.sqrt lam := by
    nlinarith only [Real.sq_sqrt hlam.le,Real.sqrt_nonneg lam,hLam]
  have hr0 : 0<r := inv_pos.mpr (zero_lt_one.trans hS)
  have hr1 : r<1 := (inv_lt_one₀ (zero_lt_one.trans hS)).2 hS
  have hrT : Tendsto (fun n : ℕ => r^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rwa [abs_of_pos hr0])
  let G := oddQuadraticConjugate F v Φ
  have hG0 := D.jet 0 (by norm_num)
  have hNzero : ∀ᶠ t in 𝓝 (0:ℝ), G t 0≠0 := by
    have hC : ContinuousAt (fun t => G t 0) 0 := hG0.analytic.continuousAt
    have h0 : G 0 0=1 := hG0.value.trans B.branch.critical_value
    have hm : ({0}:Set ℝ)ᶜ ∈ 𝓝 (G 0 0) := isClosed_singleton.isOpen_compl.mem_nhds (by simp [h0])
    exact hC.tendsto.eventually hm
  obtain ⟨δ,hδ,hδEq⟩ := Metric.mem_nhds_iff.mp (hEq.and hNzero)
  have hUnit : lam*r^2=1 := by
    dsimp only [r]
    rw [inv_pow,Real.sq_sqrt hlam.le,mul_inv_cancel₀ hlam.ne']
  have hScale (n : ℕ) : lam^n*(r^n)^2=1 := by
    rw [pow_right_comm r n 2,←mul_pow,hUnit,one_pow]
  refine ⟨β,hβ,C*Q,mul_nonneg (by linarith only [hC]) hQ,?_⟩
  filter_upwards [hrT.eventually (gt_mem_nhds (lt_min hδ zero_lt_one))] with n hn
  intro τ hτ
  let t := τ*r^n
  have ht : |t|≤r^n := by
    change |τ*r^n|≤_
    rw [abs_mul,abs_of_nonneg (pow_nonneg hr0.le _)]
    exact mul_le_of_le_one_left (pow_nonneg hr0.le _) (hτ.trans (min_le_left _ _))
  have htd : t∈Metric.ball 0 δ := by
    rw [Metric.mem_ball,dist_zero_right,Real.norm_eq_abs]
    exact ht.trans_lt (hn.trans_le (min_le_left _ _))
  have ht1 : |t|≤1 := ht.trans (hn.le.trans (min_le_right _ _))
  obtain ⟨⟨f,hf,hfEq⟩,hNz⟩ := hδEq htd
  have hNorm : oldDirectionJetNorm 4 f≤Q*t^2 := by
    change ‖oldRealJetDense 4 f‖≤_
    rw [←hf]
    exact @input_quadratic_norm (CompletedOldRealJets 4)
      (completedOldRealJetSubmodule 4).normedAddCommGroup (completedOldRealJets_normedSpace 4)
      Z (oldRealJetDense 4 h) M t hM ht1 (hRem t ht1)
  have hτ₂ : τ^2≤σ/(Q+1) := by
    rw [←sq_abs τ,←Real.sq_sqrt (div_nonneg hσ.le hQp.le)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hτ.trans ((min_le_right _ _).trans (min_le_left _ _))) 2
  have hQτ : Q*τ^2≤σ := by
    calc
      _ ≤ (Q+1)*τ^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ ≤ (Q+1)*(σ/(Q+1)) := mul_le_mul_of_nonneg_left hτ₂ hQp.le
      _ = _ := by rw [mul_comm,div_mul_cancel₀ _ hQp.ne']
  have hSmall : lam^n*oldDirectionJetNorm 4 f≤σ := by
    apply (mul_le_mul_of_nonneg_left hNorm (pow_nonneg hlam.le _)).trans
    have he : lam^n*(Q*t^2)=Q*τ^2 := by
      dsimp only [t]
      calc
        _ = Q*τ^2*(lam^n*(r^n)^2) := by ring
        _ = _ := by rw [hScale,mul_one]
    rwa [he]
  have hIn : EqOn (normalizeCriticalValue (G t)) (F+f.val) (Icc (-1:ℝ) 1) := by
    intro x hx
    have he := hfEq hx
    change normalizeCriticalValue (G t) x=F x+f.val x
    linarith only [he]
  obtain ⟨w,_,hw⟩ := hOrb (normalizeCriticalValue (G t)) f hIn n hSmall
  have hτ₃ : τ^2≤(1/10)/(B₀+1) := by
    rw [←sq_abs τ,←Real.sq_sqrt (div_nonneg (by norm_num : (0:ℝ)≤1/10) hB₀p.le)]
    exact pow_le_pow_left₀ (abs_nonneg _)
      (hτ.trans ((min_le_right _ _).trans (min_le_right _ _))) 2
  have hQτ' : B₀*τ^2≤(1:ℝ)/10 := by
    calc
      _ ≤ (B₀+1)*τ^2 := mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
      _ ≤ (B₀+1)*((1/10)/(B₀+1)) := mul_le_mul_of_nonneg_left hτ₃ hB₀p.le
      _ = _ := by rw [mul_comm,div_mul_cancel₀ _ hB₀p.ne']
  refine ⟨w,fun k hk => ?_⟩
  have hReturn : EqOn (finiteNormalizedTimeReturn G k t) (F+(w k).val) (Icc (-1:ℝ) 1) :=
    (hw k hk).1
  have hBound : oldDirectionJetNorm 4 (w k)≤C*Q*lam^k*t^2 :=
    ((hw k hk).2.trans (mul_le_mul_of_nonneg_left hNorm
      (mul_nonneg (by linarith only [hC]) (pow_nonneg hlam.le _)))).trans_eq (by ring)
  have hMild : oldDirectionJetNorm 4 (w k)≤(1:ℝ)/10 := by
    apply hBound.trans
    change B₀*lam^k*t^2≤_
    have he : B₀*lam^n*t^2=B₀*τ^2 := by
      dsimp only [t]
      calc
        _ = B₀*τ^2*(lam^n*(r^n)^2) := by ring
        _ = _ := by rw [hScale,mul_one]
    calc
      _ ≤ B₀*lam^n*t^2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_right_mono₀ hLam.le hk) hB₀) (sq_nonneg _)
      _ ≤ _ := he.symm ▸ hQτ'
  have h1 : (1:ℝ)∈Icc (-1) 1 := by norm_num
  have hWk : |(w k).val 1|≤(1:ℝ)/10 := by
    have hh := oldDirectionJetNorm_bound 4 (w k) 0 (Nat.zero_le _) 1 h1
    rw [iteratedDeriv_zero] at hh
    exact hh.trans hMild
  have hEnd : finiteNormalizedTimeReturn G k t 1<0 := by
    have hh := hReturn h1
    change finiteNormalizedTimeReturn G k t 1=F 1+(w k).val 1 at hh
    rw [hh,B.branch.right_endpoint]
    linarith only [(abs_le.mp hWk).2,B.scale_interval.1]
  have hNo : minimalPeriod (G t) 0 ≠ 2^(k+1) := by
    intro hPer
    exact hEnd.ne ((exact_dyadic_center_iff_critically_normalized_endpoint hNz k).1 hPer).2
  exact ⟨hReturn,hBound,hEnd,hNo,hMild⟩

/-- On the actual certified signed family, every sufficiently small
scaled time has all n normalized returns in the local chart. -/
theorem exists_lanford_actual_scaled_local_returns :
    ∃ p∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000), lanfordWeightedNewton p=p ∧
      ∃ F a ψ W U q, ∃ _B : LanfordBranchSetup (p 0) (fun n => p (n+1)) F a ψ W U q,
        ∃ (N : (ℝ→ℝ) →ₗ[ℝ] ℝ) (lam : ℝ),
          (7:ℝ)/2≤lam ∧ FeigenbaumMapNormalData F (realFeigenbaumCantor F a) N 4 ∧
          ∀ d : ℝ, d≠0 →
            ∃ ψ' W' U' : ℝ→ℝ,
              SquarePushforwardChart F ψ' W' U' (-a) 1 ∧ TangencyRightBranch F ψ' a ∧
              ∃ (g : ℝ[X]) (b P : ℝ→ℝ) (Φ : ℝ→ℝ→ℝ),
                let v := fun x => g.eval x
                PositiveOddDirection F ψ' (Icc (-a) 1) v b ∧
                AnalyticOnNhd ℝ b (Icc (-a) 1) ∧
                PositiveVelocityFlow (v-b) (-a) 1 P Φ ∧ AnalyticQuadraticConjugateData F v b Φ ∧
                let G := oddQuadraticConjugate F v Φ
                0 < d*N (familySecondTimeJet G) ∧
                ∃ β>0, ∃ C≥0, ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ|≤β →
                  let t := τ*((Real.sqrt lam)⁻¹)^n
                  ∃ w : ℕ → oldSmoothEvenDirections,
                    ∀ k≤n,
                      EqOn (finiteNormalizedTimeReturn G k t) (F+(w k).val) (Icc (-1:ℝ) 1) ∧
                      oldDirectionJetNorm 4 (w k)≤C*lam^k*t^2 ∧
                      finiteNormalizedTimeReturn G k t 1 < 0 ∧
                      minimalPeriod (G t) 0 ≠ 2^(k+1) ∧
                      oldDirectionJetNorm 4 (w k)≤(1:ℝ)/10 := by
  obtain ⟨p,hp,hFix,F,a,ψ,W,U,q,B,N,L,ell,e,lam,hLam,hLv,_,hAv,hStable,
    hN,_,_,_,_,hFamilies⟩ := exists_lanford_actual_signed_analytic_tangency
  let HB := lanford_enclosure_of_weighted_dist (Metric.mem_ball.mp hp).le
  have hF := B.normalized_return_fixed_of_equation
    (B.fixed_equation_of_weighted_fixed (Metric.mem_ball.mp hp).le hFix)
  have hlam : 0<lam := by linarith only [hLam]
  obtain ⟨D,hD,hDpow⟩ := hStable (99/100) (by norm_num)
  obtain ⟨K,hK,hKpow⟩ := @full_iterate_growth_of_stable (CompletedOldRealJets 4)
    (completedOldRealJetSubmodule 4).normedAddCommGroup (completedOldRealJets_normedSpace 4)
    (B.realJetLinearReturn 4) L (oldCoeffJetLinear e) lam (99/100) D hlam
    ⟨by norm_num,by linarith only [hLam]⟩ (by linarith only [hD]) hLv hAv hDpow
  obtain ⟨P,hP,hPpow⟩ := B.real_third_jet_power_growth HB (by linarith only [hLam])
    (by linarith only [hK]) hKpow
  refine ⟨p,hp,hFix,F,a,ψ,W,U,q,B,N,lam,hLam,hN,fun d hd => ?_⟩
  obtain ⟨W',ψ',U',C',R',g,b,A,Φ,hDir,hBA,hFlow,hD',hSign⟩ := hFamilies d hd
  exact ⟨ψ',W',U',C',R',g,b,A,Φ,hDir,hBA,hFlow,hD',hSign,
    B.signed_family_stays_local_at_scaled_time HB hF hD' (by linarith only [hLam]) hP hPpow⟩

#print axioms LanfordBranchSetup.signed_family_stays_local_at_scaled_time
#print axioms exists_lanford_actual_scaled_local_returns
end
end FeigenbaumTangency
