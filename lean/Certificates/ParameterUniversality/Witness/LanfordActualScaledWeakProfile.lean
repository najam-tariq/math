import Witness.LanfordWeakJetProjection

namespace FeigenbaumTangency
open Set Function Filter Polynomial
open scoped Topology
noncomputable section

private theorem weak_profile_combine {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {x y p : X} {τ E ε : ℝ} (hE : ‖x-(τ^2/2) • y‖≤E) (he : ‖y-p‖≤ε) :
    ‖x-(τ^2/2) • p‖≤E+(ε/2)*τ^2 := by
  have hEq : x-(τ^2/2) • p = (x-(τ^2/2) • y)+(τ^2/2) • (y-p) := by
    rw [smul_sub]
    abel
  rw [hEq]
  refine (norm_add_le _ _).trans (add_le_add hE ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (sq_nonneg _) (by norm_num))]
  exact (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq (by ring)

/-- The actual depth-n normalized return is approximated in the full
third-jet norm by the quadratic displacement along the expanding vector,
with a uniformly quartic error in the scaled time. -/
theorem LanfordBranchSetup.signed_scaled_weak_expanding_profile
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U v b : ℝ→ℝ} {a q : ℝ} {Φ : ℝ→ℝ→ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (HB : LanfordCoefficientEnclosure u ν)
    (hFix : EqOn (normalizedRealReturn F) F (Icc (-1:ℝ) 1))
    (D : AnalyticQuadraticConjugateData F v b Φ)
    (N : (ℝ→ℝ)→ₗ[ℝ] ℝ) (hN : FeigenbaumMapNormalData F (realFeigenbaumCantor F a) N 4)
    (L : CompletedOldRealJets 4→L[ℝ] ℝ) (v₄ : CompletedOldRealJets 4)
    {lam P : ℝ} (hLam : 1<lam) (hP₀ : 1≤P)
    (hP : ∀ x : CompletedOldRealJets 3, ∀ k : ℕ,
      ‖((B.realJetLinearReturn 3)^[k]) x‖≤P*lam^k*‖x‖)
    (hLv : L v₄=1) (hAv : B.realJetLinearReturn 4 v₄=lam • v₄)
    (hPow : ∃ C : ℝ, ∀ z : CompletedOldRealJets 4, L z=0 → ∀ n : ℕ,
      ‖((B.realJetLinearReturn 4)^[n]) z‖≤C*((99:ℝ)/100)^n*‖z‖)
    (hAgree : ∀ h : oldSmoothEvenDirections, N h.val=L (oldRealJetDense 4 h)) :
    let G := oddQuadraticConjugate F v Φ
    let p := N (familySecondTimeJet G) • oldJetDrop43 v₄
    ∃ β>0, ∃ K≥0, ∀ ε>0, ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ|≤β →
      let t := τ*((Real.sqrt lam)⁻¹)^n
      ∃ w : oldSmoothEvenDirections,
        EqOn (finiteNormalizedTimeReturn G n t) (F+w.val) (Icc (-1:ℝ) 1) ∧
        ‖oldRealJetDense 3 w-(τ^2/2) • p‖≤K*τ^4+ε*τ^2 := by
  let G := oddQuadraticConjugate F v Φ
  let p := N (familySecondTimeJet G) • oldJetDrop43 v₄
  let r := (Real.sqrt lam)⁻¹
  have hlam : 0<lam := by linarith only [hLam]
  have hBig : (99:ℝ)/100<lam := by linarith only [hLam]
  have hS : 1<Real.sqrt lam := by nlinarith only [Real.sq_sqrt hlam.le,Real.sqrt_nonneg lam,hLam]
  have hrp : 0≤r := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hr1 : r<1 := (inv_lt_one₀ (zero_lt_one.trans hS)).2 hS
  have hrT : Tendsto (fun n : ℕ => r^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rwa [abs_of_nonneg hrp])
  have hUnit : lam*r^2=1 := by
    dsimp only [r]
    rw [inv_pow,Real.sq_sqrt hlam.le,mul_inv_cancel₀ hlam.ne']
  have hScale (n : ℕ) : lam^n*(r^n)^2=1 := by
    rw [pow_right_comm r n 2,←mul_pow,hUnit,one_pow]
  obtain ⟨β,hβ,K,hK,M,hM,h,hJet,hCmp⟩ :=
    B.signed_scaled_weak_quadratic_comparison HB hFix D hLam hP₀ hP
  let y := fun n : ℕ => (lam^n)⁻¹ • ((B.realJetLinearReturn 3)^[n]) (oldRealJetDense 3 h)
  have hLx : L (oldRealJetDense 4 h)= N (familySecondTimeJet G) := by
    rw [←hAgree h,hN.interval_local _ _ hJet,hN.normalizedMapTangent_pairing]
  have hy : Tendsto y atTop (𝓝 p) := by
    have hy' := B.real_scaled_third_tangent_limit L v₄ hBig hLv hAv hPow (oldRealJetDense 4 h)
    rw [oldJetDrop43_dense,hLx] at hy'
    exact hy'
  refine ⟨β,hβ,K,hK,fun ε hε => ?_⟩
  have hm : Tendsto (fun n : ℕ => M*β*r^n) atTop (𝓝 (0:ℝ)) := by
    simpa only [mul_zero] using hrT.const_mul (M*β)
  filter_upwards [hCmp,hy.eventually (Metric.ball_mem_nhds p hε),
    hm.eventually (gt_mem_nhds (half_pos hε))] with n hn hY hm'
  intro τ hτ
  let t := τ*r^n
  obtain ⟨w,hw⟩ := hn τ hτ
  obtain ⟨heq,hNorm⟩ := hw n le_rfl
  have hCubic : lam^n*|t|^3=|τ|^3*r^n := by
    dsimp only [t]
    rw [abs_mul,abs_of_nonneg (pow_nonneg hrp _)]
    calc
      _ = |τ|^3*(lam^n*(r^n)^2)*r^n := by ring
      _ = _ := by rw [hScale,mul_one]
  have hQuartic : (lam^n)^2*t^4=τ^4 := by
    dsimp only [t]
    calc
      _ = τ^4*(lam^n*(r^n)^2)^2 := by ring
      _ = _ := by rw [hScale,one_pow,mul_one]
  have hT : t^2*lam^n=τ^2 := by
    dsimp only [t]
    calc
      _ = τ^2*(lam^n*(r^n)^2) := by ring
      _ = _ := by rw [hScale,mul_one]
  have ht : t^2 = τ^2/lam^n := (eq_div_iff (pow_ne_zero _ hlam.ne')).2 hT
  have hCoeff : (t^2/2) • ((B.realJetLinearReturn 3)^[n]) (oldRealJetDense 3 h) =
      (τ^2/2) • y n := by
    apply Subtype.ext
    change (t^2/2) • (((B.realJetLinearReturn 3)^[n]) (oldRealJetDense 3 h):OldRealFullJets 3) =
      (τ^2/2) • ((lam^n)⁻¹ • (((B.realJetLinearReturn 3)^[n]) (oldRealJetDense 3 h):OldRealFullJets 3))
    rw [smul_smul,ht]
    congr 1
    ring
  have hW : ‖oldRealJetDense 3 (w n)-(τ^2/2) • y n‖≤K*τ^4+M*|τ|^3*r^n := by
    rw [←hCoeff]
    refine hNorm.trans_eq ?_
    calc
      _ = K*((lam^n)^2*t^4)+M*(lam^n*|t|^3) := by ring
      _ = _ := by rw [hQuartic,hCubic]; ring
  have hRem : M*|τ|^3*r^n≤(ε/2)*τ^2 := by
    calc
      _ = (M*|τ| *r^n)*τ^2 := by rw [←sq_abs τ]; ring
      _ ≤ (M*β*r^n)*τ^2 := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτ hM) (pow_nonneg hrp _)) (sq_nonneg _)
      _ ≤ _ := mul_le_mul_of_nonneg_right hm'.le (sq_nonneg _)
  have hY' : ‖y n-p‖≤ε := by
    have hh : y n∈Metric.ball p ε := hY
    change dist (y n : OldRealFullJets 3) (p : OldRealFullJets 3) < ε at hh
    rw [dist_eq_norm] at hh
    exact hh.le
  have hFinal := @weak_profile_combine (CompletedOldRealJets 3)
    (completedOldRealJetSubmodule 3).normedAddCommGroup (completedOldRealJets_normedSpace 3)
    (oldRealJetDense 3 (w n)) (y n) p τ (K*τ^4+M*|τ|^3*r^n) ε hW hY'
  refine ⟨w n,heq,hFinal.trans ?_⟩
  linarith only [hRem]

/-- The same certified signed family and expanding direction give a
uniform third-jet approximation for the actual rescaled nonlinear return. -/
theorem exists_lanford_actual_signed_scaled_weak_profile :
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
                let z := N (familySecondTimeJet G) • oldJetDrop43 (oldCoeffJetLinear e)
                0 < dir*((-(e 0/10))*N (familySecondTimeJet G)) ∧
                ∃ β>0, ∃ K≥0, ∀ ε>0, ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ|≤β →
                  let t := τ*((Real.sqrt lam)⁻¹)^n
                  ∃ w : oldSmoothEvenDirections,
                    EqOn (finiteNormalizedTimeReturn G n t) (F+w.val) (Icc (-1:ℝ) 1) ∧
                    ‖oldRealJetDense 3 w-(τ^2/2) • z‖≤K*τ^4+ε*τ^2 := by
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
  refine ⟨ψ',W',U',C',R',g,b,P,Φ,hDir,hBA,hFlow,hD',?_,?_⟩
  · rw [←mul_assoc]
    exact hSign
  · exact B.signed_scaled_weak_expanding_profile HB (B.normalized_return_fixed_of_equation hFixed)
      hD' N hN L (oldCoeffJetLinear e) hLam' hB₃ hB₃pow hLv hAv ⟨D,hDpow⟩ hAgree

#print axioms LanfordBranchSetup.signed_scaled_weak_expanding_profile
#print axioms exists_lanford_actual_signed_scaled_weak_profile
end
end FeigenbaumTangency
