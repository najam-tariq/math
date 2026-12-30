import Witness.LanfordSignedFiniteReturn
import Witness.LanfordJetRankOneLimit

namespace FeigenbaumTangency
open Set Function Filter Polynomial
open scoped Topology
noncomputable section

/-- The actual endpoint acceleration, divided by the expanding power,
converges to the unstable projection of the initial acceleration. -/
theorem LanfordBranchSetup.signed_family_endpoint_acceleration_limit
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U v b : ℝ→ℝ} {a q : ℝ} {Φ : ℝ→ℝ→ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q)
    (hFixed : ∀ x∈Icc (-1:ℝ) 1, F (F (-a*x))= -a*F x)
    (D : AnalyticQuadraticConjugateData F v b Φ)
    (hSmoothV : ContDiff ℝ shapeSmoothOrder v) (hSmoothB : ContDiff ℝ shapeSmoothOrder b)
    (N : (ℝ→ℝ) →ₗ[ℝ] ℝ) (hN : FeigenbaumMapNormalData F (realFeigenbaumCantor F a) N 4)
    (L : CompletedOldRealJets 4→L[ℝ] ℝ) (e : WienerCoeffs) {lam : ℝ}
    (hLam : (99:ℝ)/100<lam)
    (hLv : L (oldCoeffJetLinear e)=1)
    (hAv : B.realJetLinearReturn 4 (oldCoeffJetLinear e)=lam • oldCoeffJetLinear e)
    (hPow : ∃ C : ℝ, ∀ z : CompletedOldRealJets 4, L z=0 → ∀ n : ℕ,
      ‖((B.realJetLinearReturn 4)^[n]) z‖ ≤ C*((99:ℝ)/100)^n*‖z‖)
    (hAgree : ∀ h : oldSmoothEvenDirections, N h.val=L (oldRealJetDense 4 h)) :
    let G := oddQuadraticConjugate F v Φ
    Tendsto (fun n : ℕ => familySecondTimeJet (finiteNormalizedTimeReturn G n) 1 / lam^n)
      atTop (𝓝 ((-(e 0/10))*N (familySecondTimeJet G))) := by
  obtain ⟨h,hInitial,hIter⟩ := B.signed_family_acceleration_jets hFixed D hSmoothV hSmoothB
  obtain ⟨C,hC⟩ := hPow
  let A := B.realJetLinearReturn 4
  let z := oldRealJetDense 4 h
  let G := oddQuadraticConjugate F v Φ
  have hLz : L z=N (familySecondTimeJet G) := by
    change L (oldRealJetDense 4 h)=_
    rw [← hAgree h,hN.interval_local _ _ hInitial,hN.normalizedMapTangent_pairing]
  have hEval (n : ℕ) :
      oldJetEndpoint ((A^[n]) z) = familySecondTimeJet (finiteNormalizedTimeReturn G n) 1 := by
    change oldJetEndpoint (((B.realJetLinearReturn 4)^[n]) (oldRealJetDense 4 h))=_
    rw [B.realJetLinearReturn_iterate_dense_eq,oldJetEndpoint_dense]
    exact (hIter n (by norm_num)).symm
  have hT := @normalized_iterate_tendsto_rankOne (CompletedOldRealJets 4)
    (completedOldRealJetSubmodule 4).normedAddCommGroup (completedOldRealJets_normedSpace 4)
    A L (oldCoeffJetLinear e) lam (by linarith only [hLam]) hLv hAv
    C (99/100) (by norm_num) hLam hC z
  have hEv :
      (fun n : ℕ => oldJetEndpoint ((lam^n)⁻¹ • (A^[n]) z)) =
        fun n => familySecondTimeJet (finiteNormalizedTimeReturn G n) 1 / lam^n := by
    funext n
    rw [map_smul,hEval,smul_eq_mul,div_eq_mul_inv,mul_comm]
  have hLim :
      oldJetEndpoint (L z • oldCoeffJetLinear e)= (-(e 0/10))*N (familySecondTimeJet G) := by
    rw [map_smul,hLz,oldJetEndpoint_coefficient,smul_eq_mul,mul_comm]
  have hOut := (oldJetEndpoint.continuous.tendsto (L z • oldCoeffJetLinear e)).comp hT
  change Tendsto (fun n : ℕ => oldJetEndpoint ((lam^n)⁻¹ • (A^[n]) z))
    atTop (𝓝 (oldJetEndpoint (L z • oldCoeffJetLinear e))) at hOut
  rwa [hEv,hLim] at hOut

/-- At the actual certified fixed point one can prescribe either nonzero sign
of the limiting scaled endpoint acceleration, still for the same family
and exact dyadic center equation. -/
theorem exists_lanford_signed_endpoint_acceleration :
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
                Tendsto (fun n : ℕ => familySecondTimeJet (finiteNormalizedTimeReturn G n) 1 / lam^n)
                  atTop (𝓝 c) ∧
                (∀ᶠ n : ℕ in atTop, 0 < dir*familySecondTimeJet (finiteNormalizedTimeReturn G n) 1) ∧
                (∀ t : ℝ, G t 0≠0 → ∀ n : ℕ, minimalPeriod (G t) 0=2^(n+1) ↔
                    realReturnScale (G t) n≠0 ∧ finiteNormalizedTimeReturn G n t 1=0) := by
  obtain ⟨p,hp,hFix,F,a,ψ,W,U,q,B,N,L,ell,e,lam,hLam,hLv,hHead,hAv,hStable,
    hN,_,hAgree,_,_,hFamilies⟩ := exists_lanford_actual_signed_analytic_tangency
  have hFixed := B.fixed_equation_of_weighted_fixed (Metric.mem_ball.mp hp).le hFix
  obtain ⟨C,_,hC⟩ := hStable (99/100) (by norm_num)
  have hBig : (99:ℝ)/100 < lam := by linarith only [hLam]
  refine ⟨p,hp,hFix,F,a,ψ,W,U,q,B,N,e,lam,hLam,hHead,hN,fun dir hdir => ?_⟩
  obtain ⟨W',ψ',U',C',R',g,b,P,Φ,hDir,hBA,hFlow,hD,hSign⟩ :=
    hFamilies (dir*(-(e 0/10))) (mul_ne_zero hdir (neg_ne_zero.mpr (div_ne_zero hHead (by norm_num))))
  let G := oddQuadraticConjugate F (fun x => g.eval x) Φ
  let c := (-(e 0/10))*N (familySecondTimeJet G)
  have hPos : 0<dir*c := by
    change 0 < dir*((-(e 0/10))*N (familySecondTimeJet G))
    rw [← mul_assoc]
    exact hSign
  have hT : Tendsto (fun n : ℕ => familySecondTimeJet (finiteNormalizedTimeReturn G n) 1 / lam^n)
      atTop (𝓝 c) :=
    B.signed_family_endpoint_acceleration_limit hFixed hD hDir.smooth_v hDir.smooth_b N hN L e
      hBig hLv hAv ⟨C,hC⟩ hAgree
  have hEvent : ∀ᶠ n : ℕ in atTop,
      0 < dir*familySecondTimeJet (finiteNormalizedTimeReturn G n) 1 := by
    filter_upwards [(hT.const_mul dir).eventually (lt_mem_nhds hPos)] with n hn
    have h' : 0 < (dir*familySecondTimeJet (finiteNormalizedTimeReturn G n) 1)/lam^n := by
      simpa only [mul_div_assoc] using hn
    exact (div_pos_iff_of_pos_right (pow_pos (by linarith only [hLam]) n)).1 h'
  exact ⟨ψ',W',U',C',R',g,b,P,Φ,hDir,hBA,hFlow,hD,hPos,hT,hEvent,
    fun _ ht n => exact_dyadic_center_iff_critically_normalized_endpoint ht n⟩

#print axioms LanfordBranchSetup.signed_family_endpoint_acceleration_limit
#print axioms exists_lanford_signed_endpoint_acceleration
end
end FeigenbaumTangency
