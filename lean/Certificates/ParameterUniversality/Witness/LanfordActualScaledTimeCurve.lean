import Witness.LanfordCompletedTimeCurve
import Witness.LanfordScaledTimeSeed

namespace FeigenbaumTangency
open Set Function Filter Polynomial
open scoped Topology
noncomputable section

/-- The family with prescribed endpoint acceleration has a smooth completed
time curve, and its true initial perturbation converges on the quadratic time
scale after multiplication by the expanding power. -/
theorem exists_lanford_actual_scaled_time_curve :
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
                ∃ (Z : ℝ → CompletedOldRealJets 4) (h : oldSmoothEvenDirections) (M : ℝ),
                  ContDiff ℝ shapeSmoothOrder (fun t => (Z t : OldRealFullJets 4)) ∧ Z 0=0 ∧
                  deriv (fun t => (Z t : OldRealFullJets 4)) 0=0 ∧
                  deriv (deriv (fun t => (Z t : OldRealFullJets 4))) 0=oldRealJetDense 4 h ∧ 0≤M ∧
                  (∀ᶠ t in 𝓝 (0:ℝ), ∃ f : oldSmoothEvenDirections, Z t=oldRealJetDense 4 f ∧
                    EqOn f.val (fun x => normalizeCriticalValue (G t) x-F x) (Icc (-1) 1)) ∧
                  EqOn h.val (normalizedMapTangent F (familySecondTimeJet G)) (Icc (-1) 1) ∧
                  (∀ t : ℝ, |t|≤1 → ‖Z t-(t^2/2) • oldRealJetDense 4 h‖≤M*|t|^3) ∧
                  (∀ τ : ℝ, Tendsto (fun n : ℕ => lam^n • Z (τ*((Real.sqrt lam)⁻¹)^n))
                    atTop (𝓝 ((τ^2/2) • oldRealJetDense 4 h))) := by
  obtain ⟨p,hp,hFix,F,a,ψ,W,U,q,B,N,e,lam,hLam,he,hN,hFamilies⟩ :=
    exists_lanford_signed_endpoint_acceleration
  refine ⟨p,hp,hFix,F,a,ψ,W,U,q,B,N,e,lam,hLam,he,hN,fun dir hdir => ?_⟩
  obtain ⟨ψ',W',U',C',R',g,b,P,Φ,hDir,hBA,hFlow,hD,hPos,hLimit,_,_⟩ := hFamilies dir hdir
  obtain ⟨Z,h,M,hSmooth,h0,h1,h2,hM,hEq,hJet,hR⟩ :=
    B.signed_family_completed_time_curve hD 4
  refine ⟨ψ',W',U',C',R',g,b,P,Φ,hDir,hBA,hFlow,hD,hPos,hLimit,
    Z,h,M,hSmooth,h0,h1,h2,hM,hEq,hJet,hR,fun τ => ?_⟩
  exact @quadratic_seed_tendsto_at_scaled_times (CompletedOldRealJets 4)
    (completedOldRealJetSubmodule 4).normedAddCommGroup (completedOldRealJets_normedSpace 4)
    Z (oldRealJetDense 4 h) M lam (by linarith only [hLam]) hR τ

#print axioms exists_lanford_actual_scaled_time_curve
end
end FeigenbaumTangency
