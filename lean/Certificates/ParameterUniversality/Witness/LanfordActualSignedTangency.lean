import Witness.LanfordSpectralMapNormal
import Witness.LanfordStableJetPowers
import Witness.AnalyticQuadraticConjugacy

namespace FeigenbaumTangency
open Set Polynomial
noncomputable section

/-- Construct the signed quadratic analytic family at the certified Lanford
fixed point. The scalar normal agrees with the coefficient left eigenfunctional
on every analytic coefficient direction. The center realization is separate. -/
theorem exists_lanford_actual_signed_analytic_tangency :
    ∃ p∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000), lanfordWeightedNewton p=p ∧
      ∃ F a ψ W U q, ∃ B : LanfordBranchSetup (p 0) (fun n => p (n+1)) F a ψ W U q,
        ∃ (N : (ℝ→ℝ) →ₗ[ℝ] ℝ) (L : CompletedOldRealJets 4→L[ℝ] ℝ)
          (ell : WienerCoeffs→L[ℝ] ℝ) (e : WienerCoeffs) (lam : ℝ),
          (7:ℝ)/2≤lam ∧ L (oldCoeffJetLinear e)=1 ∧ e 0≠0 ∧
          B.realJetLinearReturn 4 (oldCoeffJetLinear e)=lam • oldCoeffJetLinear e ∧
          (∀ ρ : ℝ, (49:ℝ)/50<ρ → ∃ C : ℝ, 1≤C ∧
            ∀ z : CompletedOldRealJets 4, L z=0 → ∀ n : ℕ,
              ‖((B.realJetLinearReturn 4)^[n]) z‖ ≤ C*ρ^n*‖z‖) ∧
          FeigenbaumMapNormalData F (realFeigenbaumCantor F a) N 4 ∧
          Nonempty (FeigenbaumCantorOrbitData F a (realFeigenbaumCantor F a)) ∧
          (∀ h : oldSmoothEvenDirections, N h.val=L (oldRealJetDense 4 h)) ∧
          (∀ x, N (oldCoeffSmoothDirection x).val=ell x) ∧
          (∀ z, L (B.realJetLinearReturn 4 z)=lam*L z) ∧
          ∀ d : ℝ, d≠0 →
            ∃ W' ψ' U' : ℝ→ℝ,
              SquarePushforwardChart F ψ' W' U' (-a) 1 ∧ TangencyRightBranch F ψ' a ∧
              ∃ (g : ℝ[X]) (b P : ℝ→ℝ) (Φ : ℝ→ℝ→ℝ),
                let v := fun x => g.eval x
                PositiveOddDirection F ψ' (Icc (-a) 1) v b ∧
                AnalyticOnNhd ℝ b (Icc (-a) 1) ∧
                PositiveVelocityFlow (v-b) (-a) 1 P Φ ∧ AnalyticQuadraticConjugateData F v b Φ ∧
                0 < d*N (fun x => deriv (deriv (fun t => oddQuadraticConjugate F v Φ t x)) 0) := by
  obtain ⟨p,hp,hFix,F,a,ψ,W,U,q,B,lam,ell,e,L,hLam,he,hAe,hAgree,hLv,hAv,hLeft,hPow⟩ :=
    exists_lanford_completed_stable_power_bound
  have hFixed := B.fixed_equation_of_weighted_fixed (Metric.mem_ball.mp hp).le hFix
  have hFa : a<F a := by linarith only [B.scale_interval.2,B.anchor]
  have hOld (x : ℝ) (hx : x∈Icc (-a) 1) : F (F (-a*x)) = -a*F x :=
    hFixed x ⟨by linarith only [hx.1,B.branch.scale_lt_one],hx.2⟩
  obtain ⟨κ,hκ,hκ₁,hV⟩ := B.branch.exists_coding_contraction_of_slope B.chart hFa hOld B.coding_slope
  obtain ⟨D⟩ := B.branch.cantorOrbitData_of_fixed_equation B.chart hFa hOld hκ hκ₁ hV
  obtain ⟨N,hN,hNorm⟩ := B.mapNormal_of_spectral_tests hFixed D.one_mem L
    (by linarith only [hLam]) hLeft e hLv
  have hAn : AnalyticOnNhd ℝ F (Icc 0 1) :=
    B.old_analytic.mono (Icc_subset_Icc_left (by norm_num))
  have hDown (x : ℝ) (hx : x∈Ioc 0 1) : deriv F x<0 := by
    have h := B.slope x ⟨hx.1.le,hx.2⟩
    have hpos : 0 < ((194:ℝ)/100)*x := mul_pos (by norm_num) hx.1
    linarith only [h,hpos]
  have he0 : e≠0 := by
    intro h
    rw [h,map_zero] at he
    exact zero_ne_one he
  have hHead := lanford_expanding_vector_head_ne_zero (Metric.mem_ball.mp hp).le hLam he0 hAe
  refine ⟨p,hp,hFix,F,a,ψ,W,U,q,B,N,L,ell,e,lam,hLam,hLv,hHead,hAv,hPow,
    hN,⟨D⟩,hNorm,?_,hLeft,fun d hd => ?_⟩
  · intro x
    exact (hNorm (oldCoeffSmoothDirection x)).trans (hAgree x)
  · exact exists_analytic_quadratic_family_of_map_normal B.branch.scale_pos
      B.branch.scale_lt_one B.branch.smoothF hAn B.chart.evenF B.branch.critical_value
      B.branch.right_endpoint hFa B.peak hDown hN D hd

#print axioms exists_lanford_actual_signed_analytic_tangency
end
end FeigenbaumTangency
