import Witness.LanfordRealSpectralComparison
import Witness.LanfordSpectralNormal

namespace FeigenbaumTangency
open Set Filter Function
open scoped Topology
noncomputable section

private theorem lanfordOldJet_expanding_nonzero {p e : WienerCoeffs} {lam : ℝ}
    (hp : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000))
    (hlam : (7:ℝ)/2≤lam) (he : e≠0)
    (hAe : lanfordReturnDerivative p e=lam • e) :
    oldCoeffJetLinear e≠0 := by
  have hHead := lanford_expanding_vector_head_ne_zero hp hlam he hAe
  intro h0
  let x : OldRealInterval := ⟨1,by norm_num⟩
  have h := congrArg (fun z : CompletedOldRealJets 4 => ((z:OldRealFullJets 4) 0) x) h0
  change iteratedDeriv 0 (oldCoeffSmoothDirection e).val 1=0 at h
  rw [iteratedDeriv_zero,oldCoeffSmoothDirection_eqOn e (show (1:ℝ)∈Icc (-1:ℝ) 1 by norm_num),
    oldCoeffDirection_one] at h
  exact hHead (by linarith only [h])

/-- The actual fixed point has a simple real expanding
eigenvalue and a bounded left normal in the completed
smooth jet norm. The normal agrees with the analytic
left eigenfunctional on every coefficient direction. -/
theorem exists_lanford_real_simple_expanding_normal :
    ∃ p∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000), lanfordWeightedNewton p=p ∧
      ∃ F a ψ W U q, ∃ B : LanfordBranchSetup (p 0) (fun n => p (n+1)) F a ψ W U q,
        ∃ (lam : ℝ) (ell : WienerCoeffs→L[ℝ] ℝ) (e : WienerCoeffs)
          (L : CompletedOldRealJets 4→L[ℝ] ℝ),
          (7:ℝ)/2≤lam ∧ ell e=1 ∧ lanfordReturnDerivative p e=lam • e ∧
          (∀ w, ell w=0 → ∀ n : ℕ, ‖((lanfordReturnDerivative p)^[n]) w‖≤
            ((7:ℝ)/5)*(((49:ℝ)/50)^n)*‖w‖) ∧
          L (oldCoeffJetLinear e)=1 ∧
          (∀ v, L (oldCoeffJetLinear v)=ell v) ∧
          (∀ z, L (B.realJetLinearReturn 4 z)=lam*L z) ∧
          (∀ z, B.realJetLinearReturn 4 z=lam • z ↔ z=(L z) • oldCoeffJetLinear e) ∧
          (∀ z, L z=0 ↔ ∃ y : CompletedOldRealJets 4, lam • y-B.realJetLinearReturn 4 y=z) ∧
          (∀ μ : ℝ, (49:ℝ)/50 < |μ| → μ≠lam →
            ∃ R : CompletedOldRealJets 4→L[ℝ] CompletedOldRealJets 4,
              (∀ x, R (μ • x-B.realJetLinearReturn 4 x)=x) ∧
              (∀ x, μ • R x-B.realJetLinearReturn 4 (R x)=x)) := by
  obtain ⟨p,hp,hFix,F,a,ψ,W,U,q,B,_,_⟩ := exists_lanford_real_fixed_point_certified
  have hpB : p∈Metric.closedBall lanfordWeightedCenter ((6:ℝ)/10000) :=
    Metric.mem_closedBall.mpr hp
  have hpO := lanford_certified_fixed_point_mem_open_ball hpB hFix
  have hH := lanford_enclosure_of_weighted_dist hp
  obtain ⟨ell,e,lam,hLam,he,_,hAe,hL,_,hPow⟩ := lanfordReturn_derivative_hyperbolic hpB
  have he0 : e≠0 := by
    intro h
    rw [h,map_zero] at he
    exact zero_ne_one he
  let X := CompletedOldRealJets 4
  let A : X→L[ℝ] X := B.realJetLinearReturn 4
  let v := oldCoeffJetLinear e
  have hv : v≠0 := lanfordOldJet_expanding_nonzero hpB hLam he0 hAe
  have hvEig : A v=lam • v := by
    change B.realJetLinearReturn 4 (oldCoeffJetLinear e)=lam • oldCoeffJetLinear e
    rw [B.realJetLinearReturn_intertwines_coefficient hpO,hAe,map_smul]
  have hLamPos : 0<lam := by linarith only [hLam]
  have hLamA : (3:ℝ)/5 < |lam| := by rw [abs_of_pos hLamPos]; linarith only [hLam]
  have hLamC : (49:ℝ)/50 < |lam| := by rw [abs_of_pos hLamPos]; linarith only [hLam]
  have hNotOnto : ¬ Function.Surjective (fun x : X => lam • x-A x) := by
    rcases B.realJetLinearReturn_eigen_or_inverse hH hLamA with h | ⟨R,hLeft,hRight⟩
    · exact h.2
    · exfalso
      have h := hLeft v
      change R (lam • v-A v)=v at h
      have hz : lam • v-lam • v=(0:X) := by
        apply Subtype.ext
        change lam • (v:OldRealFullJets 4)-lam • (v:OldRealFullJets 4)=0
        exact sub_self _
      have hR0 : R (0:X)=0 := R.map_zero
      rw [hvEig,hz,hR0] at h
      exact hv h.symm
  have hHit (w : WienerCoeffs) (hw : ell w=0) : ∃ x : X, lam • x-A x=oldCoeffJetLinear w := by
    obtain ⟨z,hz⟩ := (residual_coefficient_range_of_power_decay (by norm_num) (by norm_num)
      he hAe hL hPow hLamC w).mpr (fun _ => hw)
    refine ⟨oldCoeffJetLinear z,?_⟩
    change lam • oldCoeffJetLinear z-B.realJetLinearReturn 4 (oldCoeffJetLinear z)=oldCoeffJetLinear w
    rw [B.realJetResidual_intertwines_coefficient hpO,hz]
  obtain ⟨L,hLv,hAgree,hLA,hRange⟩ :=
    @bounded_left_normal_of_dense_stable_residual X WienerCoeffs
      (completedOldRealJetSubmodule 4).normedAddCommGroup (completedOldRealJets_normedSpace 4)
      inferInstance inferInstance A oldCoeffJetLinear oldCoeffJetLinear_denseRange
      ell.toLinearMap e he lam (B.realJetLinearReturn_reverse_residual_closed_range hH hLamA)
      hNotOnto hHit
  obtain ⟨Q,K,hSplit,hQ,hK,_⟩ := B.realJetLinearReturn_contract_plus_compact hH
  have hSimple := @real_eigenline_eq_of_codim_one_residual X
    (completedOldRealJetSubmodule 4).normedAddCommGroup (completedOldRealJets_normedSpace 4)
    (by exact completedOldRealJets_completeSpace 4)
    A Q K hSplit hK (3/5) lam (by norm_num) hQ hLamA L v hLv hvEig (fun y hy => (hRange y).mp hy)
  refine ⟨p,hpO,hFix,F,a,ψ,W,U,q,B,lam,ell,e,L,hLam,he,hAe,hPow,hLv,hAgree,hLA,hSimple,hRange,?_⟩
  intro μ hμ hμl
  apply B.realJet_inverse_from_coefficient_surjectivity hpO (lt_trans (by norm_num) hμ)
  intro w
  exact (residual_coefficient_range_of_power_decay (by norm_num) (by norm_num)
    he hAe hL hPow hμ w).mpr (fun h => (hμl h).elim)

#print axioms exists_lanford_real_simple_expanding_normal
end
end FeigenbaumTangency
