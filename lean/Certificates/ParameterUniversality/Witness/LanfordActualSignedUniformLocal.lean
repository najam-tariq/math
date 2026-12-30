import Witness.LanfordUniformSignedPhase
import Witness.LanfordQuantitativeInversePhase
import Witness.LanfordTipControlTransport
import Witness.LanfordActualPairedPrefix

namespace FeigenbaumTangency
open Set Filter Function Polynomial
open scoped Topology
noncomputable section

private theorem coeffJet_ne_zero_at_endpoint {e : WienerCoeffs} (he : e 0 ≠ 0) :
    oldCoeffJetLinear e ≠ 0 := by
  intro hz
  let h := oldCoeffSmoothDirection e
  have hN : oldDirectionJetNorm 4 h=0 := by
    change ‖oldCoeffJetLinear e‖=0
    change ‖((oldCoeffJetLinear e : CompletedOldRealJets 4):OldRealFullJets 4)‖=0
    rw [hz,Submodule.coe_zero,norm_zero]
  have hh := oldDirectionJetNorm_bound 4 h 0 (by norm_num) 1 (by norm_num)
  rw [iteratedDeriv_zero,hN] at hh
  change |(oldCoeffSmoothDirection e).val 1| ≤ 0 at hh
  rw [oldCoeffSmoothDirection_eqOn e (by norm_num : (1:ℝ)∈Icc (-1:ℝ) 1),
    oldCoeffDirection_one,abs_neg,abs_div,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 10)] at hh
  have hAbs : |e 0| ≤ 0 := by linarith only [hh]
  exact he (abs_eq_zero.mp (le_antisymm hAbs (abs_nonneg _)))

/-- The same actual signed family has a whole matching window with
uniform convergence in the phase parameter and a locally negative prefix. -/
theorem exists_lanford_actual_signed_uniform_local_phase_and_pairs :
    ∃ p ∈ Metric.ball lanfordWeightedCenter ((6:ℝ)/10000), lanfordWeightedNewton p=p ∧
      ∃ F a ψ W U q, ∃ _B : LanfordBranchSetup (p 0) (fun n => p (n+1)) F a ψ W U q,
        ∃ (g : LanfordCertifiedPhaseGraph p) (v b P : ℝ → ℝ) (Φ : ℝ → ℝ → ℝ),
          (4669201609101:ℝ)/10^12 ≤ g.lam ∧ g.lam ≤ (4669201609105:ℝ)/10^12 ∧
          PositiveVelocityFlow (v-b) (-a) 1 P Φ ∧
          ContDiff ℝ shapeSmoothOrder v ∧ IsOddField v ∧
          AnalyticQuadraticConjugateData F v b Φ ∧
          ∃ c < 0, ∃ β > 0, ∃ C : ℝ,
            (∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ β →
              ∀ x : ℝ, |x| ≤ lanfordPhaseRadius → g.K*|x| ≤ (1:ℝ)/2 → g.κ x=c*τ^2 →
              ∀ y ∈ Icc (-1:ℝ) 1,
                |finiteNormalizedTimeReturn (oddQuadraticConjugate F v Φ) n
                  (τ*((Real.sqrt g.lam)⁻¹)^n) y-lanfordRealCoeffMap (g.Γ x) y| ≤ ε) ∧
            (∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ β → ∀ k ≤ n,
              finiteNormalizedTimeReturn (oddQuadraticConjugate F v Φ) k
                (τ*((Real.sqrt g.lam)⁻¹)^n) 1 < 0) ∧
            (∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ β →
              OldTipControl (finiteNormalizedTimeReturn (oddQuadraticConjugate F v Φ) n
                (τ*((Real.sqrt g.lam)⁻¹)^n)) C C) ∧
            ∃ K≥0, ∀ᶠ n : ℕ in atTop, ∀ τ₁ τ₂ : ℝ, |τ₁|≤β → |τ₂|≤β →
              ∀ x∈lanfordOldInterval,
                |finiteNormalizedTimeReturn (oddQuadraticConjugate F v Φ) n
                     (τ₂*((Real.sqrt g.lam)⁻¹)^n) x-
                 finiteNormalizedTimeReturn (oddQuadraticConjugate F v Φ) n
                     (τ₁*((Real.sqrt g.lam)⁻¹)^n) x|≤K*|τ₂-τ₁| := by
  obtain ⟨p,hp,hNewton,F,a,ψ,W,U,q,B,N,L,ell,e,lam,hLam,hLv,hHead,hAv,hStable,
    hN,_,hAgree,_,hLeft,hFamilies⟩ := exists_lanford_actual_signed_analytic_tangency
  have hpB := Metric.ball_subset_closedBall hp
  have hpFix : lanfordWeightedReturn p=p := by
    unfold lanfordWeightedReturn
    rw [lanfordWeightedNewton_fixed_implies_return_fixed hNewton]
    apply lp.ext
    funext n
    cases n with
    | zero => rw [lanfordWeight_zero,lanfordUnweight_zero]; ring
    | succ n => rw [lanfordWeight_tail,lanfordUnweight_tail]
  obtain ⟨g⟩ := exists_lanford_certified_phase_graph hpB hNewton hpFix
  have hFixed := B.fixed_equation_of_weighted_fixed (Metric.mem_closedBall.mp hpB) hNewton
  have hRealFix := B.normalized_return_fixed_of_equation hFixed
  obtain ⟨D,hD,hDpow⟩ := hStable (99/100) (by norm_num)
  have hS : ∃ C : ℝ, ∀ z : CompletedOldRealJets 4, L z=0 → ∀ n : ℕ,
      ‖((B.realJetLinearReturn 4)^[n]) z‖ ≤ C*((99:ℝ)/100)^n*‖z‖ := ⟨D,hDpow⟩
  have hgLam := g.lam_lower
  have hgBig : 1 < g.lam := by linarith only [hgLam]
  have hge : g.e ≠ 0 := by
    intro h
    have hh := g.left_e
    rw [h,map_zero] at hh
    exact zero_ne_one hh
  have hgHead := lanford_expanding_vector_head_ne_zero (Metric.mem_closedBall.mp hpB) hgLam hge g.right_eigen
  have hgJ := coeffJet_ne_zero_at_endpoint hgHead
  have hgAv : B.realJetLinearReturn 4 (oldCoeffJetLinear g.e)=g.lam • oldCoeffJetLinear g.e := by
    rw [B.realJetLinearReturn_intertwines_coefficient hp,g.right_eigen,map_smul]
  have hRateEq : g.lam=lam := expanding_rate_eq_of_left_kernel (E:=CompletedOldRealJets 4)
    (α:=g.lam) (β:=lam) (e:=oldCoeffJetLinear g.e) (B.realJetLinearReturn 4) L hgJ hgBig hgAv hLeft hS
  have ⟨hRateLo,hRateHi,hRate21⟩ := B.signed_expanding_rate_calibrated hp hNewton L hLeft hS
  have hAlign := B.signed_jet_direction_align hp L hgBig g.right_eigen
    (e:=g.e) (f:=oldCoeffJetLinear e) (by rwa [hRateEq]) hLv hS
  let d := (L (oldCoeffJetLinear g.e))⁻¹
  have hLd := expanding_left_evaluation_ne_zero (E:=CompletedOldRealJets 4) (α:=g.lam)
    (e:=oldCoeffJetLinear g.e) (B.realJetLinearReturn 4) L hgJ hgBig hgAv hS
  have hd : d ≠ 0 := inv_ne_zero hLd
  have hAlign' : oldCoeffJetLinear e=d • oldCoeffJetLinear g.e := by
    calc
      oldCoeffJetLinear e = (d * L (oldCoeffJetLinear g.e)) • oldCoeffJetLinear e := by
        rw [show d * L (oldCoeffJetLinear g.e)=1 from inv_mul_cancel₀ hLd,one_smul]
      _ = d • oldCoeffJetLinear g.e := by rw [←smul_smul,←hAlign]
  have hlam : 0 < lam := by linarith only [hLam]
  have hBig : (99:ℝ)/100 < lam := by linarith only [hLam]
  obtain ⟨B₄,hB₄,hB₄pow⟩ := @full_iterate_growth_of_stable (CompletedOldRealJets 4)
    (completedOldRealJetSubmodule 4).normedAddCommGroup (completedOldRealJets_normedSpace 4)
    (B.realJetLinearReturn 4) L (oldCoeffJetLinear e) lam (99/100) D hlam
    ⟨by norm_num,hBig.le⟩ (by linarith only [hD]) hLv hAv hDpow
  obtain ⟨B₃,hB₃,hB₃pow⟩ := B.real_third_jet_power_growth
    (lanford_enclosure_of_weighted_dist (Metric.mem_closedBall.mp hpB)) (by linarith only [hLam])
    (by linarith only [hB₄]) hB₄pow
  obtain ⟨_,_,_,_,_,pol,b,P,Φ,hDir,_,hFlow,hAn,hSign⟩ := hFamilies (-d) (neg_ne_zero.mpr hd)
  let v := fun x => pol.eval x
  let G := oddQuadraticConjugate F v Φ
  let c := N (familySecondTimeJet G)*d/2
  have hc : c < 0 := by
    change 0 < -d*N (familySecondTimeJet G) at hSign
    dsimp only [c]
    linarith only [hSign]
  let ρ := (g.lam-1/100)⁻¹
  have hρD : 1 < g.lam-1/100 := by linarith only [hgLam]
  have hρ : 0 ≤ ρ := inv_nonneg.mpr (zero_lt_one.trans hρD).le
  have hρ' : ρ ≤ 1 := ((inv_lt_one₀ (zero_lt_one.trans hρD)).2 hρD).le
  obtain ⟨β₀,hβ₀,hReach⟩ := B.signed_scaled_uniform_inverse_phase hp hRealFix hAn N hN L
    (oldCoeffJetLinear e) (lam:=g.lam) (e:=g.e) (Γ:=g.Γ) (inv:=g.b) (κ:=g.κ)
    hgBig (by rwa [hRateEq]) hB₃ (by rwa [hRateEq]) hLv (by rwa [hRateEq]) hS hAgree hAlign'
    (r:=lanfordPhaseRadius) (by norm_num : (0:ℝ) ≤ 446250000) g.K_nonneg hρ hρ'
    g.inverse_size g.phase_scale g.phase_quad
    (fun x hx => by simpa only [sub_add_eq_sub_sub] using g.quadratic x hx)
    g.domain g.inverse_return
  obtain ⟨β₁,hβ₁,C,hC,hLocal⟩ := B.signed_family_stays_local_at_scaled_time
    (lanford_enclosure_of_weighted_dist (Metric.mem_closedBall.mp hpB))
    hRealFix hAn hgBig hB₃ (by rwa [hRateEq])
  obtain ⟨β₂,hβ₂,K,hK,hPair⟩ := B.actual_scaled_prefix_uniform_lipschitz
    (lanford_enclosure_of_weighted_dist (Metric.mem_closedBall.mp hpB))
    hRealFix hAn hgBig hB₃ (by rwa [hRateEq])
  obtain ⟨Dtip,_,hDctl⟩ := B.small_even_perturbation_tip_control
  refine ⟨p,hp,hNewton,F,a,ψ,W,U,q,B,g,v,b,P,Φ,by rwa [hRateEq],by rwa [hRateEq],hFlow,hDir.smooth_v,hDir.odd_v,hAn,c,hc,
    min β₀ (min β₁ β₂),lt_min hβ₀ (lt_min hβ₁ hβ₂),Dtip,?_,?_,?_,?_⟩
  · intro ε hε
    filter_upwards [hReach ε hε] with n hn τ hτ
    exact hn τ (hτ.trans (min_le_left _ _))
  · filter_upwards [hLocal] with n hn τ hτ
    obtain ⟨w,hw⟩ := hn τ (hτ.trans ((min_le_right _ _).trans (min_le_left _ _)))
    exact fun k hk => (hw k hk).2.2.1
  · filter_upwards [hLocal] with n hn τ hτ
    obtain ⟨w,hw⟩ := hn τ (hτ.trans ((min_le_right _ _).trans (min_le_left _ _)))
    have hN := hw n le_rfl
    exact (hDctl (w n) hN.2.2.2.2).congr hN.1
  · refine ⟨K,hK,?_⟩
    filter_upwards [hPair] with n hn τ₁ τ₂ hτ₁ hτ₂ x hx
    exact hn τ₁ τ₂ (hτ₁.trans ((min_le_right _ _).trans (min_le_right _ _)))
      (hτ₂.trans ((min_le_right _ _).trans (min_le_right _ _))) x hx

theorem exists_lanford_actual_signed_uniform_local_phase :
    ∃ p ∈ Metric.ball lanfordWeightedCenter ((6:ℝ)/10000), lanfordWeightedNewton p=p ∧
      ∃ F a ψ W U q, ∃ _B : LanfordBranchSetup (p 0) (fun n => p (n+1)) F a ψ W U q,
        ∃ (g : LanfordCertifiedPhaseGraph p) (v b P : ℝ → ℝ) (Φ : ℝ → ℝ → ℝ),
          (4669201609101:ℝ)/10^12 ≤ g.lam ∧ g.lam ≤ (4669201609105:ℝ)/10^12 ∧
          PositiveVelocityFlow (v-b) (-a) 1 P Φ ∧
          ContDiff ℝ shapeSmoothOrder v ∧ IsOddField v ∧
          AnalyticQuadraticConjugateData F v b Φ ∧
          ∃ c < 0, ∃ β > 0, ∃ C : ℝ,
            (∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ β →
              ∀ x : ℝ, |x| ≤ lanfordPhaseRadius → g.K*|x| ≤ (1:ℝ)/2 → g.κ x=c*τ^2 →
              ∀ y ∈ Icc (-1:ℝ) 1,
                |finiteNormalizedTimeReturn (oddQuadraticConjugate F v Φ) n
                  (τ*((Real.sqrt g.lam)⁻¹)^n) y-lanfordRealCoeffMap (g.Γ x) y| ≤ ε) ∧
            (∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ β → ∀ k ≤ n,
              finiteNormalizedTimeReturn (oddQuadraticConjugate F v Φ) k
                (τ*((Real.sqrt g.lam)⁻¹)^n) 1 < 0) ∧
            ∀ᶠ n : ℕ in atTop, ∀ τ : ℝ, |τ| ≤ β →
              OldTipControl (finiteNormalizedTimeReturn (oddQuadraticConjugate F v Φ) n
                (τ*((Real.sqrt g.lam)⁻¹)^n)) C C := by
  obtain ⟨p,hp,hNewton,F,a,ψ,W,U,q,B,g,v,b,P,Φ,hLo,hHi,hFlow,hS,hOdd,hAn,c,hc,β,hβ,C,
    hMatch,hPrefix,hTip,_⟩ := exists_lanford_actual_signed_uniform_local_phase_and_pairs
  exact ⟨p,hp,hNewton,F,a,ψ,W,U,q,B,g,v,b,P,Φ,hLo,hHi,hFlow,hS,hOdd,hAn,c,hc,β,hβ,C,
    hMatch,hPrefix,hTip⟩

#print axioms exists_lanford_actual_signed_uniform_local_phase_and_pairs
#print axioms exists_lanford_actual_signed_uniform_local_phase

end
end FeigenbaumTangency
