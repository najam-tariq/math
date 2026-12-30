import Witness.LanfordThirdJetPrincipal

namespace FeigenbaumTangency
open Set Function
noncomputable section

/-- The expanding line and the stable estimate bound the full fourth-jet
powers by the expanding rate. -/
theorem full_iterate_growth_of_stable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (A : X→L[ℝ] X) (L : X→L[ℝ] ℝ) (v : X) {lam ρ C : ℝ}
    (hLam : 0<lam) (hρ : ρ∈Icc (0:ℝ) lam) (hC : 0≤C)
    (hLv : L v=1) (hAv : A v=lam • v)
    (hPow : ∀ z : X, L z=0 → ∀ n : ℕ, ‖(A^[n]) z‖≤C*ρ^n*‖z‖) :
    ∃ K≥1, ∀ x : X, ∀ n : ℕ, ‖(A^[n]) x‖≤K*lam^n*‖x‖ := by
  let D := ‖L‖*‖v‖
  let K := max 1 (D+C*(1+D))
  refine ⟨K,le_max_left _ _,fun x n => ?_⟩
  let z := (lam^n)⁻¹ • (A^[n]) x
  let p := L x • v
  have hD : 0≤D := by dsimp [D]; positivity
  have hp : ‖p‖≤D*‖x‖ := by
    dsimp [p]
    rw [norm_smul]
    calc
      _ ≤ (‖L‖*‖x‖)*‖v‖ := mul_le_mul_of_nonneg_right (L.le_opNorm x) (norm_nonneg _)
      _ = _ := by dsimp [D]; ring
  have hx : ‖x-p‖≤(1+D)*‖x‖ := by
    apply (norm_sub_le _ _).trans
    exact (add_le_add le_rfl hp).trans_eq (by ring)
  have hRatio : 0≤ρ/lam := div_nonneg hρ.1 hLam.le
  have hR1 : ρ/lam≤1 := (div_le_one₀ hLam).2 hρ.2
  have hNorm : ‖z-p‖≤C*(1+D)*‖x‖ := by
    apply (normalized_iterate_rankOne_error A L v hLam hLv hAv hPow x n).trans
    change C*(ρ/lam)^n*‖x-p‖≤_
    simp only [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hC
    calc
      _ ≤ 1*((1+D)*‖x‖) := mul_le_mul (pow_le_one₀ hRatio hR1) hx
        (norm_nonneg _) (by norm_num)
      _ = _ := one_mul _
  have hz : ‖z‖≤K*‖x‖ := by
    have h := norm_add_le (z-p) p
    rw [sub_add_cancel] at h
    apply h.trans ((add_le_add hNorm hp).trans ?_)
    calc
      _ = (D+C*(1+D))*‖x‖ := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _)
  have he : lam^n • z=(A^[n]) x := by
    dsimp [z]
    rw [smul_smul,mul_inv_cancel₀ (pow_ne_zero _ hLam.ne'),one_smul]
  rw [←he,norm_smul,Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hLam.le _)]
  exact (mul_le_mul_of_nonneg_left hz (pow_nonneg hLam.le _)).trans_eq (by ring)

/-- Lift the fourth-jet growth estimate to the completed third jets. For the
regularizing block use the fourth-jet powers; for the principal third block
use its rate strictly below the expanding rate. -/
theorem LanfordBranchSetup.real_third_jet_power_growth
    {u : ℝ} {ν : ℕ→ℝ} {F ψ W U : ℝ→ℝ} {a q : ℝ}
    (B : LanfordBranchSetup u ν F a ψ W U q) (HB : LanfordCoefficientEnclosure u ν)
    {lam K : ℝ} (hLam : (6:ℝ)/5<lam) (hK : 0≤K)
    (hHigh : ∀ z : CompletedOldRealJets 4, ∀ n : ℕ,
      ‖((B.realJetLinearReturn 4)^[n]) z‖≤K*lam^n*‖z‖) :
    ∃ C≥1, ∀ z : CompletedOldRealJets 3, ∀ n : ℕ,
      ‖((B.realJetLinearReturn 3)^[n]) z‖≤C*lam^n*‖z‖ := by
  let A := normalizedRealTangentOnDirections B.branch.smoothF B.chart.evenF
    B.branch.critical_value B.real_scale_ne_zero
  let Q := realThirdPrincipalOnDirections B.branch.smoothF B.chart.evenF
  let R := A-Q
  obtain ⟨D,hD,hR⟩ := B.real_third_remainder_gains_jet HB
  let C := max 1 (K*D/(lam-6/5))
  have hC : 1≤C := le_max_left _ _
  have hCp : 0≤C := by linarith only [hC]
  have hlam : 0<lam := by linarith only [hLam]
  have hBalance : K*D ≤ C*(lam-6/5) :=
    (div_le_iff₀ (sub_pos.mpr hLam)).1 (le_max_right _ _)
  have hPowA (n : ℕ) (x y : oldSmoothEvenDirections) :
      (A^[n]) (x+y)=(A^[n]) x+(A^[n]) y := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply',ih,iterate_succ_apply',iterate_succ_apply',map_add]
  have hg (n : ℕ) (f : oldSmoothEvenDirections) :
      oldDirectionJetNorm 3 ((A^[n]) f)≤C*lam^n*oldDirectionJetNorm 3 f := by
    induction n generalizing f with
    | zero =>
      simp only [iterate_zero_apply,pow_zero,mul_one]
      simpa only [one_mul] using
        mul_le_mul_of_nonneg_right hC (oldDirectionJetNorm_nonneg _ _)
    | succ n ih =>
      have hAr : A f=Q f+R f := by
        change A f=Q f+(A f-Q f)
        abel
      have hAdd : (A^[n+1]) f=(A^[n]) (Q f)+(A^[n]) (R f) := by
        rw [iterate_succ_apply,hAr,hPowA]
      have hRight₄ : oldDirectionJetNorm 4 ((A^[n]) (R f)) ≤K*lam^n*oldDirectionJetNorm 4 (R f) := by
        dsimp only [oldDirectionJetNorm]
        rw [←B.realJetLinearReturn_iterate_dense_eq 4 n (R f)]
        exact hHigh _ n
      have hRight : oldDirectionJetNorm 3 ((A^[n]) (R f))≤K*lam^n*(D*oldDirectionJetNorm 3 f) :=
        ((oldDirectionJetNorm_mono (by decide : 3≤4) _).trans hRight₄).trans
          (mul_le_mul_of_nonneg_left (hR f) (mul_nonneg hK (pow_nonneg hlam.le _)))
      have hLeft : oldDirectionJetNorm 3 ((A^[n]) (Q f))≤C*lam^n*(6/5*oldDirectionJetNorm 3 f) :=
        (ih (Q f)).trans (mul_le_mul_of_nonneg_left
          (B.real_third_principal_direction_bound HB f) (mul_nonneg hCp (pow_nonneg hlam.le _)))
      have hTri (f₁ f₂ : oldSmoothEvenDirections) :
          oldDirectionJetNorm 3 (f₁+f₂)≤oldDirectionJetNorm 3 f₁+oldDirectionJetNorm 3 f₂ := by
        change ‖oldRealFullJetLinear 3 (f₁+f₂)‖≤‖oldRealFullJetLinear 3 f₁‖+‖oldRealFullJetLinear 3 f₂‖
        rw [map_add]
        exact norm_add_le _ _
      calc
        _ ≤ oldDirectionJetNorm 3 ((A^[n]) (Q f))+oldDirectionJetNorm 3 ((A^[n]) (R f)) := by
          rw [hAdd]; exact hTri _ _
        _ ≤ C*lam^n*(6/5*oldDirectionJetNorm 3 f)+K*lam^n*(D*oldDirectionJetNorm 3 f) :=
          add_le_add hLeft hRight
        _ = (C*(6/5)+K*D)*(lam^n*oldDirectionJetNorm 3 f) := by ring
        _ ≤ (C*lam)*(lam^n*oldDirectionJetNorm 3 f) := mul_le_mul_of_nonneg_right
          (by linarith only [hBalance]) (mul_nonneg (pow_nonneg hlam.le _) (oldDirectionJetNorm_nonneg _ _))
        _ = _ := by rw [pow_succ]; ring
  refine ⟨C,hC,fun z n => ?_⟩
  refine (oldRealJetDense_denseRange 3).induction_on
    (p:=fun x => ‖((B.realJetLinearReturn 3)^[n]) x‖≤C*lam^n*‖x‖) z ?_ ?_
  · exact isClosed_le ((B.realJetLinearReturn 3).continuous.iterate n).norm
      (continuous_const.mul continuous_norm)
  · intro f
    rw [B.realJetLinearReturn_iterate_dense_eq]
    exact hg n f

/-- At the actual certified fixed point the full linearized return grows no
faster than the expanding eigenvalue, even in the completed third jets. -/
theorem exists_lanford_completed_third_jet_growth :
    ∃ p∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000), lanfordWeightedNewton p=p ∧
      ∃ F a ψ W U q, ∃ B : LanfordBranchSetup (p 0) (fun n => p (n+1)) F a ψ W U q,
        ∃ (lam : ℝ) (e : WienerCoeffs) (L : CompletedOldRealJets 4→L[ℝ] ℝ),
          (7:ℝ)/2≤lam ∧ L (oldCoeffJetLinear e)=1 ∧
          B.realJetLinearReturn 4 (oldCoeffJetLinear e)=lam • oldCoeffJetLinear e ∧
          (∀ z, L (B.realJetLinearReturn 4 z)=lam*L z) ∧
          ∃ C≥1, ∀ z : CompletedOldRealJets 3, ∀ n : ℕ,
            ‖((B.realJetLinearReturn 3)^[n]) z‖≤C*lam^n*‖z‖ := by
  obtain ⟨p,hp,hFix,F,a,ψ,W,U,q,B,lam,_,e,L,hLam,_,_,_,hLv,hAe,hLeft,hStable⟩ :=
    exists_lanford_completed_stable_power_bound
  have hlam : 0<lam := by linarith only [hLam]
  obtain ⟨D,hD,hDpow⟩ := hStable (99/100) (by norm_num)
  obtain ⟨K,hK,hKpow⟩ := @full_iterate_growth_of_stable (CompletedOldRealJets 4)
    (completedOldRealJetSubmodule 4).normedAddCommGroup (completedOldRealJets_normedSpace 4)
    (B.realJetLinearReturn 4) L (oldCoeffJetLinear e) lam (99/100) D hlam
    ⟨by norm_num,by linarith only [hLam]⟩ (by linarith only [hD]) hLv hAe hDpow
  exact ⟨p,hp,hFix,F,a,ψ,W,U,q,B,lam,e,L,hLam,hLv,hAe,hLeft,
    B.real_third_jet_power_growth (lanford_enclosure_of_weighted_dist (Metric.mem_ball.mp hp).le)
      (by linarith only [hLam]) (by linarith only [hK]) hKpow⟩

#print axioms full_iterate_growth_of_stable
#print axioms LanfordBranchSetup.real_third_jet_power_growth
#print axioms exists_lanford_completed_third_jet_growth
end
end FeigenbaumTangency
