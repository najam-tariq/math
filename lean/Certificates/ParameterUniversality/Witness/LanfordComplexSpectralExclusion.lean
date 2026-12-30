import Witness.LanfordComplexSpectralComparison
import Witness.LanfordComplexStableResidual

namespace FeigenbaumTangency
open Set Function
noncomputable section

section RealExceptional

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private theorem complex_pair_line_at_real_eigenvalue
    (A : X→L[ℝ] X) {lam : ℝ} {L : X→L[ℝ] ℝ} {v : X}
    (hLine : ∀ x, A x=lam • x ↔ x=(L x) • v) (x : X×X) :
    complexPairScale (lam:ℂ) x-realPairMap A x=0 ↔
      x=((L x.1) • v,(L x.2) • v) := by
  rw [complexPairScale_real,sub_eq_zero]
  constructor
  · intro h
    apply Prod.ext
    · have h₁ := congrArg Prod.fst h
      change lam • x.1=A x.1 at h₁
      exact (hLine x.1).mp h₁.symm
    · have h₂ := congrArg Prod.snd h
      change lam • x.2=A x.2 at h₂
      exact (hLine x.2).mp h₂.symm
  · intro h
    apply Prod.ext
    · exact ((hLine x.1).mpr (congrArg Prod.fst h)).symm
    · exact ((hLine x.2).mpr (congrArg Prod.snd h)).symm

private theorem complex_pair_no_second_kernel_step
    (A : X→L[ℝ] X) {lam : ℝ} {L : X→L[ℝ] ℝ} {v : X}
    (hLine : ∀ x, A x=lam • x ↔ x=(L x) • v)
    (hL : ∀ x, L (A x)=lam*L x) (x : X×X) :
    let T := fun y : X×X => complexPairScale (lam:ℂ) y-realPairMap A y
    T (T x)=0 → T x=0 := by
  dsimp only
  intro h
  let y := complexPairScale (lam:ℂ) x-realPairMap A x
  have hline := (complex_pair_line_at_real_eigenvalue A hLine y).mp h
  have hScale := complexPairScale_real lam x
  have hLy₁ : L y.1=0 := by
    dsimp only [y]
    rw [hScale,realPairMap_apply]
    change L (lam • x.1-A x.1)=0
    rw [map_sub,map_smul,smul_eq_mul,hL,sub_self]
  have hLy₂ : L y.2=0 := by
    dsimp only [y]
    rw [hScale,realPairMap_apply]
    change L (lam • x.2-A x.2)=0
    rw [map_sub,map_smul,smul_eq_mul,hL,sub_self]
  change y=0
  calc
    y=((L y.1) • v,(L y.2) • v) := hline
    _=0 := by rw [hLy₁,hLy₂,zero_smul] <;> rfl

end RealExceptional

/-- On the real-pair model of the completed old jet
space, every complex spectral parameter of modulus
greater than 49/50 other than the certified expanding
eigenvalue has a bounded, complex-linear inverse. At the
exceptional parameter the eigenspace is one complex line. -/
theorem exists_lanford_completed_complex_spectral_exclusion :
    ∃ p∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000), lanfordWeightedNewton p=p ∧
      ∃ F a ψ W U q, ∃ B : LanfordBranchSetup (p 0) (fun n => p (n+1)) F a ψ W U q,
        ∃ (lam : ℝ) (ell : WienerCoeffs→L[ℝ] ℝ) (e : WienerCoeffs)
          (L : CompletedOldRealJets 4→L[ℝ] ℝ),
          let v := oldCoeffJetLinear e
          (7:ℝ)/2≤lam ∧ ell e=1 ∧ lanfordReturnDerivative p e=lam • e ∧
          (∀ w, L (oldCoeffJetLinear w)=ell w) ∧
          L v=1 ∧ B.realJetLinearReturn 4 v = lam • v ∧
          (∀ x, L (B.realJetLinearReturn 4 x) = lam * L x) ∧
          (∀ x : CompletedRealJetPair,
            complexPairScale (lam:ℂ) x-B.completedPairReturn x=0 ↔
              x=((L x.1) • v,(L x.2) • v)) ∧
          (∀ x : CompletedRealJetPair,
            let T := fun y : CompletedRealJetPair => complexPairScale (lam:ℂ) y-B.completedPairReturn y
            T (T x)=0 → T x=0) ∧
          (∀ z : ℂ, (49:ℝ)/50 < ‖z‖ → z≠(lam:ℂ) →
            ∃ R : CompletedRealJetPair→L[ℝ] CompletedRealJetPair,
              (∀ x, R (complexPairScale z x-B.completedPairReturn x)=x) ∧
              (∀ x, complexPairScale z (R x)-B.completedPairReturn (R x)=x) ∧
              (∀ w x, R (complexPairScale w x)=complexPairScale w (R x))) ∧
          (∀ z : ℂ, (49:ℝ)/50 < ‖z‖ →
            ∃ R : CompletedRealJetPair→L[ℝ] CompletedRealJetPair,
              (∀ x, L x.1=0 → L x.2=0 →
                L (R x).1=0 ∧ L (R x).2=0 ∧
                R (complexPairScale z x-B.completedPairReturn x)=x ∧
                complexPairScale z (R x)-B.completedPairReturn (R x)=x) ∧
              (∀ w x, R (complexPairScale w x)=complexPairScale w (R x))) := by
  obtain ⟨p,hp,hFix,F,a,ψ,W,U,q,B,lam,ell,e,L,hlam,he,hAe,hPow,hLv,hAgree,hLeft,hLine,hRange,_⟩ :=
    exists_lanford_real_simple_expanding_normal
  have hOff (z : ℂ) (hz : (49:ℝ)/50 < ‖z‖) (hne : z≠(lam:ℂ)) :
      ∃ R : CompletedRealJetPair→L[ℝ] CompletedRealJetPair,
        (∀ x, R (complexPairScale z x-B.completedPairReturn x)=x) ∧
        (∀ x, complexPairScale z (R x)-B.completedPairReturn (R x)=x) ∧
        (∀ w x, R (complexPairScale w x)=complexPairScale w (R x)) := by
    apply B.completedPairInverse_of_coefficient_surjective hp (lt_trans (by norm_num) hz)
    exact complex_pair_analytic_residual_surjective (by norm_num) (by norm_num) he hAe hPow hz hne
  have hAv : B.realJetLinearReturn 4 (oldCoeffJetLinear e)=lam • oldCoeffJetLinear e := by
    rw [B.realJetLinearReturn_intertwines_coefficient hp,hAe,map_smul]
  refine ⟨p,hp,hFix,F,a,ψ,W,U,q,B,lam,ell,e,L,hlam,he,hAe,hAgree,hLv,hAv,hLeft,?_,?_,hOff,?_⟩
  · exact @complex_pair_line_at_real_eigenvalue (CompletedOldRealJets 4)
      (completedOldRealJetSubmodule 4).normedAddCommGroup (completedOldRealJets_normedSpace 4)
      (B.realJetLinearReturn 4) lam L (oldCoeffJetLinear e) hLine
  · exact @complex_pair_no_second_kernel_step (CompletedOldRealJets 4)
      (completedOldRealJetSubmodule 4).normedAddCommGroup (completedOldRealJets_normedSpace 4)
      (B.realJetLinearReturn 4) lam L (oldCoeffJetLinear e) hLine hLeft
  · intro z hz
    exact @complex_pair_stable_inverse (CompletedOldRealJets 4)
      (completedOldRealJetSubmodule 4).normedAddCommGroup (completedOldRealJets_normedSpace 4)
      (by exact completedOldRealJets_completeSpace 4) (B.realJetLinearReturn 4) lam L
      (oldCoeffJetLinear e) hLv hAv hLeft hLine (fun y hy => (hRange y).mp hy)
      z (fun hne => hOff z hz hne)

#print axioms exists_lanford_completed_complex_spectral_exclusion
end
end FeigenbaumTangency
