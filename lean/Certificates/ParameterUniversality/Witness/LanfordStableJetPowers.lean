import Witness.LanfordPairedGelfand
import Witness.LanfordComplexSpectralExclusion

namespace FeigenbaumTangency
noncomputable section

theorem real_stable_power_bound_of_pair_inverse {X : Type*} [NormedAddCommGroup X]
    [NormedSpace ℝ X] [CompleteSpace X] (A : X →L[ℝ] X) (L : X →L[ℝ] ℝ)
    (lam : ℝ) (hLeft : ∀ x, L (A x) = lam * L x) {r q : ℝ} (hr : 0≤r) (hrq : r<q)
    (hR : ∀ z : ℂ, r<‖z‖ → ∃ R : X×X →L[ℝ] X×X,
      ∀ x, L x.1=0 → L x.2=0 →
        L (R x).1=0 ∧ L (R x).2=0 ∧
          R (complexPairScale z x-realPairMap A x)=x ∧
          complexPairScale z (R x)-realPairMap A (R x)=x) :
    ∃ C : ℝ, 1≤C ∧ ∀ x : X, L x=0 → ∀ n : ℕ, ‖(A^[n]) x‖≤C*q^n*‖x‖ := by
  let H := L.ker
  have hc : IsClosed (H : Set X) := ContinuousLinearMap.isClosed_ker L
  have hComplete : CompleteSpace H := hc.completeSpace_coe
  let B : H →L[ℝ] H := (A.comp H.subtypeL).codRestrict H (fun x => by
    change L (A x.val)=0
    have hx : L x.val=0 := x.property
    rw [hLeft,hx,mul_zero])
  let emb : H×H → X×X := fun x => (x.1.val,x.2.val)
  have he : Function.Injective emb := by
    intro a b h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h)) (Subtype.ext (congrArg Prod.snd h))
  have hres (z : ℂ) (x : H×H) :
      emb (complexPairScale z x-realPairMap B x) =
        complexPairScale z (emb x)-realPairMap A (emb x) := rfl
  have hbij (z : ℂ) (hz : r<‖z‖) :
      Function.Bijective (fun x : H×H => complexPairScale z x-realPairMap B x) := by
    obtain ⟨R,hRz⟩ := hR z hz
    refine ⟨fun a b hab => he ?_, fun y => ?_⟩
    · have h := congrArg (fun x => R (emb x)) hab
      change R (emb (complexPairScale z a-realPairMap B a)) =
        R (emb (complexPairScale z b-realPairMap B b)) at h
      rw [hres,hres,(hRz (emb a) a.1.property a.2.property).2.2.1,
        (hRz (emb b) b.1.property b.2.property).2.2.1] at h
      exact h
    · obtain ⟨h₁,h₂,_,hright⟩ := hRz (emb y) y.1.property y.2.property
      let x : H×H := (⟨(R (emb y)).1,h₁⟩,⟨(R (emb y)).2,h₂⟩)
      refine ⟨x,he ?_⟩
      change emb (complexPairScale z x-realPairMap B x)=emb y
      rw [hres]
      exact hright
  obtain ⟨C,hC,hpow⟩ := @real_power_bound_of_pair_resolvent H H.normedAddCommGroup
    (Submodule.normedSpace (𝕜:=ℝ) H) hComplete B r q hr hrq hbij
  have hB (n : ℕ) (x : H) : ((B^[n]) x).val = (A^[n]) x.val := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
      change A (((B^[n]) x).val) = A ((A^[n]) x.val)
      rw [ih]
  refine ⟨C,hC,fun x hx n => ?_⟩
  let y : H := ⟨x,hx⟩
  rw [← hB n y]
  exact hpow y n

/-- The actual completed real fourth-jet return has uniform stable exponential
decay for any rate greater than the verified spectral bound. -/
theorem exists_lanford_completed_stable_power_bound :
    ∃ p∈Metric.ball lanfordWeightedCenter ((6:ℝ)/10000), lanfordWeightedNewton p=p ∧
      ∃ F a ψ W U q, ∃ B : LanfordBranchSetup (p 0) (fun n => p (n+1)) F a ψ W U q,
        ∃ (lam : ℝ) (ell : WienerCoeffs→L[ℝ] ℝ) (e : WienerCoeffs)
          (L : CompletedOldRealJets 4→L[ℝ] ℝ),
          let v := oldCoeffJetLinear e
          (7:ℝ)/2≤lam ∧ ell e=1 ∧ lanfordReturnDerivative p e=lam • e ∧
          (∀ w, L (oldCoeffJetLinear w)=ell w) ∧
          L v=1 ∧ B.realJetLinearReturn 4 v=lam • v ∧
          (∀ x, L (B.realJetLinearReturn 4 x)=lam*L x) ∧
          ∀ ρ : ℝ, (49:ℝ)/50<ρ → ∃ C : ℝ, 1≤C ∧
            ∀ x : CompletedOldRealJets 4, L x=0 → ∀ n : ℕ,
              ‖((B.realJetLinearReturn 4)^[n]) x‖ ≤ C*ρ^n*‖x‖ := by
  obtain ⟨p,hp,hFix,F,a,ψ,W,U,q,B,lam,ell,e,L,hlam,he,hAe,hAgree,hLv,hAv,hLeft,_,_,_,hPair⟩ :=
    exists_lanford_completed_complex_spectral_exclusion
  refine ⟨p,hp,hFix,F,a,ψ,W,U,q,B,lam,ell,e,L,hlam,he,hAe,hAgree,hLv,hAv,hLeft,fun ρ hρ => ?_⟩
  apply @real_stable_power_bound_of_pair_inverse (CompletedOldRealJets 4)
    (completedOldRealJetSubmodule 4).normedAddCommGroup (completedOldRealJets_normedSpace 4)
    (by exact completedOldRealJets_completeSpace 4) (B.realJetLinearReturn 4) L lam hLeft
    ((49:ℝ)/50) ρ (by norm_num) hρ
  intro z hz
  obtain ⟨R,hR,_⟩ := hPair z hz
  exact ⟨R,hR⟩

#print axioms real_stable_power_bound_of_pair_inverse
#print axioms exists_lanford_completed_stable_power_bound
end
end FeigenbaumTangency
