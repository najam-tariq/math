import NT.DynamicalSystems.BasinCrisis.NewtonGaugeUniformSeedPerturbation
import NT.DynamicalSystems.BasinCrisis.NewtonSeedBoundsFromCubicJets

namespace BasinCrisis
namespace CoupledNewtonData

open Set Function Filter Metric
open scoped Topology
noncomputable section

set_option maxSynthPendingDepth 40
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 2300000

private def phaseAffine : NewtonParameterizedState →L[ℂ] NewtonFrameVec :=
  ((ContinuousLinearMap.fst ℂ ℂ (ℂ × ℂ)).comp
    (ContinuousLinearMap.fst ℂ NewtonFrameVec (ℂ × ℂ))).smulRight newtonTangentUnit

private theorem phaseAffine_norm_le : ‖phaseAffine‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro p
  change ‖p.1.1 • newtonTangentUnit‖≤1*‖p‖
  rw [norm_smul,show ‖newtonTangentUnit‖=1 by norm_num [newtonTangentUnit,Prod.norm_def],mul_one,one_mul]
  exact (norm_fst_le p.1).trans (norm_fst_le p)

private theorem phaseAffine_positive_jet_le (p : NewtonParameterizedState) {j : ℕ} (hj : 1≤j) :
    ‖iteratedFDeriv ℂ j phaseAffine p‖≤1 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j≠0)
  rw [←norm_iteratedFDeriv_fderiv,show fderiv ℂ phaseAffine=fun _ => phaseAffine from funext fun _ => phaseAffine.fderiv]
  cases n with
  | zero => rw [norm_iteratedFDeriv_zero]; exact phaseAffine_norm_le
  | succ n => rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero n),Pi.zero_apply,norm_zero]; norm_num

private theorem phaseAffine_deck : phaseAffine newtonAmbientDeck=newtonTangentUnit := by
  change (1:ℂ) • newtonTangentUnit=newtonTangentUnit
  exact one_smul _ _

/-- The common seed constant is fixed before requesting the
small residual. The phase-affine term is removed before taking
a uniform supremum, then only bounded derivatives are added
back. This controls the ordinary and projected seed jets of
every sufficiently small original perturbation in the chart. -/
theorem uniform_gauged_ordinary_and_projected_seed_bounds
    {m : ℝ} (hm : 1 < m) (δ ε η : ℝ) {a W lo hi : ℝ} (ha : a<W) :
    ∃ G : NewtonGaugeCoordinates m δ, ∃ R>0, ∃ K : Set NewtonParameterizedState, IsCompact K ∧ K⊆G.source ∧
      ∃ C : ℝ, 0≤C ∧ ∀ e : ℝ, 0<e → e≤1 → ∃ d>0, ∀ A : NewtonDeckAmbient,
        (∀ p, p+newtonAmbientDeck∈A.tube ↔ p∈A.tube) →
        (∀ p∈K, complexReferenceGauge m δ p∈A.tube) →
        (∀ p∈K, ‖A.G (complexReferenceGauge m δ p)-
          complexLiteralReference m δ ε η (complexReferenceGauge m δ p)‖≤d) →
        let B := G.transport A
        (∀ ν∈Icc lo hi, NewtonUniformSeedJets B a ν (R/2) C ∧
          NewtonProjectedScaleJets B a ν (R/2) C) ∧
        ∀ ν∈Ioo lo hi, ∀ θ : ℂ, |θ.im|≤a →
          let p := newtonSeedInput ν θ
          ‖B.G p-complexLiteralReference m 0 ε η p‖≤e ∧
          ‖B.first p-complexReferenceAxisJet m 0 ε θ 0‖≤e*(6/R) ∧
          ‖B.first p newtonAmbientAngleUnit-newtonTangentUnit‖≤e*(6/R) ∧
          ‖B.second p newtonAmbientAngleUnit‖≤e*(6/R)^2 ∧
          ‖B.second p ambientSlowDirection ambientFastDirection‖≤e*(6/R)^2 ∧
          ‖B.second p ambientSlowDirection ambientSlowDirection-(0,0,-(2*(ε:ℂ)))‖≤e*(6/R)^2 := by
  let a' := (a+W)/2
  have ha' : a<a' := by dsimp [a']; linarith
  have haW' : a'<W := by dsimp [a']; linarith
  obtain ⟨G,hG⟩ := referenceGauge_common_coordinates hm δ W (isCompact_Icc (a:=lo) (b:=hi))
  let A₀ := entireLiteralAmbient m δ ε η
  let B₀ := G.transport A₀
  have hAxis : GaugeAxisReferenceAgreement B₀ m ε η W (Icc lo hi) :=
    G.transport_literal_reference_axis hm ε η W hG
  have hBall (ν) (hν : ν∈Icc lo hi) (z) (hz : z∈fourierStrip W) :
      newtonSeedInput ν z∈B₀.tube := (hAxis ν hν z hz 0 0).1
  have hd₀ : ∀ p, p+newtonAmbientDeck∈A₀.tube ↔ p∈A₀.tube := by
    intro p
    exact iff_of_true (mem_univ _) (mem_univ _)
  obtain ⟨R,hR,K,hK,hK₀,hUniform⟩ := G.transport_stable_uniform_seed_balls A₀ hd₀ haW'
    (isCompact_Icc (a:=lo) (b:=hi)) hBall
  obtain ⟨d₀,_,hInitial⟩ := hUniform 1 one_pos
  have hBall₀ (ν) (hν : ν∈Icc lo hi) (z) (hz : z∈fourierStrip a') :
      closedBall (newtonSeedInput ν z) R⊆B₀.tube := by
    have h := hInitial A₀ hd₀ (fun _ _ => mem_univ _) (fun p _ => by rw [sub_self,norm_zero]; positivity)
    exact fun p hp => (h ν hν z hz.le p hp).2.1
  let H := B₀.G-(phaseAffine : NewtonParameterizedState→NewtonFrameVec)
  have hH : ContinuousOn H B₀.tube := B₀.analytic.continuousOn.sub phaseAffine.continuous.continuousOn
  have hPer (p) (hp : p∈B₀.tube) : H (p+newtonAmbientDeck)=H p := by
    change B₀.G (p+newtonAmbientDeck)-phaseAffine (p+newtonAmbientDeck)=B₀.G p-phaseAffine p
    rw [B₀.deckValue p hp,map_add,phaseAffine_deck,add_sub_add_right_eq_sub]
  obtain ⟨M,hM,hRef⟩ := uniform_deck_seed_field_on_angles B₀ ha' isCompact_Icc hBall₀ hH hPer
  let P := max 1 (20/R)
  let C := (M+1)*P^4+1
  have hP : 1≤P := le_max_left _ _
  have hC : 0≤C := by dsimp [C]; positivity
  refine ⟨G,R,hR,K,hK,(fun p hp => (hK₀ hp).1),C,hC,fun e he he₁ => ?_⟩
  obtain ⟨d,hd,hD⟩ := hUniform e he
  refine ⟨d,hd,fun A hDeck hDom hClose => ?_⟩
  let B := G.transport A
  let H' := B.G-(phaseAffine : NewtonParameterizedState→NewtonFrameVec)
  have h := hD A hDeck hDom hClose
  have hRaw (ν) (hν : ν∈Icc lo hi) (z) (hz : |z.im|≤a) :
      ∀ p∈closedBall (newtonSeedInput ν z) (R/2), ∀ j : ℕ,
      1≤j → j≤4 → ‖iteratedFDeriv ℂ j B.G p‖≤C := by
    let q := newtonSeedInput ν z
    have hSub : ball q R⊆B.tube :=
      fun p hp => (h ν hν z (hz.trans ha'.le) p (ball_subset_closedBall hp)).1
    have hHa : AnalyticOnNhd ℂ H' (ball q R) :=
      (B.analytic.mono hSub).sub (fun p _ => phaseAffine.analyticAt p)
    have hHSup (p) (hp : p∈ball q R) : ‖H' p‖≤M+1 := by
      have hp' := ball_subset_closedBall hp
      have hh := (h ν hν z (hz.trans ha'.le) p hp').2.2
      have hRem := hRef ν hν z hz p hp'
      have heq : H' p=H p+(B.G p-B₀.G p) := by
        change B.G p-phaseAffine p=(B₀.G p-phaseAffine p)+(B.G p-B₀.G p)
        abel
      rw [heq]
      exact (norm_add_le _ _).trans (add_le_add hRem (hh.trans he₁))
    intro p hp j hj hj₄
    have hd' : 0<R/10 := by positivity
    have hp' : p∈ball q (R-(j:ℝ)*(R/10)) := by
      have hj' : (j:ℝ)≤4 := by exact_mod_cast hj₄
      have hmul := mul_le_mul_of_nonneg_right hj' hd'.le
      exact (mem_closedBall.mp hp).trans_lt (by linarith only [hmul,hR])
    have jh := analytic_iterated_jet_sup_bound hd' (by positivity : 0≤M+1) hHa hHSup j p hp'
    have hh : 2/(R/10)=20/R := by field_simp [hR.ne']; ring
    rw [hh] at jh
    have hPj : (20/R)^j≤P^4 :=
      (pow_le_pow_left₀ (by positivity) (le_max_right _ _) _).trans (pow_le_pow_right₀ hP hj₄)
    have hHB : B.G=H'+phaseAffine := (sub_add_cancel _ _).symm
    have hHa' : ContDiffAt ℂ j H' p :=
      (hHa _ (ball_subset_ball (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) hd'.le)) hp')).contDiffAt
    rw [hHB,iteratedFDeriv_add_apply hHa' phaseAffine.contDiff.contDiffAt]
    exact (norm_add_le _ _).trans (add_le_add (jh.trans (mul_le_mul_of_nonneg_left hPj (by positivity)))
      (phaseAffine_positive_jet_le p hj))
  refine ⟨?_,?_⟩
  · intro ν hν
    apply newton_seed_bundles_of_positive_jets B (by positivity) hC _ (hRaw ν hν)
    intro z hz p hp
    exact (h ν hν z (hz.trans ha'.le) p
      (closedBall_subset_closedBall (by linarith only [hR]) hp)).1
  · intro ν hν θ hθ
    have hν' : ν∈Icc lo hi := Ioo_subset_Icc_self hν
    exact gauged_seed_tests_of_sup_ball hAxis hν (hθ.trans_lt ha) hR he.le
      (fun p hp => (h ν hν' θ (hθ.trans ha'.le) p (ball_subset_closedBall hp)).1)
      (fun p hp => (h ν hν' θ (hθ.trans ha'.le) p (ball_subset_closedBall hp)).2.1)
      (fun p hp => (h ν hν' θ (hθ.trans ha'.le) p (ball_subset_closedBall hp)).2.2)

/-- Read the actual zero-shear tube record from the uniform
ordinary/projected estimates and the small seed entries. The
condition that conflicted with the physical angular window is
now the identity that the reference shear is zero. -/
theorem zero_shear_tube_data_of_seed_bundles
    (A : NewtonDeckAmbient) {a ν r C m ε σ σ₂ ρ D : ℝ}
    (J : NewtonUniformSeedJets A a ν r C) (H : NewtonProjectedScaleJets A a ν r C)
    (hρ : 0≤ρ) (hρ₁ : ρ≤1/16) (hDr : D≤r) (hDρ : D≤ρ)
    (hσ₂ : 0≤σ₂) (hRoom : σ+C*D≤ρ)
    (h1 : ∀ z∈fourierStrip a, ‖A.first (newtonSeedInput ν z)-complexReferenceAxisJet m 0 ε z 0‖≤σ)
    (hf : ∀ z∈fourierStrip a, ‖A.second (newtonSeedInput ν z) ambientSlowDirection ambientFastDirection‖≤σ₂)
    (hs : ∀ z∈fourierStrip a,
      ‖A.second (newtonSeedInput ν z) ambientSlowDirection ambientSlowDirection-(0,0,-(2*(ε:ℂ)))‖≤σ₂) :
    NewtonLiteralTubeData A a ν m 0 ε r C σ σ₂ ρ D := by
  refine ⟨J,h1,?_,?_,hρ,hρ₁,hDr,hDρ,hRoom⟩
  · refine ⟨⟨J.radius,J.bound_nonneg,(fun z hz => J.tube z hz.le),
      (fun z hz p hp => J.second z hz.le p hp),h1⟩,J.bound_nonneg,hσ₂,?_,hf,hs⟩
    intro z hz p hp w hw
    have hpt := J.tube z hz.le hp
    have hps := H.bound (⟨z,hz⟩ : fourierStrip a) w hw p hp
    have hns : ‖ambientSlowDirection‖=1 := by norm_num [ambientSlowDirection,newtonSlowUnit,Prod.norm_def]
    change ‖fderiv ℂ (A.hessianEntry ambientSlowDirection w) p‖ ≤ C
    apply ContinuousLinearMap.opNorm_le_bound _ J.bound_nonneg
    intro v
    rw [←A.projectedThirdJet_eval w v ambientSlowDirection hpt]
    have h := (A.projectedThirdJet w p v).le_opNorm ambientSlowDirection
    rw [hns,mul_one] at h
    exact h.trans (((A.projectedThirdJet w p).le_opNorm v).trans
      (mul_le_mul_of_nonneg_right hps (norm_nonneg _)))
  · intro z _
    simpa only [complexReferenceShear,Complex.ofReal_zero,zero_mul,norm_zero] using hρ

#print axioms uniform_gauged_ordinary_and_projected_seed_bounds
#print axioms zero_shear_tube_data_of_seed_bundles

end
end CoupledNewtonData
end BasinCrisis
