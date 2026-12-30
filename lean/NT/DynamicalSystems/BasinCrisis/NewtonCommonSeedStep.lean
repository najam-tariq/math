import NT.DynamicalSystems.BasinCrisis.NewtonAdmitCorrectedPath
import NT.DynamicalSystems.BasinCrisis.NewtonLiteralPairedResiduals

namespace BasinCrisis

open Set Metric
noncomputable section

namespace NewtonUniformSeedJets

variable {A : NewtonDeckAmbient} {a α r C L δ ε σ σ₂ : ℝ}

def seedTube (J : NewtonUniformSeedJets A a α r C)
    (hJet : ∀ z ∈ fourierStrip a,
      ‖A.first (newtonSeedInput α z)-complexReferenceAxisJet L δ ε z 0‖ ≤ σ) :
    NewtonSeedTubeBounds A a α L δ ε r C σ :=
  ⟨J.radius,J.bound_nonneg,fun z hz => J.tube z hz.le,fun z hz => J.second z hz.le,hJet⟩

/-- The same tube constants control the two special vertical columns
used at the fixed third pivot and all columns used in the nonlinear
Taylor remainder. -/
theorem seedHessian (J : NewtonUniformSeedJets A a α r C)
    (hJet : ∀ z ∈ fourierStrip a,
      ‖A.first (newtonSeedInput α z)-complexReferenceAxisJet L δ ε z 0‖ ≤ σ)
    (η : ℝ) (hσ₂ : 0 ≤ σ₂)
    (hHess : ∀ z ∈ fourierStrip a, ‖A.second (newtonSeedInput α z) -
      fderiv ℂ (fderiv ℂ (complexLiteralReference L δ ε η)) (newtonSeedInput α z)‖ ≤ σ₂) :
    NewtonSeedHessianBounds A a α L δ ε r C σ C σ₂ := by
  apply NewtonSeedHessianBounds.of_reference_comparison (J.seedTube hJet) J.bound_nonneg hσ₂ _ η hHess
  intro z hz u hu w hw
  rcases hw with rfl | rfl
  · exact J.entries z hz.le u hu (2 : Fin 5) (1 : Fin 5)
  · exact J.entries z hz.le u hu (2 : Fin 5) (2 : Fin 5)

end NewtonUniformSeedJets

namespace CoupledNewtonData
namespace NewtonOldState

variable {R s α δ ε ρ a r C d T U K E : ℝ} {I : NewtonAdmissiblePath R} {h : s < R}

structure NewtonResidualBallBounds (I : NewtonAdmissiblePath R) (U r K : ℝ) : Prop where
  inTube : ∀ z : fourierStrip U, closedBall (newtonLiftPath I.k I.μ I.ν z) r ⊆ I.ambient.tube
  first : ∀ (z : fourierStrip U) v, v ∈ closedBall (newtonLiftPath I.k I.μ I.ν z) r → ‖I.ambient.first v‖ ≤ K
  second : ∀ (z : fourierStrip U) v, v ∈ closedBall (newtonLiftPath I.k I.μ I.ν z) r → ‖I.ambient.second v‖ ≤ K
  hessianLip : ∀ (z : fourierStrip U) v, v ∈ closedBall (newtonLiftPath I.k I.μ I.ν z) r →
    ‖I.ambient.second v-I.ambient.second (newtonLiftPath I.k I.μ I.ν z)‖ ≤
      K*‖v-newtonLiftPath I.k I.μ I.ν z‖

theorem residualBallBounds_of_seed (X : NewtonOldState I h α)
    (jets : NewtonUniformSeedJets I.ambient a α r C) (hs : s ≤ a) (hU : U ≤ s)
    (hState : dist (newtonActiveSample h I.k X.scaleLog I.μ I.ν) (newtonActiveSeed s α) ≤ d)
    (hd : d ≤ r) (hC : 25*C ≤ K) :
    NewtonResidualBallBounds I U (r-d) K := by
  have hc : C ≤ K := by linarith [jets.bound_nonneg]
  have hSeed (z : fourierStrip U) := X.active_path_seed_distance hU hState z
  have hz (z : fourierStrip U) : |(z:ℂ).im| ≤ a := z.property.le.trans (hU.trans hs)
  have hball (z : fourierStrip U) :
      closedBall (newtonLiftPath I.k I.μ I.ν z) (r-d) ⊆ closedBall (newtonSeedInput α z) r :=
    NewtonUniformSeedJets.moving_ball_subset_seed (hSeed z)
  exact ⟨fun z => (hball z).trans (jets.tube z (hz z)),
    fun z _ hv => (jets.first z (hz z) _ (hball z hv)).trans hc,
    fun z _ hv => (jets.second z (hz z) _ (hball z hv)).trans hc,
    fun z _ hv => (jets.moving_hessian_lipschitz (hz z) (hSeed z) hd hv).trans
      (mul_le_mul_of_nonneg_right hC (norm_nonneg _))⟩

/-- The solved rows attached to the actual retained correction. -/
structure NewtonLiteralCorrectionRows {R s T U α : ℝ} {I : NewtonAdmissiblePath R} {h : s < R}
    (X : NewtonOldState I h α) (hT : T ≤ s) (hUT : U < T)
    (p : NewtonDirections (NewtonAnalytic T)) (η : NewtonAnalytic U) : Prop where
  top : (X.coefficients.map (newtonRestrict hT)).NewtonTopRows
    (newtonFast α (newtonRestrict hT X.input.fastDiagonal)) (newtonCohomology T α) p
  scale : let J := X.logInputs hT (hUT.le.trans hT)
    newtonCohomology U α η + J.response hUT p =
      -newtonSampleScaleDefect J.F (newtonRestrict (hUT.le.trans hT) X.scaleLog)
  tangentMean : ∀ hT : 0 < T, newtonMean hT p.2.2.1 = 0
  scaleMean : ∀ hU : 0 < U, newtonMean hU η = 0

/-- Data of the actual next iterate after applying the two nonlinear
residual estimates on its new work strip. -/
structure NewtonAdmittedNext (X : NewtonOldState I h α) (hT : T ≤ s) (hUT : U < T)
    (p : NewtonDirections (NewtonAnalytic T)) (η : NewtonAnalytic U) (ρ D E' : ℝ) where
  path : NewtonAdmissiblePath T
  map_eq : path.ambient = I.ambient
  embedding_eq : path.k = X.correctedDisplacement hT p
  height_eq : path.μ = I.μ+p.2.2.2.1
  angle_eq : path.ν = I.ν+p.2.2.2.2
  path_real : path.Real
  scale_real : NewtonStripReal (X.correctedScaleLog (hUT.le.trans hT) η)
  distance : dist (newtonActiveSample hUT path.k (X.correctedScaleLog (hUT.le.trans hT) η)
    path.μ path.ν) (newtonActiveSeed U α) ≤ D
  near : NewtonLiteralFrameNeighborhood path hUT α X.L δ ε ρ
  scaleSmall : ‖(X.correctedScaleLog (hUT.le.trans hT) η).val‖ ≤ ρ
  conjugacy : ∀ z : fourierStrip U, ‖newtonLiteralConjugacyDefect path.ambient path.k path.μ path.ν α z‖ ≤ E'
  scale : ∃ (hy : ∀ z, (1/2:ℝ) ≤ ‖(newtonSampledColumns path hUT α).tangent.1.val z‖)
    (hn : NearStripNormal U ((newtonSampledColumns path hUT α).normal hy).stripValues X.L),
    ‖(newtonSampleScaleDefect ((newtonSampledColumns path hUT α).solveSlowFrame α hy X.large hn)
      (X.correctedScaleLog (hUT.le.trans hT) η)).val‖ ≤ E'
  rows : NewtonLiteralCorrectionRows X hT hUT p η

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4500 in
/-- Produce the new analytic path, its new near-normal frame, and
both physical residuals from a solved step and the same fixed seed
balls. The strip displacement budget controls the new frame. -/
theorem admitted_step_from_uniform_seed (X : NewtonOldState I h α) (hI : I.Real)
    (jets : NewtonUniformSeedJets I.ambient a α r C) (hs : s ≤ a)
    {σ D : ℝ} (hJet : ∀ z ∈ fourierStrip a,
      ‖I.ambient.first (newtonSeedInput α z)-complexReferenceAxisJet X.L δ ε z 0‖ ≤ σ)
    (hShear : ∀ z ∈ fourierStrip a, ‖complexReferenceShear δ z‖ ≤ ρ)
    (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1/16) (hDρ : D ≤ ρ) (hDr : D ≤ r) (hDJ : σ+C*D ≤ ρ)
    (hState : dist (newtonActiveSample h I.k X.scaleLog I.μ I.ν) (newtonActiveSeed s α) ≤ d)
    (A : NewtonLiteralFrameNeighborhood I h α X.L δ ε ρ)
    (hlog : ‖X.scaleLog.val‖ ≤ ρ) (hlogreal : NewtonStripReal X.scaleLog)
    (hT : T ≤ s) (hUT : U < T) (hK : 2 ≤ K) (hC : 25*C ≤ K)
    (hE : 0 ≤ E) (hE₁ : E ≤ 1)
    (hGap : 1/((T-U)/2) ≤ K) (hOldGap : 1/((R-U)/2) ≤ K)
    (hRoom : K^49*E ≤ r-d) (hStep : d+K^50*E ≤ D) (hSmall : K^49*E ≤ 1)
    (hDef : ∀ z ∈ fourierStrip R, ‖newtonLiteralConjugacyDefect I.ambient I.k I.μ I.ν α z‖ ≤ E)
    (hOldScale : ∀ z : fourierStrip s,
      ‖(newtonSampleScaleDefect X.slowFrame X.scaleLog).val z‖ ≤ E)
    (p : NewtonDirections (NewtonAnalytic T)) (hp : newtonDirectionSize p ≤ K^46*E) (hpr : NewtonDirectionReal p)
    (η : NewtonAnalytic U) (hη : ‖η.val‖ ≤ K^48*E) (hηr : NewtonStripReal η)
    (hRows : (X.coefficients.map (newtonRestrict hT)).NewtonTopRows
      (newtonFast α (newtonRestrict hT X.input.fastDiagonal)) (newtonCohomology T α) p)
    (hrow : let J := X.logInputs hT (hUT.le.trans hT)
      newtonCohomology U α η + J.response hUT p =
        -newtonSampleScaleDefect J.F (newtonRestrict (hUT.le.trans hT) X.scaleLog))
    (hpT : ∀ hT : 0 < T, newtonMean hT p.2.2.1 = 0)
    (hηU : ∀ hU : 0 < U, newtonMean hU η = 0) :
    Nonempty (NewtonAdmittedNext (δ:=δ) (ε:=ε) X hT hUT p η ρ D (K^114*E^2)) := by
  let hU := hUT.le.trans hT
  let I' := X.correctedPathFromSeedJets hT jets hs hState A hlog hK hE hRoom p hp
  let u' := X.correctedScaleLog hU η
  have hDistance : dist (newtonActiveSample hUT I'.k u' I'.μ I'.ν) (newtonActiveSeed U α) ≤ D :=
    (X.corrected_active_distance hState A hlog hT hUT hK hE hGap p hp η hη).trans hStep
  have ha : I'.ambient = I.ambient := rfl
  have hTube : NewtonSeedTubeBounds I'.ambient a α X.L δ ε r C σ := ha.symm ▸ jets.seedTube hJet
  have hb := NewtonLiteralFrameNeighborhood.of_active_distance (I:=I') (h:=hUT)
    hTube (hU.trans hs) hDr hDρ hρ₀ hρ₁ hDJ u' hDistance hShear
  have hy := hb.1.tangentLower
  have hn := hb.1.normal_near hy
  have hBall : NewtonResidualBallBounds I U (r-d) K :=
    X.residualBallBounds_of_seed jets hs hU hState
      (by linarith [show 0 ≤ K^49*E by positivity]) hC
  obtain ⟨hDef',hScale'⟩ := X.literal_pair_next_residuals hI hT hUT p η I' ha rfl rfl rfl hy hn
    A hlog hK hE hE₁ hp hGap hOldGap hRoom hSmall hDef hOldScale hRows hrow
    hBall.inTube hBall.first hBall.second hBall.hessianLip
  have hReal := X.correctedPathFromSeedJets_real hT jets hs hState A hlog hK hE hRoom p hp hI hlogreal hpr
  have hScaleReal := newtonStripReal_add (newtonStripReal_restrict hU hlogreal) hηr
  exact ⟨⟨I',ha,rfl,rfl,rfl,hReal,hScaleReal,hDistance,hb.1,hb.2.1,hDef',⟨hy,hn,hScale'⟩,⟨hRows,hrow,hpT,hηU⟩⟩⟩

#print axioms residualBallBounds_of_seed
#print axioms admitted_step_from_uniform_seed

end NewtonOldState
end CoupledNewtonData

#print axioms NewtonUniformSeedJets.seedHessian

end
end BasinCrisis
