import NT.DynamicalSystems.BasinCrisis.NewtonSeedScaleAngularDefect
import NT.DynamicalSystems.BasinCrisis.NewtonSeedAngularDefect
import NT.DynamicalSystems.BasinCrisis.NewtonPairedStepBudget

namespace BasinCrisis
namespace CoupledNewtonData

open Set Metric

noncomputable section

/-- The initialized seed retains the identity of its path and
unscaled logarithm for the subsequent two-angle comparison. -/
structure NewtonReadyAngleSeed
    {A : NewtonDeckAmbient} {s w a α L δ ε r C σ σ₂ ρ D : ℝ} {hw : 0 < w}
    (tube : NewtonLiteralTubeData A a α L δ ε r C σ σ₂ ρ D)
    (hOuter : newtonMeasuredOuter s w 0 ≤ a) (E : ℝ) where
  old : NewtonOldState (newtonLiteralSeedPath A tube.jets hOuter) (newtonMeasuredActive_lt s hw 0) α
  degree : old.L = L
  logZero : old.scaleLog = 0
  pathReal : (newtonLiteralSeedPath A tube.jets hOuter).Real
  logReal : NewtonStripReal old.scaleLog
  view_eq : newtonActiveSample (newtonMeasuredActive_lt s hw 0)
    (newtonLiteralSeedPath A tube.jets hOuter).k old.scaleLog
    (newtonLiteralSeedPath A tube.jets hOuter).μ (newtonLiteralSeedPath A tube.jets hOuter).ν =
      newtonActiveSeed (newtonFiveWork s w 0 0) α
  conjugacy : ∀ z ∈ fourierStrip (newtonMeasuredOuter s w 0), ‖newtonSeedConjugacyDefect A α z‖ ≤ E/2
  scale : ‖(newtonSampleScaleDefect old.slowFrame old.scaleLog).val‖ ≤ E

namespace NewtonReadyAngleSeed

variable {A : NewtonDeckAmbient} {s w a α L δ ε r C σ σ₂ ρ D E : ℝ} {hw : 0 < w}
    {tube : NewtonLiteralTubeData A a α L δ ε r C σ σ₂ ρ D}
    {hOuter : newtonMeasuredOuter s w 0 ≤ a}

/-- The ready seed defines the literal zeroth mesh stage. -/
def stage (S : NewtonReadyAngleSeed (hw:=hw) tube hOuter E) : NewtonLiteralStage A s w α L E hw 0 := by
  let I := newtonLiteralSeedPath A tube.jets hOuter
  refine ⟨I,rfl,S.old,S.degree,S.pathReal,S.logReal,?_,S.scale⟩
  intro z hz
  change ‖A.G (newtonLiftPath (0:NewtonAnalyticVector (newtonMeasuredOuter s w 0)) 0 (α:ℂ) z)-
    newtonLiftEmbedding (0:NewtonAnalyticVector (newtonMeasuredOuter s w 0)) (z+(α:ℂ))‖ ≤ _
  rw [newtonLiftPath,newtonLiftEmbedding_zero,newtonLiftEmbedding_zero]
  exact S.conjugacy z hz

theorem stage_view (S : NewtonReadyAngleSeed (hw:=hw) tube hOuter E) :
    S.stage.view = newtonActiveSeed (newtonFiveWork s w 0 0) α := S.view_eq

end NewtonReadyAngleSeed

set_option maxHeartbeats 1650000 in
set_option maxRecDepth 3400 in
theorem literal_ready_angle_seed
    {A : NewtonDeckAmbient} {s w a α L δ ε r C σ σ₂ ρ D E η : ℝ} {hw : 0 < w}
    (hA : NewtonAmbientReal A)
    (tube : NewtonLiteralTubeData A a α L δ ε r C σ σ₂ ρ D)
    (hOuter : newtonMeasuredOuter s w 0 ≤ a) (hL : 3 ≤ L)
    (hσ : 0 ≤ σ) (hσ₁ : σ ≤ 1/8) (hσρ : σ ≤ ρ) (hσE : 2*σ ≤ E)
    (hValue : ∀ z ∈ fourierStrip (newtonMeasuredOuter s w 0), ‖A.G (newtonSeedInput α z)-
      complexLiteralReference L δ ε η (newtonSeedInput α z)‖ ≤ σ) :
    Nonempty (NewtonReadyAngleSeed (hw:=hw) tube hOuter E) := by
  obtain ⟨X,hDegree,hZero,hI,hReal,hSeed,hDef,hScale⟩ :=
    literal_seed_old_state A hA tube hOuter (newtonMeasuredActive_lt s hw 0) hL hσ hσ₁ hσρ hValue
  refine ⟨⟨X,hDegree,hZero,hI,hReal,hSeed,?_,hScale.trans hσE⟩⟩
  intro z hz
  have h := hDef z hz
  change ‖A.G (newtonLiftPath (0:NewtonAnalyticVector (newtonMeasuredOuter s w 0)) 0 (α:ℂ) z)-
    newtonLiftEmbedding (0:NewtonAnalyticVector (newtonMeasuredOuter s w 0)) (z+(α:ℂ))‖ ≤ σ at h
  rw [newtonLiftPath,newtonLiftEmbedding_zero,newtonLiftEmbedding_zero] at h
  exact h.trans (by linarith)

def newtonSeedMidWidth (s w : ℝ) : ℝ :=
  (newtonFiveWork s w 0 0+newtonMeasuredOuter s w 0)/2

theorem newton_seed_mid_widths {s w : ℝ} (hw : 0 < w) :
    newtonFiveWork s w 0 0 < newtonSeedMidWidth s w ∧
      newtonSeedMidWidth s w < newtonMeasuredOuter s w 0 := by
  have h := newtonMeasuredActive_lt s hw 0
  unfold newtonSeedMidWidth
  constructor <;> linarith

set_option maxHeartbeats 2050000 in
set_option maxRecDepth 4400 in
/-- The actual initial sampled states obey the mixed residual bound
using the angle derivative of the seed map and the angle derivative
of its first jet. The slow graphs are those of their own raw seeds. -/
theorem literal_ready_seed_pair_residual
    {A : NewtonDeckAmbient} {s w a α β L δ ε r C σ σ₂ ρ D E η lo hi Dangle : ℝ}
    {hw : 0 < w}
    (hA : NewtonAmbientReal A) (tx : NewtonLiteralTubeData A a α L δ ε r C σ σ₂ ρ D)
    (ty : NewtonLiteralTubeData A a β L δ ε r C σ σ₂ ρ D)
    (hOuter : newtonMeasuredOuter s w 0 ≤ a)
    (X : NewtonReadyAngleSeed (hw:=hw) tx hOuter E) (Y : NewtonReadyAngleSeed (hw:=hw) ty hOuter E)
    (hα : α ∈ Icc lo hi) (hβ : β ∈ Icc lo hi) (hL : 3 ≤ L)
    (hσ : 0 ≤ σ) (hσ₁ : σ ≤ 1/8) (hσρ : σ ≤ ρ) (hD : 0 ≤ Dangle)
    (hValue : ∀ θ ∈ Icc lo hi, ∀ z ∈ fourierStrip (newtonMeasuredOuter s w 0),
      ‖A.G (newtonSeedInput θ z)-complexLiteralReference L δ ε η (newtonSeedInput θ z)‖ ≤ σ)
    (hTube : ∀ θ ∈ Icc lo hi, ∀ z : fourierStrip (newtonMeasuredOuter s w 0), newtonSeedInput θ z ∈ A.tube)
    (hColumn : ∀ θ ∈ Icc lo hi, ∀ z : fourierStrip (newtonMeasuredOuter s w 0),
      ‖A.first (newtonSeedInput θ z) newtonAmbientAngleUnit-newtonTangentUnit‖ ≤ E)
    (hDer : ∀ θ ∈ Icc lo hi, ∀ z : fourierStrip (newtonMeasuredOuter s w 0),
      ‖A.second (newtonSeedInput θ z) ((0,0,1):NewtonParameterizedState)‖ ≤ Dangle)
    (hSeedCost : 3*Dangle+σ/((newtonSeedMidWidth s w-newtonFiveWork s w 0 0)/2)/2 ≤ E) :
    NewtonLiteralPairResidual X.stage Y.stage (E*|α-β|) := by
  obtain ⟨hst,ht⟩ := newton_seed_mid_widths (s:=s) hw
  have hScale := literal_seed_scale_from_tube_tests A hA tx ty hOuter hOuter X.old Y.old hst ht ht
    X.logZero Y.logZero hL hσ hσ₁ hσρ hσρ (hValue α hα) (hValue β hβ) hα hβ hD
    (fun z θ hθ => hTube θ hθ (stripInclusion ht.le z))
    (fun z θ hθ => hDer θ hθ (stripInclusion ht.le z))
  have hScale' := hScale.trans (mul_le_mul_of_nonneg_right hSeedCost (abs_nonneg _))
  exact literal_seed_pair_residual_of_columns X.stage Y.stage hα hβ rfl rfl rfl rfl rfl rfl
    (fun z θ hθ => hTube θ hθ z) (fun z θ hθ => hColumn θ hθ z) hScale'

#print axioms literal_ready_angle_seed
#print axioms literal_ready_seed_pair_residual

end
end CoupledNewtonData
end BasinCrisis
