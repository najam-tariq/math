import NT.DynamicalSystems.BasinCrisis.NewtonUniformConjugacy
import NT.DynamicalSystems.BasinCrisis.MovingFrameAmbient

namespace BasinCrisis
namespace CoupledNewtonData

open Set Metric
noncomputable section

/-- Analytic scale data of the old and new states of the same
physical Newton step. -/
structure NewtonScaleData (s α : ℝ) where
  X : MovingFrameColumns (StripFunction s)
  Y : MovingFrameColumns (StripFunction s)
  H : MovingFrameColumns (StripFunction s)
  hx : ∀ z, (1/2:ℝ) ≤ ‖X.tangent.1 z‖
  hy : ∀ z, (1/2:ℝ) ≤ ‖Y.tangent.1 z‖
  L : ℝ
  hL : 3 ≤ L
  P : StripFunction s
  Q : StripFunction s
  V : StripFunction s
  h : StripFunction s
  η : StripFunction s

namespace NewtonScaleData
variable {s α : ℝ}

def oldNormal (W : NewtonScaleData s α) : NormalBlock (StripFunction s) :=
  framedNormalBlock (framedStripReciprocal W.X W.hx) W.X

def newNormal (W : NewtonScaleData s α) : NormalBlock (StripFunction s) :=
  framedNormalBlock (framedStripReciprocal W.Y W.hy) W.Y

def predictedNormal (W : NewtonScaleData s α) : NormalBlock (StripFunction s) :=
  framedNormalVariation (framedStripReciprocal W.X W.hx) W.X W.H

end NewtonScaleData

structure NewtonScaleEquations {s α : ℝ} (W : NewtonScaleData s α) : Prop where
  holoX : HolomorphicMovingFrame W.X
  holoY : HolomorphicMovingFrame W.Y
  nearOld : NearStripNormal s W.oldNormal W.L
  nearNew : NearStripNormal s W.newNormal W.L
  Psmall : ‖W.P‖ ≤ 1/4
  Qsmall : ‖W.Q‖ ≤ 1/4
  Pholo : StripHolomorphic W.P
  oldGraph : SlowGraphEquation α W.oldNormal W.P
  newGraph : SlowGraphEquation α W.newNormal W.Q
  slope : SlowLinearEquation α W.oldNormal W.predictedNormal W.P W.V
  solved :
    let n := slowBaseN W.oldNormal W.P
    let hn : ∀ z, ‖n z-1‖ ≤ 5/32 := fun z =>
      (slow_graph_triangularization W.hL nearOld Psmall oldGraph z).2.1
    (stripSlowLog n hn+W.h-stripShift α W.h)+(W.η-stripShift α W.η)+
      stripSlowLogVariation n (slowMultiplierLinearVariation W.oldNormal W.predictedNormal W.P W.V) hn = 0

def NewtonScaleData.newDefect {s α : ℝ} (W : NewtonScaleData s α) (q : NewtonScaleEquations W) : StripFunction s :=
  let m := slowBaseN W.newNormal W.Q
  let hm : ∀ z, ‖m z-1‖ ≤ 5/32 := fun z =>
    (slow_graph_triangularization W.hL q.nearNew q.Qsmall q.newGraph z).2.1
  stripSlowLog m hm+(W.h+W.η)-stripShift α (W.h+W.η)

namespace NewtonConjugacyData

variable {s α μ ν : ℝ}

def newState (I : NewtonConjugacyData s α μ ν) (z : ℂ) : NewtonParameterizedState :=
  (I.Knew z,(μ:ℂ)+I.p.2.2.2.1,(ν:ℂ)+I.p.2.2.2.2)

def physicalIncrement (I : NewtonConjugacyData s α μ ν) (z : fourierStrip s) : NewtonParameterizedState :=
  (I.currentFrame z (newtonDirectionAt I.p z),I.p.2.2.2.1,I.p.2.2.2.2)

theorem newState_eq {I : NewtonConjugacyData s α μ ν} (h : NewtonConjugacyReads I)
    (z : fourierStrip s) : I.newState z = I.bareOld z+I.physicalIncrement z := by
  unfold newState bareOld physicalIncrement
  rw [h.updated z]
  rfl

end NewtonConjugacyData

/-- The old, new and predicted columns here are sampled at the
same actual points and increment used in the conjugacy equation. -/
structure NewtonScaleAmbientReads {s α μ ν : ℝ} (I : NewtonConjugacyData s α μ ν)
    (W : NewtonScaleData s α) where
  newTangent : fourierStrip s → NewtonFrameVec
  actualTangent : ∀ z, HasDerivAt I.Knew (newTangent z) ((z:ℂ)+(α:ℂ))
  J : NewtonParameterizedState →
    NewtonParameterizedState →L[ℂ] (NewtonParameterizedState →L[ℂ] NewtonFrameVec)
  oldColumn : ∀ z, movingFrameEvaluation W.X z =
    ambientMovingFrameColumns (I.D (I.bareOld z)) (I.samples.tangent z)
  newColumn : ∀ z, movingFrameEvaluation W.Y z =
    ambientMovingFrameColumns (I.D (I.newState z)) (newTangent z)
  predictColumn : ∀ z, movingFrameEvaluation W.H z =
    ambientMovingFrameColumns (J (I.bareOld z) (I.physicalIncrement z)) (newTangent z-I.samples.tangent z)
  oldSlope : ∀ z, W.P z = I.samples.tilt z
  oldScale : ∀ z, W.h z = I.samples.scaleLog z

structure NewtonScaleCosts {s α μ ν : ℝ} {I : NewtonConjugacyData s α μ ν}
    {W : NewtonScaleData s α} (A : NewtonScaleAmbientReads I W) (K ρ r : ℝ) : Prop where
  physical : ∀ z, ‖I.physicalIncrement z‖ ≤ ρ
  room : ρ ≤ r
  tangent : ∀ z, ‖A.newTangent z-I.samples.tangent z‖ ≤ K*ρ
  ambient : ∀ (z : fourierStrip s) u,
    u ∈ closedBall (I.bareOld z) r → HasFDerivAt I.D (A.J u) u
  ambientLip : ∀ (z : fourierStrip s) u,
    u ∈ closedBall (I.bareOld z) r → ‖A.J u-A.J (I.bareOld z)‖ ≤ K*‖u-I.bareOld z‖
  ambientBound : ∀ z : fourierStrip s, ‖A.J (I.bareOld z)‖ ≤ K
  tangentNormalFast : ‖W.X.tangent.2.1‖ ≤ 1
  tangentNormalSlow : ‖W.X.tangent.2.2‖ ≤ 1
  oldFastPhase : ‖W.X.fast.1‖ ≤ K
  oldSlowPhase : ‖W.X.slow.1‖ ≤ K
  newFastPhase : ‖W.Y.fast.1‖ ≤ K
  newSlowPhase : ‖W.Y.slow.1‖ ≤ K

set_option maxHeartbeats 1900000 in
/-- Uniform logarithmic estimate on the same corrected strip as the
actual conjugacy update, using the common physical step size. -/
theorem newton_uniform_actual_scale {s α μ ν K E r : ℝ}
    {I : NewtonConjugacyData s α μ ν} (hRead : NewtonConjugacyReads I)
    (W : NewtonScaleData s α) (hEq : NewtonScaleEquations W)
    (A : NewtonScaleAmbientReads I W)
    (hK : 2 ≤ K) (hE : 0 ≤ E) (hρ : K^49*E ≤ 1)
    (hCost : NewtonScaleCosts A K (K^49*E) r) :
    ‖W.newDefect hEq‖ ≤ K^114*E^2 := by
  let ρ := K^49*E
  have hK₀ : 0 ≤ K := by linarith
  have hρ₀ : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hh (z : fourierStrip s) :
      MovingFrameBound (movingFrameEvaluation (W.Y.delta W.X) z) (K^2*ρ) ∧
      MovingFrameBound (movingFrameEvaluation ((W.Y.delta W.X).delta W.H) z) (K*ρ^2) := by
    have hf := moving_frame_ambient_column_bounds (L:=K) (C:=K) hK₀
      ((hCost.physical z).trans hCost.room)
      (hCost.ambient z) (hCost.ambientLip z) (hCost.ambientBound z) (hCost.tangent z)
    have hbudget := newton_moving_frame_budget hK hρ₀ hρ (C:=K) (L:=K)
      (a:=K*ρ) le_rfl le_rfl le_rfl
    have hρ' := hCost.physical z
    have hmx : max (K*ρ)
        (K*‖I.physicalIncrement z‖+K*‖I.physicalIncrement z‖^2) ≤ K^2*ρ := by
      refine (max_le_max le_rfl ?_).trans hbudget.1
      have hs : ‖I.physicalIncrement z‖^2 ≤ ρ^2 := by gcongr
      exact add_le_add (mul_le_mul_of_nonneg_left hρ' hK₀) (mul_le_mul_of_nonneg_left hs hK₀)
    have hsq : K*‖I.physicalIncrement z‖^2 ≤ K*ρ^2 := by gcongr
    rw [movingFrameEvaluation_delta, movingFrameEvaluation_delta, movingFrameEvaluation_delta,
      A.oldColumn z, A.newColumn z, A.predictColumn z,I.newState_eq hRead z]
    exact ⟨movingFrameBound_mono hf.1 hmx,movingFrameBound_mono hf.2 hsq⟩
  have hMove : MovingFrameBound (W.Y.delta W.X) (K^2*ρ) :=
    movingFrameBound_of_evaluation (by positivity) (fun z => (hh z).1)
  have hPredict : MovingFrameBound ((W.Y.delta W.X).delta W.H) (K*ρ^2) :=
    movingFrameBound_of_evaluation (by positivity) (fun z => (hh z).2)
  have hs := moving_frame_scale_newton W.hL hEq.holoX hEq.holoY W.hx W.hy
    hCost.tangentNormalFast hCost.tangentNormalSlow hCost.oldFastPhase hCost.newFastPhase
    hCost.oldSlowPhase hCost.newSlowPhase hMove hPredict hEq.Psmall hEq.Qsmall hEq.Pholo W.h W.η
    hEq.nearOld hEq.nearNew hEq.oldGraph hEq.newGraph hEq.slope hEq.solved
  have hb := newton_scale_budget hK hE hρ₀ hK₀ (by positivity : 0 ≤ K^2*ρ)
    (by positivity : 0 ≤ K*ρ^2) le_rfl le_rfl le_rfl (show ρ ≤ K^49*E from le_rfl)
  exact hs.trans hb

/-- The certified physical step gives both nonlinear residual
estimates together, with one bound for the ambient increment. -/
theorem newton_uniform_pair_step {s α μ ν R K E r L : ℝ}
    (I : NewtonConjugacyData s α μ ν) (hRead : NewtonConjugacyReads I)
    (hCost : NewtonConjugacyCosts I R K E r L)
    (hK : 2 ≤ K) (hE : 0 ≤ E) (hE₁ : E ≤ 1) (hL : 0 ≤ L)
    (hρ : K^49*E ≤ 1)
    (hp : newtonDirectionSize I.p ≤ K^46*E)
    (hSolve : I.coeff.NewtonTopRows (newtonFast α I.fast) (newtonCohomology s α) I.p)
    (W : NewtonScaleData s α) (hEq : NewtonScaleEquations W)
    (A : NewtonScaleAmbientReads I W)
    (hScale : NewtonScaleCosts A K (K^49*E) r) :
    (∀ z : fourierStrip s, ‖I.newDefect z‖ ≤ K^114*E^2) ∧
      ‖W.newDefect hEq‖ ≤ K^114*E^2 ∧
      ∀ z : fourierStrip s, ‖I.Knew z-I.K z‖ ≤ K^49*E := by
  obtain ⟨hConj,hUpdate⟩ := newton_uniform_actual_conjugacy I hRead hCost hK hE hE₁ hL hp hSolve
  have hb : K^101*E^2 ≤ K^114*E^2 := budget_weight_mono hK (sq_nonneg E) (by decide)
  exact ⟨fun z => (hConj z).trans hb,newton_uniform_actual_scale hRead W hEq A hK hE hρ hScale,hUpdate⟩

#print axioms NewtonConjugacyData.newState_eq
#print axioms newton_uniform_actual_scale
#print axioms newton_uniform_pair_step

end
end CoupledNewtonData
end BasinCrisis
