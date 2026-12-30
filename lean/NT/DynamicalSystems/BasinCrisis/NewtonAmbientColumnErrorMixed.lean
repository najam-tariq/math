import NT.DynamicalSystems.BasinCrisis.NewtonProjectedHigherJets
import NT.DynamicalSystems.BasinCrisis.NewtonAmbientMixedRemainders
import NT.DynamicalSystems.BasinCrisis.NewtonCanonicalPhysicalScaleReads

namespace BasinCrisis
namespace CoupledNewtonData

open Metric Set

noncomputable section

private theorem movingTripleBound_of_max {u : NewtonFrameVec} {B : ℝ} (h : ‖u‖ ≤ B) :
    movingTripleBound u B := by
  simpa only [movingTripleBound,Prod.norm_def,max_le_iff] using h

def NewtonScaleData.ambientColumnError {s α : ℝ} (W : NewtonScaleData s α) :
    MovingFrameColumns (StripFunction s) :=
  (W.Y.delta W.X).delta W.H

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 4000 in
/-- The two actual sampled ambient column errors have a uniform mixed
bound. The tangent component cancels exactly. The remainder of each
fixed normal column is compared on the common seed balls. -/
theorem mixed_ambient_scale_columns_of_seed_balls
    {s a R α β μ ν μ' ν' θ r : ℝ} (ha : a < R) (hs : s ≤ a)
    (A : NewtonDeckAmbient)
    (hBall : ∀ z ∈ fourierStrip R, closedBall (newtonSeedInput θ z) r ⊆ A.tube) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {I : NewtonConjugacyData s α μ ν} {J : NewtonConjugacyData s β μ' ν'}
        {W : NewtonScaleData s α} {Z : NewtonScaleData s β}
        (IRead : NewtonConjugacyReads I) (JRead : NewtonConjugacyReads J)
        (U : NewtonScaleAmbientReads I W) (V : NewtonScaleAmbientReads J Z),
      I.D = A.first → J.D = A.first → U.J = A.second → V.J = A.second →
      ∀ {M B D : ℝ}, 0 ≤ M → 0 ≤ B → 0 ≤ D →
      (∀ z : fourierStrip s, I.bareOld z ∈ closedBall (newtonSeedInput θ z) (r-M)) →
      (∀ z : fourierStrip s, J.bareOld z ∈ closedBall (newtonSeedInput θ z) (r-M)) →
      (∀ z : fourierStrip s, ‖I.physicalIncrement z‖ ≤ M) →
      (∀ z : fourierStrip s, ‖J.physicalIncrement z‖ ≤ M) →
      (∀ z : fourierStrip s, ‖I.bareOld z-J.bareOld z‖ ≤ B) →
      (∀ z : fourierStrip s, ‖I.physicalIncrement z-J.physicalIncrement z‖ ≤ D) →
      MovingFrameBound (W.ambientColumnError.delta Z.ambientColumnError) (C*M*D+C*M^2*B) := by
  obtain ⟨C₁,hC₁,hCfast⟩ := A.uniform_projected_higher_jets ha ambientFastDirection hBall
  obtain ⟨C₂,hC₂,hCslow⟩ := A.uniform_projected_higher_jets ha ambientSlowDirection hBall
  let C := 25*max C₁ C₂
  have hC : 0 ≤ C := by unfold C; exact mul_nonneg (by norm_num) (hC₁.trans (le_max_left _ _))
  refine ⟨C,hC,?_⟩
  intro I J W Z IRead JRead U V hID hJD hUJ hVJ M B D hM hB hD hX hY hInc hInc' hBase hDelta
  have hb : 0 ≤ C*M*D+C*M^2*B := by positivity
  apply movingFrameBound_of_evaluation hb
  intro z
  have hz : |(z:ℂ).im| ≤ a := z.property.le.trans hs
  have hb' := hBall z (hz.trans_lt ha)
  let x := I.bareOld z
  let y := J.bareOld z
  let u := I.physicalIncrement z
  let v := J.physicalIncrement z
  have compare (w : NewtonParameterizedState)
      (h : ∀ x ∈ closedBall (newtonSeedInput θ z) r,
        HasFDerivAt (A.projectedHessian w) (A.projectedThirdJet w x) x ∧
        ‖A.projectedThirdJet w x‖ ≤ C)
      (hl : ∀ x ∈ closedBall (newtonSeedInput θ z) r, ∀ y ∈ closedBall (newtonSeedInput θ z) r,
        ‖A.projectedThirdJet w x-A.projectedThirdJet w y‖ ≤ C*‖x-y‖) :
      ‖(A.first (x+u) w-A.first x w-A.second x u w)-
        (A.first (y+v) w-A.first y w-A.second y v w)‖ ≤ C*M*D+C*M^2*B := by
    have e := A.mixed_first_column_taylor_on_ball (d:=w) (A.projectedThirdJet w)
      hb' hC hC (hX z) (hY z) (hInc z) (hInc' z)
      (fun v hv => (h v hv).1) (fun v hv => (h v hv).2) hl
    have hv : ‖v‖^2 ≤ M^2 := by gcongr; exact hInc' z
    exact e.trans (add_le_add (mul_le_mul_of_nonneg_left (hDelta z) (mul_nonneg hC hM))
      (mul_le_mul (mul_le_mul_of_nonneg_left hv hC) (hBase z) (norm_nonneg _) (by positivity)))
  have hc (N : ℝ) (hN : 25*N ≤ C) (w : NewtonParameterizedState)
      (h : (∀ x ∈ closedBall (newtonSeedInput θ z) r,
        HasFDerivAt (A.projectedHessian w) (A.projectedThirdJet w x) x ∧
        ‖A.projectedThirdJet w x‖ ≤ 25*N) ∧
      (∀ x ∈ closedBall (newtonSeedInput θ z) r, ∀ y ∈ closedBall (newtonSeedInput θ z) r,
        ‖A.projectedThirdJet w x-A.projectedThirdJet w y‖ ≤ (25*N)*‖x-y‖)) :=
    compare w (fun p hp => ⟨(h.1 p hp).1,(h.1 p hp).2.trans hN⟩)
      (fun p hp q hq => (h.2 p hp q hq).trans (mul_le_mul_of_nonneg_right hN (norm_nonneg _)))
  have h₁ := hc C₁ (mul_le_mul_of_nonneg_left (le_max_left C₁ C₂) (by norm_num))
    ambientFastDirection (hCfast _ hz)
  have h₂ := hc C₂ (mul_le_mul_of_nonneg_left (le_max_right C₁ C₂) (by norm_num))
    ambientSlowDirection (hCslow _ hz)
  rw [NewtonScaleData.ambientColumnError,NewtonScaleData.ambientColumnError,
    movingFrameEvaluation_delta,movingFrameEvaluation_delta,movingFrameEvaluation_delta,
    movingFrameEvaluation_delta,movingFrameEvaluation_delta,U.oldColumn,U.newColumn,U.predictColumn,
    V.oldColumn,V.newColumn,V.predictColumn,I.newState_eq IRead,J.newState_eq JRead,hID,hJD,hUJ,hVJ]
  refine ⟨?_,movingTripleBound_of_max h₁,movingTripleBound_of_max h₂⟩
  apply movingTripleBound_of_max
  change ‖((U.newTangent z-I.samples.tangent z)-(U.newTangent z-I.samples.tangent z))-
    ((V.newTangent z-J.samples.tangent z)-(V.newTangent z-J.samples.tangent z))‖ ≤ _
  simpa only [sub_self,norm_zero] using hb

#print axioms mixed_ambient_scale_columns_of_seed_balls

end
end CoupledNewtonData
end BasinCrisis
