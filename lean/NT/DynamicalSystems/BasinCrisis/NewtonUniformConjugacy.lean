import NT.DynamicalSystems.BasinCrisis.NewtonPairErrorBudget
import NT.DynamicalSystems.BasinCrisis.NewtonAmbientStep

namespace BasinCrisis
namespace CoupledNewtonData

open Set Metric

noncomputable section

/-- The ambient map and one old and corrected embedding, on the
actual work strip, with the solved conjugacy directions. -/
structure NewtonConjugacyData (s α μ ν : ℝ) where
  G : NewtonParameterizedState → NewtonFrameVec
  D : NewtonParameterizedState → NewtonParameterizedState →L[ℂ] NewtonFrameVec
  K : ℂ → NewtonFrameVec
  Knew : ℂ → NewtonFrameVec
  samples : NewtonFrameSamples s
  coeff : CoupledNewtonData (NewtonAnalytic s)
  fast : NewtonAnalytic s
  p : NewtonDirections (NewtonAnalytic s)

namespace NewtonConjugacyData

variable {s α μ ν : ℝ}

def bareOld (I : NewtonConjugacyData s α μ ν) (z : ℂ) : NewtonParameterizedState :=
  (I.K z,(μ:ℂ),(ν:ℂ))

def oldDefect (I : NewtonConjugacyData s α μ ν) (z : ℂ) : NewtonFrameVec :=
  I.G (I.bareOld z) - I.K (z+(α:ℂ))

def newDefect (I : NewtonConjugacyData s α μ ν) (z : ℂ) : NewtonFrameVec :=
  I.G (I.Knew z,(μ:ℂ)+I.p.2.2.2.1,(ν:ℂ)+I.p.2.2.2.2) - I.Knew (z+(α:ℂ))

def currentFrame (I : NewtonConjugacyData s α μ ν) (z : fourierStrip s) :
    NewtonFrameVec ≃ₗ[ℂ] NewtonFrameVec :=
  let w := stripTranslation s (-α) z
  newtonCoupledFrame (I.samples.tangent w) (I.samples.tangent_ne w)
    (I.samples.tilt z) (I.samples.scaleLog z)

def oldNormal (I : NewtonConjugacyData s α μ ν) (z : fourierStrip s) : NormalBlock ℂ :=
  newtonNormalBlock (I.samples.derivative z) (I.samples.tangent z) (I.samples.tangent_ne z)

def oldMultiplier (I : NewtonConjugacyData s α μ ν) (z : fourierStrip s) : ℂ :=
  newtonFrameSlowMultiplier (I.samples.derivative z) (I.samples.tangent z)
    (I.samples.tangent_ne z) (I.samples.tilt z)

def oldScaleDefect (I : NewtonConjugacyData s α μ ν) (z : fourierStrip s) : ℂ :=
  Complex.log (I.oldMultiplier z) + I.samples.scaleLog z - I.samples.scaleLogShift z

end NewtonConjugacyData

/-- Exact realization of the strip coefficients by the ambient data
at the current phase, together with compatibility of the shifted
frame and the updated embedding. -/
structure NewtonConjugacyReads {s α μ ν : ℝ} (I : NewtonConjugacyData s α μ ν) : Prop where
  rows : ReadsRetainedNewtonRows I.coeff I.fast I.samples (fun z => I.oldDefect z)
  derivative : ∀ z, I.samples.derivative z = (newtonStatePartial (I.D (I.bareOld z))).toLinearMap
  height : ∀ z, I.samples.heightParameter z = newtonHeightParameterColumn (I.D (I.bareOld z))
  angle : ∀ z, I.samples.angleParameter z = newtonAngleParameterColumn (I.D (I.bareOld z))
  tangent : ∀ z, HasDerivAt I.K (I.samples.tangent z) ((z:ℂ)+(α:ℂ))
  tiltShift : ∀ z, I.samples.tiltShift z = I.samples.tilt (stripTranslation s α z)
  scaleShift : ∀ z, I.samples.scaleLogShift z = I.samples.scaleLog (stripTranslation s α z)
  slope : ∀ z, (I.oldNormal z).lam*I.samples.tilt z+(I.oldNormal z).b =
    I.samples.tiltShift z*((I.oldNormal z).a+(I.oldNormal z).c*I.samples.tilt z)
  multiplier : ∀ z, ‖I.oldMultiplier z-1‖ ≤ 5/32
  updated : ∀ z : fourierStrip s, I.Knew z = I.K z + I.currentFrame z (newtonDirectionAt I.p z)

private theorem left_right_shift {s α : ℝ} (z : fourierStrip s) :
    stripTranslation s (-α) (stripTranslation s α z) = z := by
  apply Subtype.ext
  change (z:ℂ)+(α:ℂ)+((-α:ℝ):ℂ) = (z:ℂ)
  rw [Complex.ofReal_neg]
  ring

private theorem right_left_shift {s α : ℝ} (z : fourierStrip s) :
    ((stripTranslation s (-α) z : fourierStrip s):ℂ)+(α:ℂ) = (z:ℂ) := by
  change (z:ℂ)+((-α:ℝ):ℂ)+(α:ℂ) = (z:ℂ)
  rw [Complex.ofReal_neg]
  ring

theorem NewtonConjugacyReads.currentFrame_shift {s α μ ν : ℝ} {I : NewtonConjugacyData s α μ ν}
    (h : NewtonConjugacyReads I) (z : fourierStrip s) :
    I.currentFrame (stripTranslation s α z) = I.samples.shiftedFrame z := by
  simp only [NewtonConjugacyData.currentFrame, NewtonFrameSamples.shiftedFrame, left_right_shift,
    ← h.tiltShift, ← h.scaleShift]

/-- Quantitative preconditions for the conjugacy part of the solved
step. The Taylor tube is checked at the actual base points. -/
structure NewtonConjugacyCosts {s α μ ν : ℝ} (I : NewtonConjugacyData s α μ ν)
    (R K E r L : ℝ) : Prop where
  gap : s < R
  gapCost : 1/((R-s)/2) ≤ K
  oldAnalytic : DifferentiableOn ℂ I.oldDefect (fourierStrip R)
  oldBound : ∀ z ∈ fourierStrip R, ‖I.oldDefect z‖ ≤ E
  scaleBound : ∀ z, ‖I.oldScaleDefect z‖ ≤ E
  frameBound : ∀ z a, ‖I.currentFrame z a‖ ≤ K*‖a‖
  room : K^49*E ≤ r
  ambient : ∀ z : fourierStrip s, ∀ u ∈ closedBall (I.bareOld z) r, HasFDerivAt I.G (I.D u) u
  ambientLip : ∀ z : fourierStrip s, ∀ u ∈ closedBall (I.bareOld z) r,
    ‖I.D u-I.D (I.bareOld z)‖ ≤ L*‖u-I.bareOld z‖
  ambientCost : L ≤ K

set_option maxHeartbeats 1600000 in
/-- Apply the literal ambient Taylor estimate on the smaller strip
to the actual embedding updated by the solved strip rows. -/
theorem newton_uniform_actual_conjugacy {s α μ ν R K E r L : ℝ}
    (I : NewtonConjugacyData s α μ ν)
    (hRead : NewtonConjugacyReads I) (hCost : NewtonConjugacyCosts I R K E r L)
    (hK : 2 ≤ K) (hE : 0 ≤ E) (hE₁ : E ≤ 1) (hL : 0 ≤ L)
    (hp : newtonDirectionSize I.p ≤ K^46*E)
    (hSolve : I.coeff.NewtonTopRows (newtonFast α I.fast) (newtonCohomology s α) I.p) :
    (∀ z : fourierStrip s, ‖I.newDefect z‖ ≤ K^101*E^2) ∧
      ∀ z : fourierStrip s, ‖I.Knew z-I.K z‖ ≤ K^49*E := by
  have hK₀ : 0 ≤ K := by linarith
  have hPhysical z : ‖((I.currentFrame z (newtonDirectionAt I.p z),
      I.p.2.2.2.1,I.p.2.2.2.2):NewtonParameterizedState)‖ ≤ K^49*E :=
    newton_joint_increment_bound hK hE I.p hp z (I.currentFrame z) hK₀ le_rfl (hCost.frameBound z)
  constructor
  · intro z
    let z' := stripTranslation s α z
    let w := stripTranslation s (-α) z
    let ξ := newtonDirectionAt I.p z
    let ξ' := newtonDirectionAt I.p z'
    let m := I.p.2.2.2.1
    let v := I.p.2.2.2.2
    let M := I.currentFrame z
    let M' := I.samples.shiftedFrame z
    have ht' := hRead.tangent z
    have ht : HasDerivAt I.K (I.samples.tangent w) (z:ℂ) := by
      have h := hRead.tangent w
      rw [right_left_shift z] at h
      exact h
    have hf' : ∀ a, ‖M' a‖ ≤ K*‖a‖ := by
      change ∀ a, ‖I.samples.shiftedFrame z a‖ ≤ K*‖a‖
      rw [← hRead.currentFrame_shift z]
      exact hCost.frameBound z'
    have hread := newton_top_rows_pointwise hRead.rows hSolve z
    rw [hRead.derivative z,hRead.height z,hRead.angle z] at hread
    have hp' := hRead.slope z
    unfold NewtonConjugacyData.oldNormal at hp'
    rw [hRead.derivative z] at hp'
    have hn := hRead.multiplier z
    unfold NewtonConjugacyData.oldMultiplier at hn
    rw [hRead.derivative z] at hn
    have hScale := hCost.scaleBound z
    unfold NewtonConjugacyData.oldScaleDefect NewtonConjugacyData.oldMultiplier at hScale
    rw [hRead.derivative z] at hScale
    have hpair : ‖((M ξ,m,v):NewtonParameterizedState)‖ ≤ r := (hPhysical z).trans hCost.room
    have hlocal := newton_actual_parameterized_step hCost.gap hK₀ hL z.property.le
      (I.samples.tangent_ne w) (I.samples.tangent_ne z) ht ht'
      hCost.oldAnalytic hCost.oldBound ξ ξ' m v hpair
      (hCost.ambient z) (hCost.ambientLip z) hf' hp' hn (hScale.trans hE₁) hread
    have heK : E/((R-s)/2) ≤ K*E := by
      rw [div_eq_mul_inv,mul_comm]
      exact mul_le_mul_of_nonneg_right (by simpa only [one_div] using hCost.gapCost) hE
    have hξ := (newtonDirectionAt_norm I.p z).trans hp
    have hcorr := newton_conjugacy_budget hK hE (norm_nonneg ξ)
      (div_nonneg hE (half_pos (sub_pos.mpr hCost.gap)).le) (norm_nonneg _) hK₀ hL (norm_nonneg _)
      hξ heK hScale le_rfl hCost.ambientCost (hPhysical z)
    have hUpdate' : I.Knew ((z:ℂ)+(α:ℂ)) = I.K ((z:ℂ)+(α:ℂ)) + M' ξ' := by
      have h := hRead.updated z'
      rw [hRead.currentFrame_shift z] at h
      exact h
    unfold NewtonConjugacyData.newDefect
    rw [hRead.updated z,hUpdate']
    exact hlocal.trans hcorr
  · intro z
    rw [hRead.updated,add_sub_cancel_left]
    exact ((hCost.frameBound z _).trans
      (mul_le_mul_of_nonneg_left ((newtonDirectionAt_norm I.p z).trans hp) hK₀)).trans
        ((show K*(K^46*E) = K^47*E by ring).trans_le (budget_weight_mono hK hE (by decide)))

#print axioms NewtonConjugacyReads.currentFrame_shift
#print axioms newton_uniform_actual_conjugacy

end
end CoupledNewtonData
end BasinCrisis
