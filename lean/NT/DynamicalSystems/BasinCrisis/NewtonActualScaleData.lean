import NT.DynamicalSystems.BasinCrisis.NewtonActualScaleRestriction
import NT.DynamicalSystems.BasinCrisis.NewtonConstructedConjugacy

namespace BasinCrisis

noncomputable section

theorem newtonFrameStripValues_holomorphic {s : ℝ} (t f g : NewtonAnalyticVector s) :
    HolomorphicMovingFrame (newtonFrameStripValues t f g) :=
  ⟨⟨t.1.property.1,t.2.1.property.1,t.2.2.property.1⟩,
    ⟨f.1.property.1,f.2.1.property.1,f.2.2.property.1⟩,
    ⟨g.1.property.1,g.2.1.property.1,g.2.2.property.1⟩⟩

/-- The strip normal block in the nonlinear estimate is the
normal block read from these exact same analytic samples. -/
theorem NewtonSampledColumns.normal_eq_framed {s : ℝ} (X : NewtonSampledColumns s)
    (h : ∀ z, (1/2:ℝ) ≤ ‖X.tangent.1.val z‖) :
    (X.normal h).stripValues = framedNormalBlock
      (framedStripReciprocal (newtonFrameStripValues X.tangent X.fast X.slow) h)
      (newtonFrameStripValues X.tangent X.fast X.slow) := by
  have hk : (X.reciprocal h).val = framedStripReciprocal
      (newtonFrameStripValues X.tangent X.fast X.slow) h := by
    ext z
    rfl
  rw [← hk]
  unfold NewtonSampledColumns.normal NormalBlock.stripValues newtonBaseReadAnalytic
    framedNormalBlock newtonFrameStripValues newtonVectorStripValues movingNormalEntry
  dsimp only
  simp only [Subalgebra.coe_sub,Subalgebra.coe_mul]
  congr 1 <;> ring

namespace CoupledNewtonData
namespace NewtonOldState

variable {R s α T U : ℝ} {I : NewtonAdmissiblePath R} {h : s < R}

theorem literal_logInput_normal_framed (X : NewtonOldState I h α) (hT : T ≤ s) (hU : U ≤ s) :
    let J := X.logInputs hT hU
    let ht (z : fourierStrip U) : (1/2:ℝ) ≤ ‖J.tangent.1.val z‖ := X.tangentLower (stripInclusion hU z)
    let q := newtonFrameStripValues J.tangent J.fast J.slow
    J.F.N.stripValues = framedNormalBlock (framedStripReciprocal q ht) q := by
  change (newtonNormalRestrict hU (X.raw.normal X.tangentLower)).stripValues = _
  have e := X.raw.normal_eq_framed X.tangentLower
  let q := newtonFrameStripValues (X.logInputs hT hU).tangent (X.logInputs hT hU).fast
    (X.logInputs hT hU).slow
  let k := framedStripReciprocal q (fun z => X.tangentLower (stripInclusion hU z))
  change _ = framedNormalBlock k q
  have hEntry (z : fourierStrip U) :
      stripNormalAt ((newtonNormalRestrict hU (X.raw.normal X.tangentLower)).stripValues) z =
        stripNormalAt (framedNormalBlock k q) z := by
    change stripNormalAt ((X.raw.normal X.tangentLower).stripValues) (stripInclusion hU z) = _
    rw [e]
    rfl
  cases hA : (newtonNormalRestrict hU (X.raw.normal X.tangentLower)).stripValues with
  | mk l b c a =>
    cases hB : framedNormalBlock k q with
    | mk l' b' c' a' =>
      have hEqual (z : fourierStrip U) : (⟨l z,b z,c z,a z⟩ : NormalBlock ℂ) = ⟨l' z,b' z,c' z,a' z⟩ := by
        simpa only [hA,hB,stripNormalAt] using hEntry z
      congr 1
      · ext z; exact congrArg NormalBlock.lam (hEqual z)
      · ext z; exact congrArg NormalBlock.b (hEqual z)
      · ext z; exact congrArg NormalBlock.c (hEqual z)
      · ext z; exact congrArg NormalBlock.a (hEqual z)

/-- Read the scale data of a corrected frame on the actual residual
strip. The old block and predicted response are sampled from the
canonical old path and the solved direction; the new frame is supplied
by the sampled columns of the corrected path. -/
def canonicalScaleData (X : NewtonOldState I h α) (hT : T ≤ s) (hU : U ≤ s) (hUT : U < T)
    (p : NewtonDirections (NewtonAnalytic T)) (η : NewtonAnalytic U)
    (Y : NewtonSampledColumns U) (hy : ∀ z, (1/2:ℝ) ≤ ‖Y.tangent.1.val z‖)
    (hnear : NearStripNormal U (Y.normal hy).stripValues X.L) : NewtonScaleData U α :=
  let J := X.logInputs hT hU
  let Fnew := Y.solveSlowFrame α hy X.large hnear
  ⟨newtonFrameStripValues J.tangent J.fast J.slow,
    newtonFrameStripValues Y.tangent Y.fast Y.slow,
    newtonFrameStripValues (J.deltaTangent hUT p) (J.deltaFast hUT p) (J.deltaSlow hUT p),
    (fun z => X.tangentLower (stripInclusion hU z)),hy,X.L,X.large,
    J.F.P.val,Fnew.P.val,(J.F.slopeResponse (J.prediction hUT p)).val,
    (newtonRestrict hU X.scaleLog).val,η.val⟩

end NewtonOldState
end CoupledNewtonData

#print axioms NewtonSampledColumns.normal_eq_framed
#print axioms CoupledNewtonData.NewtonOldState.literal_logInput_normal_framed

end
end BasinCrisis
