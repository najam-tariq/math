import NT.DynamicalSystems.BasinCrisis.NewtonCoefficientSampling

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- Data of one old iterate that is admitted to the analytic solver.
The normal block is the actual sampled block; the slow line,
retained coefficients, and log response are constructed from it. -/
structure NewtonOldState {R s : ℝ} (I : NewtonAdmissiblePath R) (h : s < R) (α : ℝ) where
  scaleLog : NewtonAnalytic s
  defectBound : ℝ
  defectLe : ∀ z ∈ fourierStrip R,
    ‖newtonLiteralConjugacyDefect I.ambient I.k I.μ I.ν α z‖ ≤ defectBound
  tangentLower : ∀ z, (1/2:ℝ) ≤ ‖(newtonSampledColumns I h α).tangent.1.val z‖
  L : ℝ
  large : 3 ≤ L
  normalNear : NearStripNormal s ((newtonSampledColumns I h α).normal tangentLower).stripValues L

namespace NewtonOldState

variable {R s α : ℝ} {I : NewtonAdmissiblePath R} {h : s < R}

def raw (_X : NewtonOldState I h α) : NewtonSampledColumns s := newtonSampledColumns I h α

def slowFrame (X : NewtonOldState I h α) : NewtonSlowOperatorFrame s α :=
  X.raw.solveSlowFrame α X.tangentLower X.large X.normalNear

def input (X : NewtonOldState I h α) : NewtonCoefficientInput s α :=
  ⟨X.raw,X.raw.reciprocal X.tangentLower,X.slowFrame.P,X.scaleLog,I.sampleDefect h.le α X.defectLe⟩

def coefficients (X : NewtonOldState I h α) : CoupledNewtonData (NewtonAnalytic s) :=
  { X.input.coefficients with heightRhs := -(newtonSampleScaleDefect X.slowFrame X.scaleLog) }

def samples (X : NewtonOldState I h α) : NewtonFrameSamples s :=
  newtonLiteralFrameSamples I h α X.input (X.raw.tangent_nonzero X.tangentLower)

theorem reads (X : NewtonOldState I h α) :
    ReadsRetainedNewtonRows X.coefficients X.input.fastDiagonal X.samples
      (fun z => newtonLiteralConjugacyDefect I.ambient I.k I.μ I.ν α z) := by
  have hh := newtonLiteralCoefficients_read I h α X.input rfl
    (I.sampleDefect_eval h.le α X.defectLe) (X.raw.tangent_nonzero X.tangentLower)
    (fun z => newtonAnalyticReciprocal_apply _ _ _ _)
  exact ⟨⟨hh.coeff.U,hh.coeff.T,hh.coeff.D,hh.coeff.height,hh.coeff.angle⟩,hh.fastDiagonal,hh.defect⟩

/-- The old strip scale is exactly the log of the physical slow
multiplier together with the old log-scale coboundary. -/
theorem oldMultiplier_eval (X : NewtonOldState I h α) (z : fourierStrip s) :
    X.slowFrame.nSlow.val z = newtonFrameSlowMultiplier (X.samples.derivative z)
      (X.samples.tangent z) (X.samples.tangent_ne z) (X.samples.tilt z) := by
  let Y := X.input
  have hk : Y.k.val z = (Y.raw.tangent.1.val z)⁻¹ := newtonAnalyticReciprocal_apply _ _ _ _
  have ht : Y.raw.tangent.1.val z ≠ 0 := X.raw.tangent_nonzero X.tangentLower z
  have hf : newtonVectorEval Y.fastRead z = X.samples.fastColumn z := by
    unfold NewtonCoefficientInput.fastRead
    rw [newtonBaseReadAnalytic_eval _ _ _ _ ht hk]
    have hu : newtonVectorEval Y.raw.fast z = X.samples.derivative z newtonFastUnit := by
      exact I.sampleFirst_eval h.le ambientFastDirection z
    rw [hu]
    rfl
  have hg : newtonVectorEval Y.slowRead z = X.samples.slowColumn z := by
    unfold NewtonCoefficientInput.slowRead
    rw [newtonBaseReadAnalytic_eval _ _ _ _ ht hk]
    have hu : newtonVectorEval Y.raw.slow z = X.samples.derivative z newtonSlowUnit := by
      exact I.sampleFirst_eval h.le ambientSlowDirection z
    rw [hu]
    rfl
  change Y.slowRead.2.2.val z + Y.fastRead.2.2.val z * X.samples.tilt z = _
  rw [show Y.fastRead.2.2.val z = (X.samples.fastColumn z).2.2 from
      congrArg (fun a : NewtonFrameVec => a.2.2) hf,
    show Y.slowRead.2.2.val z = (X.samples.slowColumn z).2.2 from
      congrArg (fun a : NewtonFrameVec => a.2.2) hg]
  rfl

theorem heightRhs_eval (X : NewtonOldState I h α) (z : fourierStrip s) :
    X.coefficients.heightRhs.val z = -(Complex.log
      (newtonFrameSlowMultiplier (X.samples.derivative z) (X.samples.tangent z)
        (X.samples.tangent_ne z) (X.samples.tilt z)) +
      X.samples.scaleLog z - X.samples.scaleLogShift z) := by
  change -((newtonSampleScaleDefect X.slowFrame X.scaleLog).val z) = _
  rw [newtonSampleScaleDefect_eval, X.oldMultiplier_eval]
  rfl

/-- The input record for the genuine log row. The five ambient
Hessian columns in each of its tables are sampled from the same
map and embedding as the frozen normal block. -/
def logInputs {T H : ℝ} (X : NewtonOldState I h α) (hT : T ≤ s) (hH : H ≤ s) :
    NewtonAmbientLogInputs T H α :=
  ⟨X.slowFrame.restrict hH,newtonRestrict hH X.input.k,
    newtonAnalyticVectorRestrict hH X.raw.tangent,newtonAnalyticVectorRestrict hH X.raw.fast,
    newtonAnalyticVectorRestrict hH X.raw.slow,
    newtonAnalyticVectorRestrict hT (newtonLiftTangent h I.k),
    newtonRestrict hT X.slowFrame.P,newtonRestrict hT (newtonAnalyticExp X.scaleLog),
    I.sampleHessian (hH.trans h.le) ambientFastDirection,I.sampleHessian (hH.trans h.le) ambientSlowDirection⟩

theorem logInputs_restrict {T H t u : ℝ} (X : NewtonOldState I h α)
    (hT : T ≤ s) (hH : H ≤ s) (ht : t ≤ T) (hu : u ≤ H) :
    (X.logInputs hT hH).restrict ht hu = X.logInputs (ht.trans hT) (hu.trans hH) := rfl

#print axioms reads
#print axioms oldMultiplier_eval
#print axioms heightRhs_eval
#print axioms logInputs_restrict

end NewtonOldState
end
end CoupledNewtonData
end BasinCrisis
