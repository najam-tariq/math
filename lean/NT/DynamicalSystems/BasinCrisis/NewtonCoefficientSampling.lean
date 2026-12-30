import NT.DynamicalSystems.BasinCrisis.NewtonFrameSampling
import NT.DynamicalSystems.BasinCrisis.NewtonRowsRealized

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- Input for the analytic coefficient read. The frame columns and
defect can all be sampled from the actual ambient map. -/
structure NewtonCoefficientInput (s α : ℝ) where
  raw : NewtonSampledColumns s
  k : NewtonAnalytic s
  tilt : NewtonAnalytic s
  logScale : NewtonAnalytic s
  defect : NewtonAnalyticVector s

namespace NewtonCoefficientInput
variable {s α : ℝ}

def fastRead (Y : NewtonCoefficientInput s α) : NewtonAnalyticVector s :=
  newtonBaseReadAnalytic Y.k Y.raw.tangent Y.raw.fast

def slowRead (Y : NewtonCoefficientInput s α) : NewtonAnalyticVector s :=
  newtonBaseReadAnalytic Y.k Y.raw.tangent Y.raw.slow

def tiltShift (Y : NewtonCoefficientInput s α) : NewtonAnalytic s := newtonShiftAlg s α Y.tilt

def logShift (Y : NewtonCoefficientInput s α) : NewtonAnalytic s := newtonShiftAlg s α Y.logScale

def shiftedRead (Y : NewtonCoefficientInput s α) (u : NewtonAnalyticVector s) : NewtonAnalyticVector s :=
  let v := newtonBaseReadAnalytic Y.k Y.raw.tangent u
  (v.1,v.2.1-Y.tiltShift*v.2.2,newtonAnalyticExp (-Y.logShift)*v.2.2)

def fastDiagonal (Y : NewtonCoefficientInput s α) : NewtonAnalytic s :=
  Y.fastRead.2.1-Y.tiltShift*Y.fastRead.2.2

/-- The exact retained conjugacy coefficients evaluated analytically,
with the literal row order of the previously checked linear solver. -/
def coefficients (Y : NewtonCoefficientInput s α) : CoupledNewtonData (NewtonAnalytic s) :=
  let f := Y.fastRead
  let g := Y.slowRead
  let bμ := Y.shiftedRead Y.raw.height
  let bν := Y.shiftedRead Y.raw.angle
  let e := Y.shiftedRead Y.defect
  ⟨f.1,newtonAnalyticExp Y.logScale*(Y.tilt*f.1+g.1),newtonAnalyticExp (-Y.logShift)*f.2.2,
    bμ.2.1,bν.2.1,bμ.2.2,bν.2.2,bμ.1,bν.1,-e.2.1,-e.2.2,-e.1,0⟩

theorem shiftedRead_eval (Y : NewtonCoefficientInput s α) (z : fourierStrip s)
    (ht : Y.raw.tangent.1.val z ≠ 0) (hk : Y.k.val z = (Y.raw.tangent.1.val z)⁻¹)
    (u : NewtonAnalyticVector s) :
    newtonVectorEval (Y.shiftedRead u) z =
      (newtonCoupledFrame (newtonVectorEval Y.raw.tangent z) ht (Y.tiltShift.val z)
        (Y.logShift.val z)).symm (newtonVectorEval u z) := by
  let v := newtonBaseReadAnalytic Y.k Y.raw.tangent u
  have hv := newtonBaseReadAnalytic_eval Y.k Y.raw.tangent u z ht hk
  have he :
      newtonVectorEval (Y.shiftedRead u) z =
        (v.1.val z,v.2.1.val z-Y.tiltShift.val z*v.2.2.val z,
          (newtonAnalyticExp (-Y.logShift)).val z*v.2.2.val z) := rfl
  rw [he,newtonAnalyticExp_eval]
  change (v.1.val z,v.2.1.val z-Y.tiltShift.val z*v.2.2.val z,
    Complex.exp (-Y.logShift.val z)*v.2.2.val z) = _
  rw [Complex.exp_neg]
  have hh : (v.1.val z,v.2.1.val z-Y.tiltShift.val z*v.2.2.val z,
      (Complex.exp (Y.logShift.val z))⁻¹*v.2.2.val z) =
    (newtonSlowFrame (Y.tiltShift.val z) (Y.logShift.val z)).symm (newtonVectorEval v z) := rfl
  rw [hh,hv]
  rfl

end NewtonCoefficientInput

/-- The independently chosen logarithmic scale supplies the old
fourth residual once the actual slow frame has been solved. -/
def newtonSampleScaleDefect {s α : ℝ} (F : NewtonSlowOperatorFrame s α)
    (h : NewtonAnalytic s) : NewtonAnalytic s :=
  let n := F.nSlow
  let ell : NewtonAnalytic s :=
    ⟨stripSlowLog n.val F.slowNear, stripSlowLog_holomorphic n.property.1 F.slowNear,
      stripSlowLog_periodic n.property.2 F.slowNear⟩
  ell+h-newtonShiftAlg s α h

theorem newtonSampleScaleDefect_eval {s α : ℝ} (F : NewtonSlowOperatorFrame s α)
    (h : NewtonAnalytic s) (z : fourierStrip s) :
    (newtonSampleScaleDefect F h).val z = Complex.log (F.nSlow.val z) + h.val z -
      h.val (stripTranslation s α z) := rfl

/-- Package the literal first-jet reads on the retained work strip
and connect the phase, normal and parameter columns to that package. -/
def newtonLiteralFrameSamples {R s : ℝ} (I : NewtonAdmissiblePath R) (_h : s < R) (α : ℝ)
    (Y : NewtonCoefficientInput s α)
    (ht : ∀ z, Y.raw.tangent.1.val z ≠ 0) :
    NewtonFrameSamples s where
  tangent := newtonVectorEval Y.raw.tangent
  tangent_ne := ht
  derivative z := (newtonStatePartial (I.ambient.first (newtonLiftPath I.k I.μ I.ν z))).toLinearMap
  tilt z := Y.tilt.val z
  tiltShift z := Y.tiltShift.val z
  scaleLog z := Y.logScale.val z
  scaleLogShift z := Y.logShift.val z
  heightParameter z := newtonHeightParameterColumn (I.ambient.first (newtonLiftPath I.k I.μ I.ν z))
  angleParameter z := newtonAngleParameterColumn (I.ambient.first (newtonLiftPath I.k I.μ I.ν z))

set_option maxHeartbeats 1000000 in
theorem newtonLiteralCoefficients_read {R s : ℝ} (I : NewtonAdmissiblePath R) (h : s < R)
    (α : ℝ) (Y : NewtonCoefficientInput s α)
    (hRaw : Y.raw = newtonSampledColumns I h α)
    (hDef : ∀ z, newtonVectorEval Y.defect z = newtonLiteralConjugacyDefect I.ambient I.k I.μ I.ν α z)
    (ht : ∀ z, Y.raw.tangent.1.val z ≠ 0)
    (hk : ∀ z, Y.k.val z = (Y.raw.tangent.1.val z)⁻¹) :
    ReadsRetainedNewtonRows Y.coefficients Y.fastDiagonal (newtonLiteralFrameSamples I h α Y ht)
      (fun z => newtonLiteralConjugacyDefect I.ambient I.k I.μ I.ν α z) := by
  let X := newtonLiteralFrameSamples I h α Y ht
  have hf (z : fourierStrip s) : newtonVectorEval Y.fastRead z = X.fastColumn z := by
    unfold NewtonCoefficientInput.fastRead
    rw [newtonBaseReadAnalytic_eval _ _ _ _ (ht z) (hk z)]
    have he : newtonVectorEval Y.raw.fast z = X.derivative z newtonFastUnit := by
      rw [hRaw]
      exact I.sampleFirst_eval h.le ambientFastDirection z
    rw [he]
    rfl
  have hg (z : fourierStrip s) : newtonVectorEval Y.slowRead z = X.slowColumn z := by
    unfold NewtonCoefficientInput.slowRead
    rw [newtonBaseReadAnalytic_eval _ _ _ _ (ht z) (hk z)]
    have he : newtonVectorEval Y.raw.slow z = X.derivative z newtonSlowUnit := by
      rw [hRaw]
      exact I.sampleFirst_eval h.le ambientSlowDirection z
    rw [he]
    rfl
  have hh (z : fourierStrip s) : newtonVectorEval Y.raw.height z = X.heightParameter z := by
    rw [hRaw]
    exact I.sampleFirst_eval h.le (0,1,0) z
  have ha (z : fourierStrip s) : newtonVectorEval Y.raw.angle z = X.angleParameter z := by
    rw [hRaw]
    exact I.sampleFirst_eval h.le (0,0,1) z
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro z
    exact congrArg Prod.fst (hf z)
  · intro z
    change (newtonAnalyticExp Y.logScale).val z*(Y.tilt.val z*Y.fastRead.1.val z+Y.slowRead.1.val z) = _
    rw [newtonAnalyticExp_eval,show Y.fastRead.1.val z = (X.fastColumn z).1 from congrArg Prod.fst (hf z),
      show Y.slowRead.1.val z = (X.slowColumn z).1 from congrArg Prod.fst (hg z)]
    rfl
  · intro z
    change (newtonAnalyticExp (-Y.logShift)).val z*Y.fastRead.2.2.val z = _
    rw [newtonAnalyticExp_eval,show Y.fastRead.2.2.val z = (X.fastColumn z).2.2 from
      congrArg (fun u : NewtonFrameVec => u.2.2) (hf z)]
    rfl
  · intro z
    change newtonVectorEval (Y.shiftedRead Y.raw.height) z = _
    rw [Y.shiftedRead_eval z (ht z) (hk z),hh z]
    rfl
  · intro z
    change newtonVectorEval (Y.shiftedRead Y.raw.angle) z = _
    rw [Y.shiftedRead_eval z (ht z) (hk z),ha z]
    rfl
  · intro z
    change Y.fastRead.2.1.val z - Y.tiltShift.val z*Y.fastRead.2.2.val z = _
    rw [show Y.fastRead.2.1.val z=(X.fastColumn z).2.1 from congrArg (fun u : NewtonFrameVec => u.2.1) (hf z),
      show Y.fastRead.2.2.val z=(X.fastColumn z).2.2 from congrArg (fun u : NewtonFrameVec => u.2.2) (hf z)]
    rfl
  · intro z
    change -newtonVectorEval (Y.shiftedRead Y.defect) z = _
    rw [Y.shiftedRead_eval z (ht z) (hk z),hDef z]
    rfl

#print axioms NewtonCoefficientInput.shiftedRead_eval
#print axioms newtonSampleScaleDefect_eval
#print axioms newtonLiteralCoefficients_read

end
end CoupledNewtonData
end BasinCrisis
