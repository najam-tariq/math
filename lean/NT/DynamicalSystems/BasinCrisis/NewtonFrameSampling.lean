import NT.DynamicalSystems.BasinCrisis.NewtonAmbientSampling
import NT.DynamicalSystems.BasinCrisis.NewtonAmbientLogRestriction

namespace BasinCrisis

open Set
noncomputable section

/-- An old analytic embedding and its physical parameters in the
actual ambient tube. Jet bounds are separate from the defect bound
because the lifted phase itself is unbounded horizontally. -/
structure NewtonAdmissiblePath (R : ℝ) where
  ambient : NewtonDeckAmbient
  k : NewtonAnalyticVector R
  μ : ℂ
  ν : ℂ
  inTube : MapsTo (newtonLiftPath k μ ν) (fourierStrip R) ambient.tube
  firstBound : ℝ
  secondBound : ℝ
  firstLe : ∀ z ∈ fourierStrip R, ‖ambient.first (newtonLiftPath k μ ν z)‖ ≤ firstBound
  secondLe : ∀ z ∈ fourierStrip R, ‖ambient.second (newtonLiftPath k μ ν z)‖ ≤ secondBound

namespace NewtonAdmissiblePath
variable {R s : ℝ}

def sampleFirst (I : NewtonAdmissiblePath R) (h : s ≤ R) (w : NewtonParameterizedState) :
    NewtonAnalyticVector s :=
  newtonAnalyticVectorRestrict h
    (newtonSampleVector (newtonFirstColumn_data I.ambient I.k I.μ I.ν I.inTube w I.firstLe))

theorem sampleFirst_eval (I : NewtonAdmissiblePath R) (h : s ≤ R)
    (w : NewtonParameterizedState) (z : fourierStrip s) :
    newtonVectorEval (I.sampleFirst h w) z = I.ambient.first (newtonLiftPath I.k I.μ I.ν z) w :=
  newtonSampleVector_eval (newtonFirstColumn_data I.ambient I.k I.μ I.ν I.inTube w I.firstLe)
    (stripInclusion h z)

def sampleHessian (I : NewtonAdmissiblePath R) (h : s ≤ R) (w : NewtonParameterizedState) :
    NewtonAmbientColumnTable s :=
  (newtonSampleHessianTable I.ambient I.k I.μ I.ν I.inTube w I.secondLe).restrict h

/-- Sampling the conjugacy residual produces the exact periodic strip
residual of the literal lifted embedding. -/
def sampleDefect (I : NewtonAdmissiblePath R) (h : s ≤ R) (α : ℝ) {B : ℝ}
    (hB : ∀ z ∈ fourierStrip R, ‖newtonLiteralConjugacyDefect I.ambient I.k I.μ I.ν α z‖ ≤ B) :
    NewtonAnalyticVector s :=
  newtonAnalyticVectorRestrict h (newtonSampleVector
    (newtonLiteralConjugacyDefect_data I.ambient I.k I.μ I.ν α I.inTube hB))

theorem sampleDefect_eval (I : NewtonAdmissiblePath R) (h : s ≤ R) (α : ℝ) {B : ℝ}
    (hB : ∀ z ∈ fourierStrip R, ‖newtonLiteralConjugacyDefect I.ambient I.k I.μ I.ν α z‖ ≤ B)
    (z : fourierStrip s) :
    newtonVectorEval (I.sampleDefect h α hB) z = newtonLiteralConjugacyDefect I.ambient I.k I.μ I.ν α z :=
  newtonSampleVector_eval (newtonLiteralConjugacyDefect_data I.ambient I.k I.μ I.ν α I.inTube hB)
    (stripInclusion h z)

end NewtonAdmissiblePath

def newtonVectorShift (s α : ℝ) : NewtonAnalyticVector s →ₗ[ℂ] NewtonAnalyticVector s :=
  newtonVectorLinearMap (newtonShiftAlg s α).toLinearMap

theorem newtonVectorShift_eval {s α : ℝ} (v : NewtonAnalyticVector s) (z : fourierStrip s) :
    newtonVectorEval (newtonVectorShift s α v) z = newtonVectorEval v (stripTranslation s α z) := rfl

/-- Raw analytic columns sampled at the old phase, together with
the tangent of the old embedding at the shifted phase. -/
structure NewtonSampledColumns (s : ℝ) where
  tangent : NewtonAnalyticVector s
  fast : NewtonAnalyticVector s
  slow : NewtonAnalyticVector s
  height : NewtonAnalyticVector s
  angle : NewtonAnalyticVector s

def newtonSampledColumns {R s : ℝ} (I : NewtonAdmissiblePath R) (h : s < R) (α : ℝ) :
    NewtonSampledColumns s :=
  ⟨newtonVectorShift s α (newtonLiftTangent h I.k),
    I.sampleFirst h.le ambientFastDirection,I.sampleFirst h.le ambientSlowDirection,
    I.sampleFirst h.le (0,1,0),I.sampleFirst h.le (0,0,1)⟩

theorem newtonSampledColumns_tangent {R s : ℝ} (I : NewtonAdmissiblePath R) (h : s < R)
    (α : ℝ) (z : fourierStrip s) :
    HasDerivAt (newtonLiftEmbedding I.k) (newtonVectorEval (newtonSampledColumns I h α).tangent z)
      ((z:ℂ)+(α:ℂ)) :=
  newtonLiftEmbedding_hasDerivAt h I.k (stripTranslation s α z)

def newtonBaseReadAnalytic {s : ℝ} (k : NewtonAnalytic s)
    (t u : NewtonAnalyticVector s) : NewtonAnalyticVector s :=
  (k*u.1,u.2.1-(k*u.1)*t.2.1,u.2.2-(k*u.1)*t.2.2)

theorem newtonBaseReadAnalytic_eval {s : ℝ} (k : NewtonAnalytic s)
    (t u : NewtonAnalyticVector s) (z : fourierStrip s) (ht : t.1.val z ≠ 0)
    (hk : k.val z = (t.1.val z)⁻¹) :
    newtonVectorEval (newtonBaseReadAnalytic k t u) z =
      (newtonBaseFrame (newtonVectorEval t z) ht).symm (newtonVectorEval u z) := by
  change (k.val z*u.1.val z,
    u.2.1.val z-(k.val z*u.1.val z)*t.2.1.val z,
    u.2.2.val z-(k.val z*u.1.val z)*t.2.2.val z) =
    (u.1.val z/t.1.val z,
    u.2.1.val z-(u.1.val z/t.1.val z)*t.2.1.val z,
    u.2.2.val z-(u.1.val z/t.1.val z)*t.2.2.val z)
  rw [hk]
  simp only [div_eq_mul_inv,mul_comm (t.1.val z)⁻¹ (u.1.val z)]

namespace NewtonSampledColumns
variable {s : ℝ}

def reciprocal (X : NewtonSampledColumns s) (ht : ∀ z, (1/2:ℝ) ≤ ‖X.tangent.1.val z‖) :
    NewtonAnalytic s :=
  newtonAnalyticReciprocal X.tangent.1 (by norm_num) ht

def normal (X : NewtonSampledColumns s) (ht : ∀ z, (1/2:ℝ) ≤ ‖X.tangent.1.val z‖) :
    NormalBlock (NewtonAnalytic s) :=
  let k := X.reciprocal ht
  let f := newtonBaseReadAnalytic k X.tangent X.fast
  let g := newtonBaseReadAnalytic k X.tangent X.slow
  ⟨f.2.1,g.2.1,f.2.2,g.2.2⟩

theorem tangent_nonzero (X : NewtonSampledColumns s) (ht : ∀ z, (1/2:ℝ) ≤ ‖X.tangent.1.val z‖)
    (z : fourierStrip s) : X.tangent.1.val z ≠ 0 :=
  norm_pos_iff.mp ((by norm_num : (0:ℝ)<1/2).trans_le (ht z))

/-- The actual near-diagonal ambient block determines the small
periodic slow graph of the old iterate. -/
def solveSlowFrame (X : NewtonSampledColumns s) (α : ℝ)
    (ht : ∀ z, (1/2:ℝ) ≤ ‖X.tangent.1.val z‖) {L : ℝ} (hL : 3 ≤ L)
    (hn : NearStripNormal s (X.normal ht).stripValues L) :
    NewtonSlowOperatorFrame s α := by
  let N := X.normal ht
  have hH : HolomorphicStripNormal N.stripValues :=
    ⟨N.lam.property.1,N.b.property.1,N.c.property.1,N.a.property.1⟩
  have hExists : ∃ P : NewtonAnalytic s, ‖P.val‖ ≤ 1/4 ∧ SlowGraphEquation α N.stripValues P.val := by
    obtain ⟨P,hP,_⟩ := holomorphic_slow_graph α N.stripValues hL hn hH
    have hp := slow_graph_periodic hL hn N.lam.property.2 N.b.property.2 N.c.property.2 N.a.property.2 hP.1 hP.2.2
    exact ⟨⟨P,hP.2.1,hp⟩,hP.1,hP.2.2⟩
  exact ⟨N,hExists.choose,L,hL,hn,hExists.choose_spec.1,hExists.choose_spec.2⟩

theorem solveSlowFrame_normal (X : NewtonSampledColumns s) (α : ℝ)
    (ht : ∀ z, (1/2:ℝ) ≤ ‖X.tangent.1.val z‖) {L : ℝ} (hL : 3 ≤ L)
    (hn : NearStripNormal s (X.normal ht).stripValues L) :
    (X.solveSlowFrame α ht hL hn).N = X.normal ht := rfl

end NewtonSampledColumns

/-- Exponentiation of the logarithmic scale as bounded analytic
strip data. -/
def newtonAnalyticExp {s : ℝ} (h : NewtonAnalytic s) : NewtonAnalytic s :=
  newtonSampleScalar (C:=Real.exp ‖h.val‖)
    (f:=fun z => Complex.exp (stripExtend h.val z))
    ⟨h.property.1.cexp, fun z _ => congrArg Complex.exp (stripExtend_periodic h.property.2 z),
      fun z hz => by
        rw [stripExtend_apply _ hz,Complex.norm_exp]
        exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (h.val.norm_coe_le_norm _))⟩

@[simp] theorem newtonAnalyticExp_eval {s : ℝ} (h : NewtonAnalytic s) (z : fourierStrip s) :
    (newtonAnalyticExp h).val z = Complex.exp (h.val z) := by
  rw [newtonAnalyticExp,newtonSampleScalar_eval,stripExtend_apply _ z.property]

#print axioms NewtonAdmissiblePath.sampleFirst_eval
#print axioms NewtonAdmissiblePath.sampleDefect_eval
#print axioms newtonSampledColumns_tangent
#print axioms newtonBaseReadAnalytic_eval
#print axioms NewtonSampledColumns.solveSlowFrame_normal
#print axioms newtonAnalyticExp_eval

end
end BasinCrisis
