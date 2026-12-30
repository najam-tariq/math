import NT.DynamicalSystems.BasinCrisis.NewtonRealSlowResponse

namespace BasinCrisis

open scoped ComplexConjugate
noncomputable section

theorem newtonStripReal_sub {s : ℝ} {f g : NewtonAnalytic s}
    (hf : NewtonStripReal f) (hg : NewtonStripReal g) : NewtonStripReal (f-g) := by
  unfold NewtonStripReal at *
  rw [newtonReflect_sub,hf,hg]

theorem newtonStripReal_neg {s : ℝ} {f : NewtonAnalytic s}
    (hf : NewtonStripReal f) : NewtonStripReal (-f) := by
  unfold NewtonStripReal at *
  rw [newtonReflect_neg,hf]

theorem newtonStripReal_shift {s : ℝ} (α : ℝ) {f : NewtonAnalytic s}
    (hf : NewtonStripReal f) : NewtonStripReal (newtonShiftAlg s α f) := by
  unfold NewtonStripReal at *
  rw [newtonReflect_shift,hf]

theorem newtonVectorReal_shift {s : ℝ} (α : ℝ) {v : NewtonAnalyticVector s}
    (hv : NewtonVectorReal v) : NewtonVectorReal (newtonVectorShift s α v) :=
  ⟨newtonStripReal_shift α hv.1,newtonStripReal_shift α hv.2.1,newtonStripReal_shift α hv.2.2⟩

theorem newtonBaseRead_real {s : ℝ} {q : NewtonAnalytic s} {t u : NewtonAnalyticVector s}
    (hq : NewtonStripReal q) (ht : NewtonVectorReal t) (hu : NewtonVectorReal u) :
    NewtonVectorReal (newtonBaseReadAnalytic q t u) :=
  let h := newtonStripReal_mul hq hu.1
  ⟨h,newtonStripReal_sub hu.2.1 (newtonStripReal_mul h ht.2.1),
    newtonStripReal_sub hu.2.2 (newtonStripReal_mul h ht.2.2)⟩

@[simp] theorem newtonStar_mk (x y z μ ν : ℂ) :
    star (((x,y,z),μ,ν) : NewtonParameterizedState) = ((conj x,conj y,conj z),conj μ,conj ν) := rfl

theorem newtonBasis_star :
    star ((newtonTangentUnit,0,0):NewtonParameterizedState) = (newtonTangentUnit,0,0) ∧
    star ambientFastDirection = ambientFastDirection ∧
    star ambientSlowDirection = ambientSlowDirection ∧
    star ((0,1,0):NewtonParameterizedState) = (0,1,0) ∧
    star ((0,0,1):NewtonParameterizedState) = (0,0,1) := by
  have h₀ : (0 : NewtonFrameVec) = (0,0,0) := rfl
  simp [ambientFastDirection,ambientSlowDirection,newtonTangentUnit,newtonFastUnit,newtonSlowUnit,h₀]

structure NewtonAdmissiblePath.Real {R : ℝ} (I : NewtonAdmissiblePath R) : Prop where
  ambient : NewtonAmbientReal I.ambient
  embedding : NewtonVectorReal I.k
  height : conj I.μ = I.μ
  angle : conj I.ν = I.ν

namespace NewtonAdmissiblePath.Real

variable {R s : ℝ} {I : NewtonAdmissiblePath R}

theorem sampleFirst_real (hI : I.Real) (hs : s ≤ R)
    (v : NewtonParameterizedState) (hv : star v = v) :
    NewtonVectorReal (I.sampleFirst hs v) :=
  newtonVectorReal_restrict hs (newton_real_first_column I.ambient hI.ambient hI.embedding
    hI.height hI.angle I.inTube v hv I.firstLe)

theorem sampleDefect_real (hI : I.Real) (hs : s ≤ R) (α : ℝ) {B : ℝ}
    (hB : ∀ z ∈ fourierStrip R, ‖newtonLiteralConjugacyDefect I.ambient I.k I.μ I.ν α z‖ ≤ B) :
    NewtonVectorReal (I.sampleDefect hs α hB) := by
  apply newtonVectorReal_restrict hs
  apply newtonSampleVector_real
  intro z hz
  have hshift : conj z+(α:ℂ) = conj (z+(α:ℂ)) := by rw [map_add,Complex.conj_ofReal]
  unfold newtonLiteralConjugacyDefect
  rw [hshift,newtonLiftPath_star hI.embedding hI.height hI.angle,
    hI.ambient.value _ (I.inTube hz),newtonLiftEmbedding_star hI.embedding,star_sub]

end NewtonAdmissiblePath.Real

structure NewtonSampledColumns.Real {s : ℝ} (X : NewtonSampledColumns s) : Prop where
  tangent : NewtonVectorReal X.tangent
  fast : NewtonVectorReal X.fast
  slow : NewtonVectorReal X.slow
  height : NewtonVectorReal X.height
  angle : NewtonVectorReal X.angle

theorem newtonSampledColumns_real {R s α : ℝ} {I : NewtonAdmissiblePath R}
    (hI : I.Real) (h : s < R) : (newtonSampledColumns I h α).Real :=
  ⟨newtonVectorReal_shift α (newtonLiftTangent_real h hI.embedding),
    hI.sampleFirst_real h.le _ newtonBasis_star.2.1,
    hI.sampleFirst_real h.le _ newtonBasis_star.2.2.1,
    hI.sampleFirst_real h.le _ newtonBasis_star.2.2.2.1,
    hI.sampleFirst_real h.le _ newtonBasis_star.2.2.2.2⟩

namespace NewtonSampledColumns.Real

variable {s : ℝ} {X : NewtonSampledColumns s}
    {ht : ∀ z, (1/2:ℝ) ≤ ‖X.tangent.1.val z‖}

theorem reciprocal_real (hX : X.Real) : NewtonStripReal (X.reciprocal ht) :=
  newtonReciprocal_real hX.tangent.1 _ _

theorem normal_real (hX : X.Real) : NewtonNormalReal (X.normal ht) :=
  let hf := newtonBaseRead_real (hX.reciprocal_real (ht:=ht)) hX.tangent hX.fast
  let hg := newtonBaseRead_real (hX.reciprocal_real (ht:=ht)) hX.tangent hX.slow
  ⟨hf.2.1,hg.2.1,hf.2.2,hg.2.2⟩

end NewtonSampledColumns.Real

namespace CoupledNewtonData

structure NewtonCoefficientInput.Real {s α : ℝ} (Y : NewtonCoefficientInput s α) : Prop where
  raw : Y.raw.Real
  reciprocal : NewtonStripReal Y.k
  tilt : NewtonStripReal Y.tilt
  logScale : NewtonStripReal Y.logScale
  defect : NewtonVectorReal Y.defect

namespace NewtonCoefficientInput.Real

variable {s α : ℝ} {Y : NewtonCoefficientInput s α}

theorem shiftedRead_real (hY : Y.Real) {u : NewtonAnalyticVector s} (hu : NewtonVectorReal u) :
    NewtonVectorReal (Y.shiftedRead u) :=
  let h := newtonBaseRead_real hY.reciprocal hY.raw.tangent hu
  ⟨h.1,newtonStripReal_sub h.2.1 (newtonStripReal_mul (newtonStripReal_shift α hY.tilt) h.2.2),
    newtonStripReal_mul (newtonStripReal_exp (newtonStripReal_neg
      (newtonStripReal_shift α hY.logScale))) h.2.2⟩

theorem fastDiagonal_real (hY : Y.Real) : NewtonStripReal Y.fastDiagonal :=
  let h := newtonBaseRead_real hY.reciprocal hY.raw.tangent hY.raw.fast
  newtonStripReal_sub h.2.1 (newtonStripReal_mul (newtonStripReal_shift α hY.tilt) h.2.2)

theorem coefficients_real (hY : Y.Real) : NewtonRealCoefficients Y.coefficients :=
  let hf := newtonBaseRead_real hY.reciprocal hY.raw.tangent hY.raw.fast
  let hg := newtonBaseRead_real hY.reciprocal hY.raw.tangent hY.raw.slow
  let hm := hY.shiftedRead_real hY.raw.height
  let hv := hY.shiftedRead_real hY.raw.angle
  let hr := hY.shiftedRead_real hY.defect
  ⟨hf.1,
    newtonStripReal_mul (newtonStripReal_exp hY.logScale)
      (newtonStripReal_add (newtonStripReal_mul hY.tilt hf.1) hg.1),
    newtonStripReal_mul (newtonStripReal_exp (newtonStripReal_neg
      (newtonStripReal_shift α hY.logScale))) hf.2.2,
    hm.2.1,hv.2.1,hm.2.2,hv.2.2,hm.1,hv.1,
    newtonStripReal_neg hr.2.1,newtonStripReal_neg hr.2.2,newtonStripReal_neg hr.1⟩

end NewtonCoefficientInput.Real

theorem newtonSampleScaleDefect_real {s α : ℝ} (F : NewtonSlowOperatorFrame s α)
    (hN : NewtonNormalReal F.N) {u : NewtonAnalytic s} (hu : NewtonStripReal u) :
    NewtonStripReal (newtonSampleScaleDefect F u) := by
  unfold NewtonStripReal
  apply Subtype.ext
  ext z
  let w := newtonConjPoint s z
  have eval (f : NewtonAnalytic s) (hf : NewtonStripReal f) :
      conj (f.val w) = f.val z := congrArg (fun g : NewtonAnalytic s => g.val z) hf
  have harg : (F.nSlow.val w).arg ≠ Real.pi := by
    intro hh
    have hp := positive_re_of_near_one ((F.slowNear w).trans_lt (by norm_num))
    have hc := Complex.arg_eq_pi_iff.mp hh
    linarith [hc.1]
  change conj ((newtonSampleScaleDefect F u).val w) = (newtonSampleScaleDefect F u).val z
  simp only [newtonSampleScaleDefect_eval,map_add,map_sub,← Complex.log_conj _ harg,
    eval _ (F.multiplier_real hN),eval _ hu]
  exact sub_right_inj.mpr (eval _ (newtonStripReal_shift α hu))

namespace NewtonOldState

variable {R s α : ℝ} {I : NewtonAdmissiblePath R} {h : s < R}

theorem slowFrame_real (X : NewtonOldState I h α) (hI : I.Real) :
    NewtonNormalReal X.slowFrame.N :=
  (newtonSampledColumns_real (α:=α) hI h).normal_real (ht:=X.tangentLower)

theorem input_real (X : NewtonOldState I h α) (hI : I.Real)
    (hlog : NewtonStripReal X.scaleLog) : X.input.Real :=
  ⟨newtonSampledColumns_real hI h,(newtonSampledColumns_real (α:=α) hI h).reciprocal_real (ht:=X.tangentLower),
    X.slowFrame.slope_real (X.slowFrame_real hI),hlog,hI.sampleDefect_real h.le α X.defectLe⟩

theorem rows_real (X : NewtonOldState I h α) (hI : I.Real)
    (hlog : NewtonStripReal X.scaleLog) :
    NewtonRealCoefficients X.coefficients ∧ NewtonStripReal X.input.fastDiagonal ∧
      NewtonStripReal X.coefficients.heightRhs :=
  let hX := X.input_real hI hlog
  let hb := hX.coefficients_real
  ⟨⟨hb.U,hb.T,hb.D,hb.fm,hb.fv,hb.sm,hb.sv,hb.tm,hb.tv,hb.fastRhs,hb.slowRhs,hb.tangentRhs⟩,
    hX.fastDiagonal_real,
    newtonStripReal_neg (newtonSampleScaleDefect_real X.slowFrame (X.slowFrame_real hI) hlog)⟩

end NewtonOldState

#print axioms NewtonAdmissiblePath.Real.sampleDefect_real
#print axioms NewtonSampledColumns.Real.normal_real
#print axioms newtonSampleScaleDefect_real
#print axioms NewtonOldState.rows_real

end CoupledNewtonData
end
end BasinCrisis
