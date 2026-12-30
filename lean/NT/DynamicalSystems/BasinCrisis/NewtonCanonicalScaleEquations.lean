import NT.DynamicalSystems.BasinCrisis.NewtonActualScaleData

namespace BasinCrisis
namespace CoupledNewtonData
namespace NewtonOldState

noncomputable section

variable {R s α T H U : ℝ} {I : NewtonAdmissiblePath R} {h : s < R}

/-- The predicted normal increment in the literal scale datum agrees
with the increment used by the log response. -/
theorem canonicalScaleData_prediction (X : NewtonOldState I h α) (hT : T ≤ s)
    (hU : U ≤ s) (hUT : U < T) (p : NewtonDirections (NewtonAnalytic T)) (η : NewtonAnalytic U)
    (Y : NewtonSampledColumns U) (hy : ∀ z, (1/2:ℝ) ≤ ‖Y.tangent.1.val z‖)
    (hn : NearStripNormal U (Y.normal hy).stripValues X.L) :
    (X.canonicalScaleData hT hU hUT p η Y hy hn).predictedNormal =
      newtonIncrementBlock ((X.logInputs hT hU).prediction hUT p) := by
  let J := X.logInputs hT hU
  let W := X.canonicalScaleData hT hU hUT p η Y hy hn
  have hk : framedStripReciprocal W.X W.hx = J.k.val := by
    ext z
    rfl
  change framedNormalVariation (framedStripReciprocal W.X W.hx) W.X W.H =
    newtonIncrementBlock (J.prediction hUT p)
  rw [hk]
  exact (newtonNormalPrediction_apply J.k J.tangent J.fast J.slow
    (J.deltaTangent hUT) (J.deltaFast hUT) (J.deltaSlow hUT) p).symm

#print axioms canonicalScaleData_prediction

end
end NewtonOldState

/-- Exact reads needed to convert the solved logarithmic row into
the equations of the moving-frame Taylor estimate. -/
structure NewtonScaleFrameReads {s α : ℝ} (W : NewtonScaleData s α)
    (F G : NewtonSlowOperatorFrame s α) (b : NewtonBlockIncrement s) : Prop where
  oldBlock : W.oldNormal = F.N.stripValues
  newBlock : W.newNormal = G.N.stripValues
  predicted : W.predictedNormal = newtonIncrementBlock b
  oldDegree : F.L = W.L
  newDegree : G.L = W.L
  oldSlope : W.P = F.P.val
  newSlope : W.Q = G.P.val
  slopeVariation : W.V = (F.slopeResponse b).val

/-- The two sampled slow graphs and the restricted log solve close
the equations required by the nonlinear scale estimate. -/
theorem NewtonScaleFrameReads.equations {s α : ℝ} {W : NewtonScaleData s α}
    {F G : NewtonSlowOperatorFrame s α} {b : NewtonBlockIncrement s}
    (A : NewtonScaleFrameReads W F G b)
    (hX : HolomorphicMovingFrame W.X) (hY : HolomorphicMovingFrame W.Y)
    (u η : NewtonAnalytic s) (hu : W.h = u.val) (hη : W.η = η.val)
    (hrow : newtonCohomology s α η + F.logBlockResponse b = -newtonSampleScaleDefect F u) :
    NewtonScaleEquations W := by
  have hNo : NearStripNormal s W.oldNormal W.L := by
    rw [A.oldBlock,← A.oldDegree]
    exact F.near
  have hNn : NearStripNormal s W.newNormal W.L := by
    rw [A.newBlock,← A.newDegree]
    exact G.near
  have hGo : SlowGraphEquation α W.oldNormal W.P := by rw [A.oldBlock,A.oldSlope]; exact F.graph
  have hGn : SlowGraphEquation α W.newNormal W.Q := by rw [A.newBlock,A.newSlope]; exact G.graph
  have hV : SlowLinearEquation α W.oldNormal W.predictedNormal W.P W.V := by
    rw [A.oldBlock,A.predicted,A.oldSlope,A.slopeVariation]
    exact F.slopeResponse_equation b
  have hP : ‖W.P‖ ≤ 1/4 := A.oldSlope.symm ▸ F.small
  have hQ : ‖W.Q‖ ≤ 1/4 := A.newSlope.symm ▸ G.small
  refine ⟨hX,hY,hNo,hNn,hP,hQ,A.oldSlope.symm ▸ F.P.property.1,hGo,hGn,hV,?_⟩
  let n := slowBaseN W.oldNormal W.P
  let hN (z : fourierStrip s) : ‖n z-1‖ ≤ 5/32 :=
    (slow_graph_triangularization W.hL hNo hP hGo z).2.1
  let dN := slowMultiplierLinearVariation W.oldNormal W.predictedNormal W.P W.V
  have he := newton_scale_row_cancellation (newtonSampleScaleDefect F u) (F.logBlockResponse b) η hrow
  rw [F.logBlockResponse_apply] at he
  change (stripSlowLog n hN+W.h-stripShift α W.h)+(W.η-stripShift α W.η)+
    stripSlowLogVariation n dN hN = 0
  ext z
  have hv := congrArg (fun f : StripFunction s => f z) he
  have hne : n = F.nSlow.val := by
    unfold n
    rw [A.oldBlock,A.oldSlope]
    rfl
  have hde : dN = slowMultiplierLinearVariation F.N.stripValues (newtonIncrementBlock b) F.P.val
      (F.slopeResponse b).val := by
    unfold dN
    rw [A.oldBlock,A.predicted,A.oldSlope,A.slopeVariation]
  simp only [BoundedContinuousFunction.add_apply,BoundedContinuousFunction.sub_apply,
    BoundedContinuousFunction.coe_zero,Pi.zero_apply,stripSlowLogVariation_apply,stripSlowLog_apply,
    stripShift_apply,hne,hde,hu,hη]
  simpa only [BoundedContinuousFunction.add_apply,BoundedContinuousFunction.sub_apply,
    BoundedContinuousFunction.coe_zero,Pi.zero_apply,stripSlowLogVariation_apply,
    stripShift_apply,newtonSampleScaleDefect_eval] using hv

namespace NewtonOldState

variable {R s α T U : ℝ} {I : NewtonAdmissiblePath R} {h : s < R}

theorem canonicalScaleData_frameReads (X : NewtonOldState I h α) (hT : T ≤ s)
    (hU : U ≤ s) (hUT : U < T) (p : NewtonDirections (NewtonAnalytic T)) (η : NewtonAnalytic U)
    (Y : NewtonSampledColumns U) (hy : ∀ z, (1/2:ℝ) ≤ ‖Y.tangent.1.val z‖)
    (hn : NearStripNormal U (Y.normal hy).stripValues X.L) :
    NewtonScaleFrameReads (X.canonicalScaleData hT hU hUT p η Y hy hn) (X.logInputs hT hU).F
      (Y.solveSlowFrame α hy X.large hn) ((X.logInputs hT hU).prediction hUT p) :=
  ⟨(X.literal_logInput_normal_framed hT hU).symm,(Y.normal_eq_framed hy).symm,
    X.canonicalScaleData_prediction hT hU hUT p η Y hy hn,rfl,rfl,rfl,rfl,rfl⟩

#print axioms canonicalScaleData_frameReads

end NewtonOldState

#print axioms NewtonScaleFrameReads.equations

end CoupledNewtonData
end BasinCrisis
