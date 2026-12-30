import NT.DynamicalSystems.BasinCrisis.NewtonActualStageFrameComparison

namespace BasinCrisis
namespace CoupledNewtonData

open Set Metric

noncomputable section

/-- Read the absolute older defect and the mixed defect bound from the
physical traces. Restricting this sample does not change its values. -/
theorem literal_stage_restricted_defect_pair
    {A : NewtonDeckAmbient} {s w α β L e₁ e₂ D u : ℝ} {hw : 0 < w} {i : ℕ}
    (X : NewtonLiteralStage A s w α L e₁ hw i) (Y : NewtonLiteralStage A s w β L e₂ hw i)
    (h : u ≤ newtonFiveWork s w i 0) (hE : 0 ≤ e₂) (hD : 0 ≤ D)
    (hPair : NewtonLiteralPairResidual X Y D) :
    newtonVectorSup (Y.old.input.restrict h).defect ≤ e₂/2 ∧
      newtonVectorSup ((X.old.input.restrict h).defect-(Y.old.input.restrict h).defect) ≤ D := by
  let hR := newtonMeasuredActive_lt s hw i
  have hX (z : fourierStrip u) :
      newtonVectorEval (X.old.input.restrict h).defect z =
        newtonLiteralConjugacyDefect X.path.ambient X.path.k X.path.μ X.path.ν α z :=
    X.path.sampleDefect_eval hR.le α X.old.defectLe (stripInclusion h z)
  have hY (z : fourierStrip u) :
      newtonVectorEval (Y.old.input.restrict h).defect z =
        newtonLiteralConjugacyDefect Y.path.ambient Y.path.k Y.path.μ Y.path.ν β z :=
    Y.path.sampleDefect_eval hR.le β Y.old.defectLe (stripInclusion h z)
  constructor
  · apply newtonVectorSup_le_of_eval (by positivity)
    intro z
    rw [hY]
    exact Y.conjugacy z (z.property.trans_le (h.trans hR.le))
  · apply newtonVectorSup_le_of_eval hD
    intro z
    change ‖newtonVectorEval (X.old.input.restrict h).defect z-
      newtonVectorEval (Y.old.input.restrict h).defect z‖ ≤ _
    rw [hX,hY]
    exact hPair.conjugacy (stripInclusion (h.trans hR.le) z)

private theorem actual_retained_top_difference_restrict
    {S R R' u α β : ℝ} {I : NewtonAdmissiblePath R} {J : NewtonAdmissiblePath R'}
    {hI : S < R} {hJ : S < R'} (X : NewtonOldState I hI α) (Y : NewtonOldState J hJ β)
    (h : u ≤ S) :
    retainedTopDifference (X.coefficients.map (newtonRestrict h)) (Y.coefficients.map (newtonRestrict h)) =
      retainedTopDifference (X.input.restrict h).coefficients (Y.input.restrict h).coefficients := by
  rw [NewtonCoefficientInput.coefficients_restrict,NewtonCoefficientInput.coefficients_restrict]
  rfl

set_option maxHeartbeats 1550000 in
/-- The narrowed coefficients used by the actual two realized stages.
Their mixed residual estimate retains the factor of the older
physical residual multiplying the change of the moving read frame.
The fourth residual instead follows directly from the paired datum. -/
theorem literal_stage_retained_pair_inputs
    {A : NewtonDeckAmbient} {s w α β L e₁ e₂ D E t u r K : ℝ} {hw : 0 < w} {i : ℕ}
    (X : NewtonLiteralStage A s w α L e₁ hw i) (Y : NewtonLiteralStage A s w β L e₂ hw i)
    (ht : t < newtonFiveWork s w i 0) (hu : u < t)
    (hPair : literalCenteredPairSize X Y ≤ D)
    (hResidual : NewtonLiteralPairResidual X Y E) (hE : 0 ≤ E) (h₂ : 0 ≤ e₂)
    (hK : 2 ≤ K)
    (hTX : newtonVectorSup (newtonLiftTangent (newtonMeasuredActive_lt s hw i) X.path.k) ≤ K)
    (hTY : newtonVectorSup (newtonLiftTangent (newtonMeasuredActive_lt s hw i) Y.path.k) ≤ K)
    (hLX : ‖X.old.scaleLog.val‖ ≤ 1/16) (hLY : ‖Y.old.scaleLog.val‖ ≤ 1/16)
    (c : fourierStrip t → NewtonParameterizedState)
    (hBall : ∀ z, closedBall (c z) r ⊆ A.tube)
    (hSecond : ∀ z x, x ∈ closedBall (c z) r → ‖A.second x‖ ≤ K)
    (hFirst : ∀ z : fourierStrip t, ‖A.first (newtonLiftPath Y.path.k Y.path.μ Y.path.ν z)‖ ≤ K)
    (hX : ∀ z, newtonLiftPath X.path.k X.path.μ X.path.ν z ∈ closedBall (c z) r)
    (hY : ∀ z, newtonLiftPath Y.path.k Y.path.μ Y.path.ν z ∈ closedBall (c z) r) :
    let r := newtonRestrict (hu.trans ht).le
    let B := X.old.coefficients.map r
    let B' := Y.old.coefficients.map r
    let C := newtonFramePairWidthCost K D α β (newtonFiveWork s w i 0) t u
    NewtonColumnsBound (retainedTopDifference B B') (newtonTopColumnDiffCost K C) ∧
      ‖(r X.old.input.fastDiagonal-r Y.old.input.fastDiagonal).val‖ ≤ newtonTopColumnDiffCost K C ∧
      NewtonResidualsBound (retainedTopDifference B B') (newtonShiftedReadDiffCost K C E (e₂/2)) ∧
      ‖(B.heightRhs-B'.heightRhs).val‖ ≤ E := by
  let h := (hu.trans ht).le
  let r := newtonRestrict h
  let B := X.old.coefficients.map r
  let B' := Y.old.coefficients.map r
  let C := newtonFramePairWidthCost K D α β (newtonFiveWork s w i 0) t u
  let R := newtonRawPairWidthCost K D α β (newtonFiveWork s w i 0) t
  have ⟨hRead,hRaw,hRaw'⟩ := literal_stage_frame_comparison X Y ht hu hPair hK hTX hTY hLX hLY c
    hBall hSecond hFirst hX hY
  have hR := literal_stage_restricted_defect_pair X Y h h₂ hE hResidual
  have hRC : R ≤ C := by
    have hK₀ : 0 ≤ K := by linarith
    have hD₀ := dist_nonneg.trans hPair
    have hg := half_pos (sub_pos.mpr ht)
    have hg' := half_pos (sub_pos.mpr hu)
    have hg'' : 0 < (newtonFiveWork s w i 0-u)/2 := half_pos (sub_pos.mpr (hu.trans ht))
    have hR₀ : 0 ≤ R := by unfold R newtonRawPairWidthCost; positivity
    have hVa : 0 ≤ (1+2*K)^2*R+(1/4)/((t-u)/2)*|α-β| := by positivity
    have hv : 0 ≤ (1/16:ℝ)/((newtonFiveWork s w i 0-u)/2)*|α-β| := by positivity
    change R ≤ 4*(5*R+2*((1+2*K)^2*R+(1/4)/((t-u)/2)*|α-β|)+D+
      (1/16)/((newtonFiveWork s w i 0-u)/2)*|α-β|)
    linarith
  have hTop := hRead.top_columns_difference hRaw.fast hRaw.slow hRaw.height hRaw.angle
    (hRaw'.fast.trans hRC) (hRaw'.slow.trans hRC) (hRaw'.height.trans hRC) (hRaw'.angle.trans hRC)
  have hRhs := hRead.top_residuals_difference hR.1 hR.2
  have hEq := actual_retained_top_difference_restrict X.old Y.old h
  have hHeight : ‖(B.heightRhs-B'.heightRhs).val‖ ≤ E := by
    let f := newtonSampleScaleDefect X.old.slowFrame X.old.scaleLog
    let g := newtonSampleScaleDefect Y.old.slowFrame Y.old.scaleLog
    change ‖(r (-f)-r (-g)).val‖ ≤ E
    have h₀ : r (-f)-r (-g) = -(r (f-g)) := by
      simp only [map_neg,map_sub]
      abel
    rw [h₀]
    change ‖-(r (f-g)).val‖ ≤ _
    rw [norm_neg]
    exact (newtonRestrict_val_norm_le h _).trans hResidual.scale
  have hCol : NewtonColumnsBound (retainedTopDifference B B') (newtonTopColumnDiffCost K C) := by
    change NewtonColumnsBound (retainedTopDifference (X.old.coefficients.map r) (Y.old.coefficients.map r)) _
    rw [hEq]
    exact hTop.1
  have hSide : NewtonResidualsBound (retainedTopDifference B B') (newtonShiftedReadDiffCost K C E (e₂/2)) := by
    change NewtonResidualsBound (retainedTopDifference (X.old.coefficients.map r) (Y.old.coefficients.map r)) _
    rw [hEq]
    exact hRhs
  exact ⟨hCol,hTop.2,hSide,hHeight⟩

#print axioms literal_stage_restricted_defect_pair
#print axioms literal_stage_retained_pair_inputs

end
end CoupledNewtonData
end BasinCrisis
