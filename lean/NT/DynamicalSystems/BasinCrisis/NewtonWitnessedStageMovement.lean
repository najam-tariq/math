import NT.DynamicalSystems.BasinCrisis.NewtonRealizedLiteralStage
import NT.DynamicalSystems.BasinCrisis.NewtonLiteralHeightTransport
import NT.DynamicalSystems.BasinCrisis.NewtonRealizedAngleRecurrence
import NT.DynamicalSystems.BasinCrisis.NewtonAmbientLogBounds

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- The observed increment of a physical correction. Its tangent
component is the derivative of the displacement, with no seed
tangent added. -/
def newtonCorrectionObservation {T U : ℝ} (h : U < T)
    (c : NewtonAnalyticVector T) (η : NewtonAnalytic U) (m v : ℂ) : NewtonLimitState U :=
  (newtonVectorBounded (newtonAnalyticVectorRestrict h.le c),
    newtonVectorBounded (newtonVectorLinearMap (newtonAnalyticDerivative h) c),η.val,m,v)

private theorem newtonVectorBounded_add {s : ℝ} (u v : NewtonAnalyticVector s) :
    newtonVectorBounded (u+v) = newtonVectorBounded u+newtonVectorBounded v := by
  apply BoundedContinuousFunction.ext
  intro z
  exact newtonVectorEval_add u v z

private theorem newtonAnalyticVectorRestrict_add_comp {R T U : ℝ} (hT : T ≤ R) (hU : U ≤ T)
    (k : NewtonAnalyticVector R) (v : NewtonAnalyticVector T) :
    newtonAnalyticVectorRestrict hU (newtonAnalyticVectorRestrict hT k+v) =
      newtonAnalyticVectorRestrict (hU.trans hT) k+newtonAnalyticVectorRestrict hU v := by
  rcases k with ⟨a,b,c⟩
  rcases v with ⟨d,e,f⟩
  simp only [newtonAnalyticVectorRestrict,Prod.mk_add_mk,map_add,newtonRestrict_comp_apply]

private theorem newtonActiveRestrict_add {R s : ℝ} (h : s ≤ R) (u v : NewtonLimitState R) :
    newtonActiveRestrict h (u+v) = newtonActiveRestrict h u+newtonActiveRestrict h v := by
  refine Prod.ext (BoundedContinuousFunction.ext fun _ => rfl) (Prod.ext
    (BoundedContinuousFunction.ext fun _ => rfl) (Prod.ext (BoundedContinuousFunction.ext fun _ => rfl) rfl))

/-- Taking the observation of the updated embedding is exactly
addition of the observed physical correction. -/
theorem newtonActiveSample_add_correction {R T U s : ℝ}
    (h : s < R) (hT : T ≤ s) (hUT : U < T)
    (k : NewtonAnalyticVector R) (v : NewtonAnalyticVector T)
    (u : NewtonAnalytic s) (η : NewtonAnalytic U) (μ ν m a : ℂ) :
    newtonActiveSample hUT (newtonAnalyticVectorRestrict (hT.trans h.le) k+v)
        (newtonRestrict (hUT.le.trans hT) u+η) (μ+m) (ν+a) =
      newtonActiveRestrict (hUT.le.trans hT) (newtonActiveSample h k u μ ν)+
        newtonCorrectionObservation hUT v η m a := by
  rw [newtonActiveSample_restrict]
  unfold newtonActiveSample newtonCorrectionObservation
  rw [newtonAnalyticVectorRestrict_add_comp,newtonLiftTangent_corrected,
    newtonVectorBounded_add,newtonVectorBounded_add]
  rfl

set_option maxHeartbeats 1050000 in
/-- The movement between two realized stages is the observation of
their own solved correction, restricted to the actual next active
width. -/
theorem NewtonLiteralStepWitness.observed_movement
    {A : NewtonDeckAmbient} {s w α L E E' δ ε ρ K : ℝ} {hw : 0 < w} {i : ℕ}
    {X : NewtonLiteralStage A s w α L E hw i} {Y : NewtonLiteralStage A s w α L E' hw (i+1)}
    (N : NewtonLiteralStepWitness X Y δ ε ρ K) :
    Y.view-newtonActiveRestrict (newtonWorkAtStep_restart_le hw i) X.view =
      newtonActiveRestrict (newtonMeasuredActive_lt s hw (i+1)).le
        (newtonCorrectionObservation N.residualWidth (X.old.correctionVector N.directionWidth N.p)
          N.η N.p.2.2.2.1 N.p.2.2.2.2) := by
  let h := newtonMeasuredActive_lt s hw i
  let hv := newtonMeasuredActive_lt s hw (i+1)
  let u := X.old.correctedScaleLog (N.residualWidth.le.trans N.directionWidth) N.η
  have hY : Y.view = newtonActiveRestrict hv.le
      (newtonActiveSample N.residualWidth N.admitted.path.k u N.admitted.path.μ N.admitted.path.ν) := by
    unfold NewtonLiteralStage.view
    rw [newtonActiveSample_restrict]
    have hlog : Y.old.scaleLog = newtonRestrict hv.le u := N.nextLog
    rw [hlog,N.nextPath]
    exact newtonActiveSample_restrict_source N.residualWidth.le hv N.admitted.path.k
      (newtonRestrict hv.le u) N.admitted.path.μ N.admitted.path.ν
  let c := newtonCorrectionObservation N.residualWidth
    (X.old.correctionVector N.directionWidth N.p) N.η N.p.2.2.2.1 N.p.2.2.2.2
  have hY' : Y.view = newtonActiveRestrict hv.le
      (newtonActiveRestrict (N.residualWidth.le.trans N.directionWidth) X.view+c) := by
    apply hY.trans
    apply congrArg (newtonActiveRestrict hv.le)
    rw [N.admitted.embedding_eq,N.admitted.height_eq,N.admitted.angle_eq]
    exact newtonActiveSample_add_correction h N.directionWidth N.residualWidth X.path.k
      (X.old.correctionVector N.directionWidth N.p) X.old.scaleLog N.η X.path.μ X.path.ν
      N.p.2.2.2.1 N.p.2.2.2.2
  have hSum := newtonActiveRestrict_add hv.le (newtonActiveRestrict
    (N.residualWidth.le.trans N.directionWidth) X.view) c
  have hComp := newtonActiveRestrict_comp (N.residualWidth.le.trans N.directionWidth) hv.le X.view
  have hAt : Y.view = newtonActiveRestrict (newtonWorkAtStep_restart_le hw i) X.view+
      newtonActiveRestrict hv.le c := by
    exact hY'.trans (hSum.trans (congrArg (fun a => a+newtonActiveRestrict hv.le c) hComp))
  rw [hAt,add_sub_cancel_left]
  rfl

private theorem vector_observation_norm_le {s : ℝ} (v : NewtonAnalyticVector s) :
    ‖newtonVectorBounded v‖ ≤ newtonVectorSup v :=
  (BoundedContinuousFunction.norm_le (newtonVectorSup_nonneg v)).2 (newtonVectorEval_norm_le v)

private theorem vector_observation_sub {s : ℝ} (u v : NewtonAnalyticVector s) :
    newtonVectorBounded (u-v) = newtonVectorBounded u-newtonVectorBounded v := by
  apply BoundedContinuousFunction.ext
  intro z
  rfl

/-- The actual two-correction movement estimate after differentiating
the displacement difference and restricting all other components. -/
theorem newtonCorrectionObservation_dist_le {T U C E P : ℝ} (h : U < T)
    (u v : NewtonAnalyticVector T) (η ζ : NewtonAnalytic U) (m n a b : ℂ)
    (hC : newtonVectorSup (u-v) ≤ C) (hE : ‖(η-ζ).val‖ ≤ E)
    (hm : ‖m-n‖ ≤ P) (ha : ‖a-b‖ ≤ P) :
    dist (newtonCorrectionObservation h u η m a) (newtonCorrectionObservation h v ζ n b) ≤
      max C (max (C/((T-U)/2)) (max E P)) := by
  have hC' : ‖(u-v).1.val‖ ≤ C ∧ ‖(u-v).2.1.val‖ ≤ C ∧ ‖(u-v).2.2.val‖ ≤ C := by
    simpa only [newtonVectorSup,max_le_iff] using hC
  obtain ⟨h₁,h₂,h₃⟩ := hC'
  let r := newtonAnalyticVectorRestrict h.le
  let D := newtonVectorLinearMap (newtonAnalyticDerivative h)
  have hr : r u-r v = r (u-v) := by
    rcases u with ⟨a,b,c⟩
    rcases v with ⟨d,e,f⟩
    simp only [r,newtonAnalyticVectorRestrict,Prod.mk_sub_mk,map_sub]
  have hraw : newtonVectorSup (r (u-v)) ≤ C :=
    max_le ((newtonRestrict_val_norm_le _ _).trans h₁)
      (max_le ((newtonRestrict_val_norm_le _ _).trans h₂) ((newtonRestrict_val_norm_le _ _).trans h₃))
  have hg := (half_pos (sub_pos.mpr h)).le
  have hder : newtonVectorSup (D (u-v)) ≤ C/((T-U)/2) :=
    max_le ((newtonAnalyticDerivative_bound h _).trans (div_le_div_of_nonneg_right h₁ hg))
      (max_le ((newtonAnalyticDerivative_bound h _).trans (div_le_div_of_nonneg_right h₂ hg))
        ((newtonAnalyticDerivative_bound h _).trans (div_le_div_of_nonneg_right h₃ hg)))
  have hu : ‖newtonVectorBounded (r u)-newtonVectorBounded (r v)‖ ≤ C := by
    rw [← vector_observation_sub,hr]
    exact (vector_observation_norm_le _).trans hraw
  have hv : ‖newtonVectorBounded (D u)-newtonVectorBounded (D v)‖ ≤ C/((T-U)/2) := by
    rw [← vector_observation_sub,← map_sub D]
    exact (vector_observation_norm_le _).trans hder
  rw [dist_eq_norm]
  change max ‖newtonVectorBounded (r u)-newtonVectorBounded (r v)‖
    (max ‖newtonVectorBounded (D u)-newtonVectorBounded (D v)‖
      (max ‖(η-ζ).val‖ (max ‖m-n‖ ‖a-b‖))) ≤ _
  exact max_le_max hu (max_le_max hv (max_le_max hE (max_le hm ha)))

/-- The comparison on the actual next active strip follows from the
solved corrections of the retained witnesses. -/
theorem literal_witnessed_pair_movement_bound
    {A : NewtonDeckAmbient} {s w α β L E E' F F' δ ε ρ K C V P : ℝ} {hw : 0 < w} {i : ℕ}
    {X : NewtonLiteralStage A s w α L E hw i} {X' : NewtonLiteralStage A s w α L E' hw (i+1)}
    {Y : NewtonLiteralStage A s w β L F hw i} {Y' : NewtonLiteralStage A s w β L F' hw (i+1)}
    (U : NewtonLiteralStepWitness X X' δ ε ρ K) (W : NewtonLiteralStepWitness Y Y' δ ε ρ K)
    (hc : newtonVectorSup (X.old.correctionVector U.directionWidth U.p-
      Y.old.correctionVector W.directionWidth W.p) ≤ C)
    (hη : ‖(U.η-W.η).val‖ ≤ V)
    (hm : ‖U.p.2.2.2.1-W.p.2.2.2.1‖ ≤ P) (ha : ‖U.p.2.2.2.2-W.p.2.2.2.2‖ ≤ P) :
    literalPairMovementSize X Y X' Y' ≤
      max C (max (C/((newtonFiveWork s w i 2-newtonFiveWork s w i 4)/2)) (max V P)) := by
  unfold literalPairMovementSize
  dsimp only
  rw [U.observed_movement,W.observed_movement]
  exact (newtonActiveRestrict_dist_le _ _ _).trans
    (newtonCorrectionObservation_dist_le U.residualWidth _ _ _ _ _ _ _ _ hc hη hm ha)

#print axioms newtonActiveSample_add_correction
#print axioms NewtonLiteralStepWitness.observed_movement
#print axioms literal_witnessed_pair_movement_bound

end
end CoupledNewtonData
end BasinCrisis
