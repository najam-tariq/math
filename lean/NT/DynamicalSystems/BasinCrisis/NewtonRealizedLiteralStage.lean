import NT.DynamicalSystems.BasinCrisis.NewtonLiteralMeshStep
import NT.DynamicalSystems.BasinCrisis.NewtonFiveStripMesh

namespace BasinCrisis
namespace CoupledNewtonData

open Set Metric NewtonOldState
noncomputable section

/-- Record the outer width as the actual preceding residual width.
Its formula is the slightly wider geometric mesh. -/
def newtonMeasuredOuter (s w : ℝ) : ℕ → ℝ
  | 0 => newtonFiveOuter s w 0
  | i+1 => newtonFiveWork s w i 4

theorem newtonMeasuredOuter_eq (s w : ℝ) (i : ℕ) :
    newtonMeasuredOuter s w i = newtonFiveOuter s w i := by
  cases i with
  | zero => rfl
  | succ i => exact (newtonFiveOuter_next s w i).symm

theorem newtonMeasuredActive_lt (s : ℝ) {w : ℝ} (hw : 0 < w) (i : ℕ) :
    newtonFiveWork s w i 0 < newtonMeasuredOuter s w i := by
  rw [newtonMeasuredOuter_eq]
  exact newtonFiveWork_lt_outer s hw i

/-- The iteration state consists of the actual admitted path, its
sampled slow graph and its two residual certificates. -/
structure NewtonLiteralStage (Ambient : NewtonDeckAmbient) (s w α L E : ℝ)
    (hw : 0 < w) (i : ℕ) where
  path : NewtonAdmissiblePath (newtonMeasuredOuter s w i)
  map_eq : path.ambient = Ambient
  old : NewtonOldState path (newtonMeasuredActive_lt s hw i) α
  degree : old.L = L
  path_real : path.Real
  scale_real : NewtonStripReal old.scaleLog
  conjugacy : ∀ z ∈ fourierStrip (newtonMeasuredOuter s w i),
    ‖newtonLiteralConjugacyDefect path.ambient path.k path.μ path.ν α z‖ ≤ E/2
  height : ‖(newtonSampleScaleDefect old.slowFrame old.scaleLog).val‖ ≤ E

def NewtonLiteralStage.view {Ambient : NewtonDeckAmbient} {s w α L E : ℝ} {hw : 0 < w} {i : ℕ}
    (X : NewtonLiteralStage Ambient s w α L E hw i) : NewtonLimitState (newtonFiveWork s w i 0) :=
  newtonActiveSample (newtonMeasuredActive_lt s hw i) X.path.k X.old.scaleLog X.path.μ X.path.ν

/-- A witnessed link of the realized sequence. The solved direction
and log correction are those that produce the admitted successor
and its actual restarted path and log scale. -/
structure NewtonLiteralStepWitness {Ambient : NewtonDeckAmbient} {s w α L E E' : ℝ}
    {hw : 0 < w} {i : ℕ}
    (X : NewtonLiteralStage Ambient s w α L E hw i)
    (Y : NewtonLiteralStage Ambient s w α L E' hw (i+1))
    (δ ε ρ K : ℝ) where
  directionWidth : newtonFiveWork s w i 2 ≤ newtonFiveWork s w i 0
  residualWidth : newtonFiveWork s w i 4 < newtonFiveWork s w i 2
  p : NewtonDirections (NewtonAnalytic (newtonFiveWork s w i 2))
  η : NewtonAnalytic (newtonFiveWork s w i 4)
  directionSize : newtonDirectionSize p ≤ K^46*E
  scaleSize : ‖η.val‖ ≤ K^48*E
  room : ℝ
  admitted : NewtonAdmittedNext (δ:=δ) (ε:=ε) X.old directionWidth residualWidth p η ρ room (K^114*E^2)
  nextPath : Y.path = admitted.restartPath
  nextLog : Y.old.scaleLog =
    (admitted.restartOldState (newtonMeasuredActive_lt s hw (i+1))).scaleLog

private theorem newtonWorkAtStep_restart_lt {s w : ℝ} (hw : 0 < w) (i : ℕ) :
    newtonFiveWork s w (i+1) 0 < newtonFiveWork s w i 4 := by
  rw [← newtonFiveWork_restart s w i]
  exact newtonFiveWork_lt hw i 4

theorem newtonWorkAtStep_restart_le {s w : ℝ} (hw : 0 < w) (i : ℕ) :
    newtonFiveWork s w (i+1) 0 ≤ newtonFiveWork s w i 0 :=
  (newtonWorkAtStep_restart_lt hw i).le.trans ((newtonFiveWork_lt hw i 3).le.trans
    ((newtonFiveWork_lt hw i 2).le.trans ((newtonFiveWork_lt hw i 1).le.trans
      (newtonFiveWork_lt hw i 0).le)))

set_option maxHeartbeats 2600000 in
set_option maxRecDepth 4000 in
/-- Solve at the current five widths and restart with the next
measured outer width. The bound for the step is between actual
observations on the next active strip. -/
theorem literal_stage_next
    {Ambient : NewtonDeckAmbient} {s w α L E E' a δ ε r C σ σ₂ ρ D d γ τ K : ℝ}
    {hw : 0 < w} {i n : ℕ} (hs : 0 < s) (ha : s+w ≤ 1)
    (X : NewtonLiteralStage Ambient s w α L E hw i)
    (B₀ : NewtonLiteralTubeData Ambient a α L δ ε r C σ σ₂ ρ D)
    (hOuter : newtonFiveWork s w i 0 ≤ a)
    (hState : dist X.view (newtonActiveSeed (newtonFiveWork s w i 0) α) ≤ d)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ) (hn : τ ≤ n)
    (hε : 0 < ε) (hE : 0 ≤ E) (hK : 2+ε ≤ K) (hC : 25*C ≤ K) (hKs : K⁻¹ ≤ ε/2)
    (hLoss : ∀ k, newtonGapCost (newtonFiveWork s w i k) (newtonFiveWork s w i (k+1)) n γ ≤ K)
    (hCauchy : 1/((newtonFiveWork s w i 2-newtonFiveWork s w i 3)/2) ≤ K)
    (hOldCauchy : 1/((newtonFiveOuter s w i-newtonFiveWork s w i 4)/2) ≤ K)
    (hActive : literalLogResponseCost (newtonFiveWork s w i 2) (newtonFiveWork s w i 3) ρ C ≤ K)
    (tests : NewtonFirstTwoPivotTests (newtonFiveWork s w i 0) (3*s/4) ε ρ γ n)
    (hSmall : ambientPurePivotError (s/2) (s/4) ε (2*ρ) C (2*ρ) (σ₂+C*d) (σ₂+C*d) (2*ρ) +
      literalLogResponseCost (s/2) (s/4) ρ C*
        literalFreeDirectionBudget (newtonFiveWork s w i 0) (3*s/4) (s/2) ε ρ γ n ≤ ε)
    (hStep : d+K^50*E ≤ D) (hBudget : 2*(K^114*E^2) ≤ E') :
    ∃ Y : NewtonLiteralStage Ambient s w α L E' hw (i+1),
      dist (newtonActiveRestrict (newtonWorkAtStep_restart_le hw i) X.view) Y.view ≤ K^50*E ∧
      Nonempty (NewtonLiteralStepWitness X Y δ ε ρ K) := by
  let h := newtonMeasuredActive_lt s hw i
  let s₀ := newtonFiveWork s w i 0
  let T := newtonFiveWork s w i 2
  let U := newtonFiveWork s w i 4
  let V := newtonFiveWork s w (i+1) 0
  have hw₁ : w ≤ 1 := by linarith
  obtain ⟨Top,Log⟩ := newtonFive_widths hs hw hw₁ i
  obtain ⟨Fixed,hFT,hJH⟩ := newtonFive_fixed_pivot_widths hs hw ha i
  let hT := Top.to_source.le
  let hUT := Log.response.trans Log.direction
  let hVU := newtonWorkAtStep_restart_lt (s:=s) hw i
  have tube : NewtonLiteralTubeData X.path.ambient a α X.old.L δ ε r C σ σ₂ ρ D :=
    X.degree.symm ▸ (X.map_eq.symm ▸ B₀)
  have hGap : 1/((T-U)/2) ≤ K := by
    have gap : 0 < (T-newtonFiveWork s w i 3)/2 := half_pos (sub_pos.mpr Log.direction)
    exact (one_div_le_one_div_of_le gap (by linarith [Log.response])).trans hCauchy
  have hOldGap : 1/((newtonMeasuredOuter s w i-U)/2) ≤ K := by
    rw [newtonMeasuredOuter_eq]
    exact hOldCauchy
  obtain ⟨p,η,hp,hη,⟨N⟩⟩ := literal_mesh_step X.old X.path_real X.scale_real tube hOuter hState
    Fixed Top Log hFT hJH hγ hα hn hε hK hC hE hKs
    (hLoss 0) (hLoss 1) (hLoss 3) hGap hOldGap X.conjugacy X.height tests hSmall hActive hStep
  obtain ⟨hDef,hScale⟩ := N.restart_normalized_budget hVU
  let Y : NewtonLiteralStage Ambient s w α L E' hw (i+1) :=
    ⟨N.restartPath,N.map_eq.trans X.map_eq,N.restartOldState hVU,X.degree,
      N.restart_path_real,N.restart_scale_real hVU,
      (fun z hz => (hDef z hz).trans (div_le_div_of_nonneg_right hBudget (by norm_num))),
      hScale.trans hBudget⟩
  refine ⟨Y,?_,⟨⟨hT,hUT,p,η,hp,hη,d+K^50*E,N,rfl,rfl⟩⟩⟩
  have hD₀ : 0 ≤ d := dist_nonneg.trans hState
  have hStep₀ : 0 ≤ K^50*E := by positivity
  have hd : d ≤ D := (le_add_of_nonneg_right hStep₀).trans hStep
  have hInfo := NewtonLiteralFrameNeighborhood.of_active_distance
    (I:=X.path) (h:=h) (tube.jets.seedTube tube.first) hOuter (hd.trans tube.room) (hd.trans tube.frameRoom)
    tube.radius_nonneg tube.radius_small
    ((add_le_add (le_refl σ) (mul_le_mul_of_nonneg_left hd tube.jets.bound_nonneg)).trans tube.jetRoom)
    X.old.scaleLog hState tube.shear
  have h50 := X.old.literal_active_step_displacement hInfo.1 hInfo.2.1 hT hUT
    (by linarith : 2 ≤ K) hE hGap p hp η hη
  let hU := hUT.le.trans hT
  let y := newtonActiveSample hUT N.path.k (X.old.correctedScaleLog hU η) N.path.μ N.path.ν
  have he : dist (newtonActiveRestrict hU X.view) y ≤ K^50*E := by
    unfold NewtonLiteralStage.view y
    rw [newtonActiveSample_restrict h hU,N.embedding_eq,N.height_eq,N.angle_eq]
    exact h50
  have hy : Y.view = newtonActiveRestrict hVU.le y := by
    unfold NewtonLiteralStage.view y
    rw [newtonActiveSample_restrict hUT hVU.le]
    exact newtonActiveSample_restrict_source hUT.le hVU N.path.k
      (newtonRestrict hVU.le (X.old.correctedScaleLog hU η)) N.path.μ N.path.ν
  rw [hy,← newtonActiveRestrict_comp hU hVU.le]
  exact (newtonActiveRestrict_dist_le _ _ _).trans he

#print axioms literal_stage_next

end
end CoupledNewtonData
end BasinCrisis
