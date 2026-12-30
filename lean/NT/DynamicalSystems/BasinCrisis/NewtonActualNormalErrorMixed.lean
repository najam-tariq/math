import NT.DynamicalSystems.BasinCrisis.NewtonAmbientBlockErrorMixed

namespace BasinCrisis
namespace CoupledNewtonData

open Metric Set

noncomputable section

set_option maxHeartbeats 900000 in
/-- Recover the old ambient prediction error size from the actual
single-step Taylor costs, independently of the second step. -/
theorem NewtonScaleAmbientReads.ambientColumnError_size_of_cost {s α μ ν K ρ r : ℝ}
    {I : NewtonConjugacyData s α μ ν} {W : NewtonScaleData s α}
    (hI : NewtonConjugacyReads I) (A : NewtonScaleAmbientReads I W)
    (hK : 0 ≤ K) (cost : NewtonScaleCosts A K ρ r) :
    MovingFrameBound W.ambientColumnError (K*ρ^2) := by
  apply movingFrameBound_of_evaluation (by positivity)
  intro z
  have hf := moving_frame_ambient_column_bounds (L:=K) (C:=K) hK
    ((cost.physical z).trans cost.room) (cost.ambient z) (cost.ambientLip z)
    (cost.ambientBound z) (cost.tangent z)
  have hsq : K*‖I.physicalIncrement z‖^2 ≤ K*ρ^2 := by gcongr; exact cost.physical z
  rw [NewtonScaleData.ambientColumnError,movingFrameEvaluation_delta,movingFrameEvaluation_delta,
    A.oldColumn,A.newColumn,A.predictColumn,I.newState_eq hI z]
  exact movingFrameBound_mono hf.2 hsq

set_option maxHeartbeats 1600000 in
/-- The normal increments in the two actual log rows have a mixed
prediction error on the common seed balls. The old column error
size comes from the older step's actual Taylor cost. -/
theorem mixed_actual_normal_prediction_of_seed_balls
    {s a R α β μ ν μ' ν' θ r : ℝ} (ha : a < R) (hs : s ≤ a)
    (A : NewtonDeckAmbient)
    (hBall : ∀ z ∈ fourierStrip R, closedBall (newtonSeedInput θ z) r ⊆ A.tube) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ {I : NewtonConjugacyData s α μ ν} {J : NewtonConjugacyData s β μ' ν'}
        {W : NewtonScaleData s α} {Z : NewtonScaleData s β}
        {F G : NewtonSlowOperatorFrame s α} {F' G' : NewtonSlowOperatorFrame s β}
        {H H' : NewtonBlockIncrement s}
        (IRead : NewtonConjugacyReads I) (JRead : NewtonConjugacyReads J)
        (U : NewtonScaleAmbientReads I W) (V : NewtonScaleAmbientReads J Z)
        (hf : NewtonScaleFrameReads W F G H) (hg : NewtonScaleFrameReads Z F' G' H'),
      I.D = A.first → J.D = A.first → U.J = A.second → V.J = A.second →
      ∀ {M B D K F₀ d E N ρ r' : ℝ}, 0 ≤ M → 0 ≤ B → 0 ≤ D → 2 ≤ K → 0 ≤ N →
      (∀ z : fourierStrip s, I.bareOld z ∈ closedBall (newtonSeedInput θ z) (r-M)) →
      (∀ z : fourierStrip s, J.bareOld z ∈ closedBall (newtonSeedInput θ z) (r-M)) →
      (∀ z : fourierStrip s, ‖I.physicalIncrement z‖ ≤ M) →
      (∀ z : fourierStrip s, ‖J.physicalIncrement z‖ ≤ M) →
      (∀ z : fourierStrip s, ‖I.bareOld z-J.bareOld z‖ ≤ B) →
      (∀ z : fourierStrip s, ‖I.physicalIncrement z-J.physicalIncrement z‖ ≤ D) →
      MovingFrameBound W.X K → MovingFrameBound Z.X K →
      MovingFrameBound (W.X.delta Z.X) F₀ → MovingFrameBound (W.Y.delta Z.Y) F₀ →
      MovingFrameBound (W.Y.delta W.X) d → MovingFrameBound (Z.Y.delta Z.X) d →
      MovingFrameBound ((W.Y.delta W.X).delta (Z.Y.delta Z.X)) E →
      NewtonScaleCosts V N ρ r' →
      NormalBlockBound (newtonIncrementBlock ((slowExactIncrement F G-H)-(slowExactIncrement F' G'-H')))
        ((2*K*(1+K^2)^2*d*E+4*(1+K^2)*(1+5*K^2)*F₀*d^2)+
          ((1+K^2)^2*(C*M*D+C*M^2*B)+16*K*(1+K^2)*F₀*(N*ρ^2))) := by
  obtain ⟨C,hC,hRaw⟩ := mixed_ambient_scale_columns_of_seed_balls
    (α:=α) (β:=β) (μ:=μ) (ν:=ν) (μ':=μ') (ν':=ν') ha hs A hBall
  refine ⟨C,hC,?_⟩
  intro I J W Z F G F' G' H H' IRead JRead U V hf hg hi hj hu hv M B D K F₀ d E N ρ r' hM hB hD hK hN
    hX hY hInc hInc' hBase hDelta hW hZ hF hG hd hd' hE hCost
  have hRawDiff := hRaw IRead JRead U V hi hj hu hv hM hB hD hX hY hInc hInc' hBase hDelta
  have hOld := V.ambientColumnError_size_of_cost JRead hN hCost
  have h := mixed_normal_prediction_error W Z hK hW hZ hF hG hd hd' hE hOld hRawDiff
  rw [hf.normalPredictionError_eq,hg.normalPredictionError_eq,← newtonIncrementBlock_sub] at h
  exact h

/-- The mixed bound for an actual frame increment follows from
the mixed predicted columns and their mixed ambient Taylor error.
In particular it does not require comparing two full raw frames
without the small-increment factor. -/
theorem actual_frame_increment_mixed_of_prediction {s α β D E : ℝ}
    (W : NewtonScaleData s α) (Z : NewtonScaleData s β)
    (hP : MovingFrameBound (W.H.delta Z.H) D)
    (hE : MovingFrameBound (W.ambientColumnError.delta Z.ambientColumnError) E) :
    MovingFrameBound ((W.Y.delta W.X).delta (Z.Y.delta Z.X)) (D+E) := by
  have hb (a b p q : StripFunction s) (hp : ‖p-q‖ ≤ D)
      (he : ‖(a-p)-(b-q)‖ ≤ E) : ‖a-b‖ ≤ D+E := by
    rw [show a-b=(p-q)+((a-p)-(b-q)) by abel]
    exact (norm_add_le _ _).trans (add_le_add hp he)
  exact ⟨⟨hb _ _ _ _ hP.tangent.1 hE.tangent.1, hb _ _ _ _ hP.tangent.2.1 hE.tangent.2.1,
      hb _ _ _ _ hP.tangent.2.2 hE.tangent.2.2⟩,
    ⟨hb _ _ _ _ hP.fast.1 hE.fast.1, hb _ _ _ _ hP.fast.2.1 hE.fast.2.1,
      hb _ _ _ _ hP.fast.2.2 hE.fast.2.2⟩,
    ⟨hb _ _ _ _ hP.slow.1 hE.slow.1, hb _ _ _ _ hP.slow.2.1 hE.slow.2.1,
      hb _ _ _ _ hP.slow.2.2 hE.slow.2.2⟩⟩

/-- Recover the mixed difference of the two actual normal increments
used by the slow solve from the linear comparison and the prediction
error. The four coefficients are those read from the solved data. -/
theorem actual_normal_increment_mixed_of_prediction {s α β D E : ℝ}
    {W : NewtonScaleData s α} {Z : NewtonScaleData s β}
    {F G : NewtonSlowOperatorFrame s α} {F' G' : NewtonSlowOperatorFrame s β}
    {H K : NewtonBlockIncrement s}
    (hW : NewtonScaleFrameReads W F G H) (hZ : NewtonScaleFrameReads Z F' G' K)
    (hP : NormalBlockBound (newtonIncrementBlock (H-K)) D)
    (hE : NormalBlockBound (W.normalPredictionError.delta Z.normalPredictionError) E) :
    NormalBlockBound (newtonIncrementBlock (slowExactIncrement F G-slowExactIncrement F' G')) (D+E) := by
  rw [hW.normalPredictionError_eq,hZ.normalPredictionError_eq] at hE
  let a := slowExactIncrement F G
  let b := slowExactIncrement F' G'
  have hb (u v p q : StripFunction s) (hp : ‖p-q‖ ≤ D)
      (he : ‖(u-p)-(v-q)‖ ≤ E) : ‖u-v‖ ≤ D+E := by
    rw [show u-v=(p-q)+((u-p)-(v-q)) by abel]
    exact (norm_add_le _ _).trans (add_le_add hp he)
  change NormalBlockBound (newtonIncrementBlock (a-b)) _
  exact ⟨hb _ _ _ _ hP.lam hE.lam,hb _ _ _ _ hP.b hE.b,
    hb _ _ _ _ hP.c hE.c,hb _ _ _ _ hP.a hE.a⟩

#print axioms NewtonScaleAmbientReads.ambientColumnError_size_of_cost
#print axioms mixed_actual_normal_prediction_of_seed_balls
#print axioms actual_frame_increment_mixed_of_prediction
#print axioms actual_normal_increment_mixed_of_prediction

end
end CoupledNewtonData
end BasinCrisis
