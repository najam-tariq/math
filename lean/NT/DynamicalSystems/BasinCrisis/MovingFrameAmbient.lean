import NT.DynamicalSystems.BasinCrisis.MovingFrameScale
import NT.DynamicalSystems.BasinCrisis.NewtonAmbientTaylor
import NT.DynamicalSystems.BasinCrisis.NewtonCauchy

namespace BasinCrisis

open Metric Set

noncomputable section

def ambientFastDirection : NewtonParameterizedState := (newtonFastUnit,0,0)
def ambientSlowDirection : NewtonParameterizedState := (newtonSlowUnit,0,0)

private theorem norm_ambientFastDirection : ‖ambientFastDirection‖ = 1 := by
  norm_num [ambientFastDirection, newtonFastUnit, Prod.norm_def]
private theorem norm_ambientSlowDirection : ‖ambientSlowDirection‖ = 1 := by
  norm_num [ambientSlowDirection, newtonSlowUnit, Prod.norm_def]

/-- Both normal columns use the same ambient derivative, with the
physical parameters held fixed in the two input unit directions. -/
def ambientMovingFrameColumns (D : NewtonParameterizedState →L[ℂ] NewtonFrameVec)
    (t : NewtonFrameVec) : MovingFrameColumns ℂ :=
  ⟨t, D ambientFastDirection, D ambientSlowDirection⟩

theorem ambientMovingFrame_read (D : NewtonParameterizedState →L[ℂ] NewtonFrameVec)
    (t : NewtonFrameVec) (ht : t.1 ≠ 0) :
    framedNormalBlock t.1⁻¹ (ambientMovingFrameColumns D t) =
      newtonNormalBlock (newtonStatePartial D).toLinearMap t ht :=
  framedNormalBlock_actual (newtonStatePartial D).toLinearMap t ht

private theorem movingTripleBound_of_norm {v : NewtonFrameVec} {d : ℝ} (h : ‖v‖ ≤ d) :
    movingTripleBound v d := by
  rw [Prod.norm_def, Prod.norm_def, max_le_iff, max_le_iff] at h
  exact h

/-- The tangent increment is exactly linear in the embedding
increment. Its bound on a narrower strip is the Cauchy derivative
bound at the shifted point. -/
theorem newton_shifted_tangent_increment {R s B : ℝ} (hSR : s < R)
    {K W : ℂ → NewtonFrameVec} {z : ℂ} {α : ℝ} (hz : |z.im| ≤ s)
    (hK : HasDerivAt K (deriv K (z+(α:ℂ))) (z+(α:ℂ)))
    (hW : DifferentiableOn ℂ W (fourierStrip R))
    (hB : ∀ w ∈ fourierStrip R, ‖W w‖ ≤ B) :
    deriv (fun w => K w + W w) (z+(α:ℂ)) - deriv K (z+(α:ℂ)) = deriv W (z+(α:ℂ)) ∧
      ‖deriv W (z+(α:ℂ))‖ ≤ B / ((R-s)/2) := by
  have hz' : |(z+(α:ℂ)).im| ≤ s := by simpa using hz
  have hmem : z+(α:ℂ) ∈ fourierStrip R := hz'.trans_lt hSR
  have hw := (hW.differentiableAt ((isOpen_fourierStrip R).mem_nhds hmem)).hasDerivAt
  refine ⟨?_, newton_strip_derivative_bound hSR hW hB hz'⟩
  rw [show deriv (fun w => K w + W w) (z+(α:ℂ)) = deriv K (z+(α:ℂ)) + deriv W (z+(α:ℂ)) from
    (hK.add hw).deriv, add_sub_cancel_left]

/-- The derivative of the ambient derivative predicts the two normal
columns. One operator Taylor error bounds the errors for both unit
columns, with the tangent increment allowed its own (exact) bound. -/
theorem moving_frame_ambient_column_bounds
    {D : NewtonParameterizedState → NewtonParameterizedState →L[ℂ] NewtonFrameVec}
    {J : NewtonParameterizedState →
      NewtonParameterizedState →L[ℂ] (NewtonParameterizedState →L[ℂ] NewtonFrameVec)}
    {x w : NewtonParameterizedState} {t t' : NewtonFrameVec} {r L C a : ℝ}
    (hL : 0 ≤ L) (hw : ‖w‖ ≤ r)
    (hJ : ∀ y ∈ closedBall x r, HasFDerivAt D (J y) y)
    (hLip : ∀ y ∈ closedBall x r, ‖J y - J x‖ ≤ L * ‖y-x‖)
    (hC : ‖J x‖ ≤ C) (ht : ‖t'-t‖ ≤ a) :
    let X := ambientMovingFrameColumns (D x) t
    let Y := ambientMovingFrameColumns (D (x+w)) t'
    let H := ambientMovingFrameColumns (J x w) (t'-t)
    MovingFrameBound (Y.delta X) (max a (C*‖w‖ + L*‖w‖^2)) ∧
      MovingFrameBound ((Y.delta X).delta H) (L*‖w‖^2) := by
  let X := ambientMovingFrameColumns (D x) t
  let Y := ambientMovingFrameColumns (D (x+w)) t'
  let H := ambientMovingFrameColumns (J x w) (t'-t)
  let R := D (x+w) - D x - J x w
  have hR : ‖R‖ ≤ L*‖w‖^2 := newton_ambient_taylor_bound hL hw hJ hLip
  have hV : ‖J x w‖ ≤ C*‖w‖ :=
    ((J x).le_opNorm w).trans (mul_le_mul_of_nonneg_right hC (norm_nonneg _))
  have hE : ‖D (x+w) - D x‖ ≤ C*‖w‖ + L*‖w‖^2 := by
    have he : D (x+w)-D x = J x w + R := by dsimp only [R]; abel
    rw [he]
    exact (norm_add_le _ _).trans (add_le_add hV hR)
  have hcol (v : NewtonParameterizedState) (hv : ‖v‖ = 1) :
      ‖(D (x+w) - D x) v‖ ≤ C*‖w‖ + L*‖w‖^2 ∧ ‖R v‖ ≤ L*‖w‖^2 := by
    refine ⟨?_, ?_⟩
    · simpa only [hv, mul_one] using ((D (x+w) - D x).le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hE (norm_nonneg v))
    · simpa only [hv, mul_one] using (R.le_opNorm v).trans
        (mul_le_mul_of_nonneg_right hR (norm_nonneg v))
  have hf := hcol ambientFastDirection norm_ambientFastDirection
  have hs := hcol ambientSlowDirection norm_ambientSlowDirection
  change MovingFrameBound (Y.delta X) _ ∧ MovingFrameBound ((Y.delta X).delta H) _
  exact ⟨⟨movingTripleBound_of_norm (ht.trans (le_max_left _ _)),
      movingTripleBound_of_norm (hf.1.trans (le_max_right _ _)),
      movingTripleBound_of_norm (hs.1.trans (le_max_right _ _))⟩,
    ⟨movingTripleBound_of_norm (by
      change ‖(t'-t)-(t'-t)‖ ≤ _
      simp only [sub_self, norm_zero]
      positivity), movingTripleBound_of_norm hf.2, movingTripleBound_of_norm hs.2⟩⟩

/-- Entrywise bounded evaluations are precisely the uniform strip
bounds required by the moving-frame estimate. -/
def movingFrameEvaluation {s : ℝ} (X : MovingFrameColumns (StripFunction s))
    (z : fourierStrip s) : MovingFrameColumns ℂ :=
  ⟨(X.tangent.1 z,X.tangent.2.1 z,X.tangent.2.2 z),
    (X.fast.1 z,X.fast.2.1 z,X.fast.2.2 z),
    (X.slow.1 z,X.slow.2.1 z,X.slow.2.2 z)⟩

theorem movingFrameEvaluation_delta {s : ℝ} (X Y : MovingFrameColumns (StripFunction s))
    (z : fourierStrip s) :
    movingFrameEvaluation (Y.delta X) z =
      (movingFrameEvaluation Y z).delta (movingFrameEvaluation X z) := rfl

theorem movingFrameBound_of_evaluation {s d : ℝ} {X : MovingFrameColumns (StripFunction s)}
    (hd : 0 ≤ d) (h : ∀ z, MovingFrameBound (movingFrameEvaluation X z) d) :
    MovingFrameBound X d := by
  have hb (u : StripFunction s) (hu : ∀ z, ‖u z‖ ≤ d) : ‖u‖ ≤ d :=
    (BoundedContinuousFunction.norm_le hd).2 hu
  exact ⟨⟨hb _ (fun z => (h z).tangent.1), hb _ (fun z => (h z).tangent.2.1),
    hb _ (fun z => (h z).tangent.2.2)⟩,
    ⟨hb _ (fun z => (h z).fast.1), hb _ (fun z => (h z).fast.2.1),
    hb _ (fun z => (h z).fast.2.2)⟩,
    ⟨hb _ (fun z => (h z).slow.1), hb _ (fun z => (h z).slow.2.1),
    hb _ (fun z => (h z).slow.2.2)⟩⟩

theorem movingFrameBound_mono {A : Type*} [Norm A] {d e : ℝ} {X : MovingFrameColumns A}
    (h : MovingFrameBound X d) (hle : d ≤ e) : MovingFrameBound X e :=
  ⟨⟨h.tangent.1.trans hle, h.tangent.2.1.trans hle, h.tangent.2.2.trans hle⟩,
    ⟨h.fast.1.trans hle, h.fast.2.1.trans hle, h.fast.2.2.trans hle⟩,
    ⟨h.slow.1.trans hle, h.slow.2.1.trans hle, h.slow.2.2.trans hle⟩⟩

/-- Uniform ambient input for the scale update. On a common smaller
strip the exact frame columns move at most linearly in the correction,
and the ambient derivative predicts them with a quadratic error. -/
theorem moving_frame_strip_ambient_bounds {s ρ k C L b : ℝ}
    (hρ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) (hk : 0 ≤ k) (hC : 0 ≤ C) (hL : 0 ≤ L)
    {D : NewtonParameterizedState → NewtonParameterizedState →L[ℂ] NewtonFrameVec}
    {J : NewtonParameterizedState →
      NewtonParameterizedState →L[ℂ] (NewtonParameterizedState →L[ℂ] NewtonFrameVec)}
    (x w : fourierStrip s → NewtonParameterizedState) (t t' : fourierStrip s → NewtonFrameVec)
    (X Y H : MovingFrameColumns (StripFunction s))
    (hX : ∀ z, movingFrameEvaluation X z = ambientMovingFrameColumns (D (x z)) (t z))
    (hY : ∀ z, movingFrameEvaluation Y z = ambientMovingFrameColumns (D (x z+w z)) (t' z))
    (hH : ∀ z, movingFrameEvaluation H z = ambientMovingFrameColumns (J (x z) (w z)) (t' z-t z))
    (hw : ∀ z, ‖w z‖ ≤ ρ) (hb : ρ ≤ b) (ht : ∀ z, ‖t' z-t z‖ ≤ k*ρ)
    (hJ : ∀ z y, y ∈ closedBall (x z) b → HasFDerivAt D (J y) y)
    (hLip : ∀ z y, y ∈ closedBall (x z) b → ‖J y-J (x z)‖ ≤ L*‖y-x z‖)
    (hJnorm : ∀ z, ‖J (x z)‖ ≤ C) :
    MovingFrameBound (Y.delta X) ((k+C+L)*ρ) ∧ MovingFrameBound ((Y.delta X).delta H) (L*ρ^2) := by
  have hpoint (z : fourierStrip s) :=
    moving_frame_ambient_column_bounds hL ((hw z).trans hb) (hJ z) (hLip z) (hJnorm z) (ht z)
  have hnorm (z : fourierStrip s) :
      max (k*ρ) (C*‖w z‖+L*‖w z‖^2) ≤ (k+C+L)*ρ := by
    have hsq : ‖w z‖^2 ≤ ρ^2 := by gcongr; exact hw z
    have hsq' : ρ^2 ≤ ρ := by nlinarith [mul_le_mul_of_nonneg_right hρ₁ hρ]
    apply max_le
    · nlinarith [mul_nonneg (add_nonneg hC hL) hρ]
    · have h₁ := mul_le_mul_of_nonneg_left (hw z) hC
      have h₂ := mul_le_mul_of_nonneg_left (hsq.trans hsq') hL
      nlinarith [mul_nonneg hk hρ]
  refine ⟨movingFrameBound_of_evaluation (by positivity) ?_, movingFrameBound_of_evaluation (by positivity) ?_⟩
  · intro z
    rw [movingFrameEvaluation_delta, hX z, hY z]
    exact movingFrameBound_mono (hpoint z).1 (hnorm z)
  · intro z
    rw [movingFrameEvaluation_delta, movingFrameEvaluation_delta, hX z, hY z, hH z]
    have hs : ‖w z‖^2 ≤ ρ^2 := by gcongr; exact hw z
    exact movingFrameBound_mono (hpoint z).2 (mul_le_mul_of_nonneg_left hs hL)

#print axioms ambientMovingFrame_read
#print axioms newton_shifted_tangent_increment
#print axioms moving_frame_ambient_column_bounds
#print axioms movingFrameBound_of_evaluation
#print axioms moving_frame_strip_ambient_bounds

end
end BasinCrisis
