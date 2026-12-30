import NT.DynamicalSystems.BasinCrisis.NewtonAmbientColumnErrorMixed

namespace BasinCrisis
namespace CoupledNewtonData

open Metric Set

noncomputable section

/-- The higher jets needed for the two exact ambient normal columns.
The explicit bound may be absorbed into the same mesh constant. -/
structure NewtonProjectedScaleJets (A : NewtonDeckAmbient) (a θ r C : ℝ) : Prop where
  nonneg : 0 ≤ C
  bound : ∀ (z : fourierStrip a) (d : NewtonParameterizedState),
    (d = ambientFastDirection ∨ d = ambientSlowDirection) →
    ∀ x ∈ closedBall (newtonSeedInput θ z) r, ‖A.projectedThirdJet d x‖ ≤ C
  lip : ∀ (z : fourierStrip a) (d : NewtonParameterizedState),
    (d = ambientFastDirection ∨ d = ambientSlowDirection) →
    ∀ x ∈ closedBall (newtonSeedInput θ z) r, ∀ y ∈ closedBall (newtonSeedInput θ z) r,
      ‖A.projectedThirdJet d x-A.projectedThirdJet d y‖ ≤ C*‖x-y‖

theorem exists_projected_scale_jets (A : NewtonDeckAmbient) {a R θ r : ℝ} (ha : a < R)
    (hBall : ∀ z ∈ fourierStrip R, closedBall (newtonSeedInput θ z) r ⊆ A.tube) :
    ∃ C, NewtonProjectedScaleJets A a θ r C := by
  obtain ⟨C₁,hC₁,hF⟩ := A.uniform_projected_higher_jets ha ambientFastDirection hBall
  obtain ⟨C₂,_,hS⟩ := A.uniform_projected_higher_jets ha ambientSlowDirection hBall
  let C := 25*max C₁ C₂
  have h₁ : 25*C₁ ≤ C := mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num)
  have h₂ : 25*C₂ ≤ C := mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  refine ⟨C,(mul_nonneg (by norm_num) hC₁).trans h₁,?_,?_⟩
  · intro z d hd x hx
    rcases hd with rfl | rfl
    · exact (((hF z z.property.le).1 x hx).2).trans h₁
    · exact (((hS z z.property.le).1 x hx).2).trans h₂
  · intro z d hd x hx y hy
    rcases hd with rfl | rfl
    · exact ((hF z z.property.le).2 x hx y hy).trans (mul_le_mul_of_nonneg_right h₁ (norm_nonneg _))
    · exact ((hS z z.property.le).2 x hx y hy).trans (mul_le_mul_of_nonneg_right h₂ (norm_nonneg _))

theorem NewtonProjectedScaleJets.mono {A : NewtonDeckAmbient} {a θ r C K : ℝ}
    (J : NewtonProjectedScaleJets A a θ r C) (h : C ≤ K) : NewtonProjectedScaleJets A a θ r K :=
  ⟨J.nonneg.trans h,fun z d hd x hx => (J.bound z d hd x hx).trans h,
    fun z d hd x hx y hy => (J.lip z d hd x hx y hy).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))⟩

private theorem triple_of_max {u : NewtonFrameVec} {B : ℝ} (h : ‖u‖ ≤ B) : movingTripleBound u B := by
  simpa only [movingTripleBound,Prod.norm_def,max_le_iff] using h

private def columnTaylor (A : NewtonDeckAmbient) (d x u : NewtonParameterizedState) : NewtonFrameVec :=
  A.first (x+u) d-A.first x d-A.second x u d

private theorem projected_column_error_mixed {A : NewtonDeckAmbient} {a θ r C M : ℝ}
    (jets : NewtonProjectedScaleJets A a θ r C) (z : fourierStrip a)
    (hBall : closedBall (newtonSeedInput θ z) r ⊆ A.tube)
    {d x y u v : NewtonParameterizedState}
    (hd : d = ambientFastDirection ∨ d = ambientSlowDirection)
    (hx : x ∈ closedBall (newtonSeedInput θ z) (r-M))
    (hy : y ∈ closedBall (newtonSeedInput θ z) (r-M))
    (hu : ‖u‖ ≤ M) (hv : ‖v‖ ≤ M) :
    ‖columnTaylor A d x u-columnTaylor A d y v‖ ≤ C*M*‖u-v‖+C*‖v‖^2*‖x-y‖ :=
  A.mixed_first_column_taylor_on_ball (d:=d) (A.projectedThirdJet d) hBall jets.nonneg jets.nonneg hx hy hu hv
    (fun x hx => ((A.projectedHessian_analytic d) x (hBall hx)).differentiableAt.hasFDerivAt)
    (jets.bound z d hd) (jets.lip z d hd)

private theorem projected_column_error_absolute {A : NewtonDeckAmbient} {a θ r C M : ℝ}
    (jets : NewtonProjectedScaleJets A a θ r C) (z : fourierStrip a)
    (hBall : closedBall (newtonSeedInput θ z) r ⊆ A.tube)
    {d x u : NewtonParameterizedState}
    (hd : d = ambientFastDirection ∨ d = ambientSlowDirection)
    (hx : x ∈ closedBall (newtonSeedInput θ z) (r-M)) (hu : ‖u‖ ≤ M) :
    ‖columnTaylor A d x u‖ ≤ C*M^2 := by
  have h₀ := (norm_nonneg _).trans hu
  have hh := projected_column_error_mixed jets z hBall (x:=x) (y:=x) (u:=u) (v:=0) hd hx hx hu
    (by simpa using h₀)
  have h := (mul_le_mul_of_nonneg_left hu (mul_nonneg jets.nonneg h₀)).trans_eq
    (show C*M*M = C*M^2 by ring)
  exact (by simpa [columnTaylor] using hh : ‖columnTaylor A d x u‖ ≤ C*M*‖u‖).trans h

set_option maxHeartbeats 1200000 in
theorem NewtonScaleAmbientReads.columnError_at {s α μ ν : ℝ}
    {I : NewtonConjugacyData s α μ ν} {W : NewtonScaleData s α}
    (hI : NewtonConjugacyReads I) (U : NewtonScaleAmbientReads I W) (A : NewtonDeckAmbient)
    (hD : I.D = A.first) (hJ : U.J = A.second) (z : fourierStrip s) :
    movingFrameEvaluation W.ambientColumnError z =
      ⟨0,columnTaylor A ambientFastDirection (I.bareOld z) (I.physicalIncrement z),
        columnTaylor A ambientSlowDirection (I.bareOld z) (I.physicalIncrement z)⟩ := by
  rw [NewtonScaleData.ambientColumnError,movingFrameEvaluation_delta,movingFrameEvaluation_delta,
    U.oldColumn,U.newColumn,U.predictColumn,I.newState_eq hI,hD,hJ]
  simp [MovingFrameColumns.delta,ambientMovingFrameColumns,columnTaylor]

set_option maxHeartbeats 1500000 in
/-- Absolute and mixed Taylor errors of the saved columns, all on
the same seed balls and in the notation of the normal-block estimate. -/
theorem scale_column_errors_on_common_balls
    {s a α β μ ν μ' ν' θ r M B D C : ℝ}
    {I : NewtonConjugacyData s α μ ν} {J : NewtonConjugacyData s β μ' ν'}
    {W : NewtonScaleData s α} {Z : NewtonScaleData s β}
    (hI : NewtonConjugacyReads I) (hJ : NewtonConjugacyReads J)
    (U : NewtonScaleAmbientReads I W) (V : NewtonScaleAmbientReads J Z) (A : NewtonDeckAmbient)
    (hID : I.D = A.first) (hJD : J.D = A.first) (hUJ : U.J = A.second) (hVJ : V.J = A.second)
    (ha : s ≤ a) (jets : NewtonProjectedScaleJets A a θ r C)
    (hM : 0 ≤ M) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hBall : ∀ z : fourierStrip s, closedBall (newtonSeedInput θ z) r ⊆ A.tube)
    (hx : ∀ z : fourierStrip s, I.bareOld z ∈ closedBall (newtonSeedInput θ z) (r-M))
    (hy : ∀ z : fourierStrip s, J.bareOld z ∈ closedBall (newtonSeedInput θ z) (r-M))
    (hu : ∀ z, ‖I.physicalIncrement z‖ ≤ M) (hv : ∀ z, ‖J.physicalIncrement z‖ ≤ M)
    (hBase : ∀ z : fourierStrip s, ‖I.bareOld z-J.bareOld z‖ ≤ B)
    (hInc : ∀ z, ‖I.physicalIncrement z-J.physicalIncrement z‖ ≤ D) :
    MovingFrameBound W.ambientColumnError (C*M^2) ∧
      MovingFrameBound Z.ambientColumnError (C*M^2) ∧
      MovingFrameBound (W.ambientColumnError.delta Z.ambientColumnError) (C*M*D+C*M^2*B) := by
  let Cf := ambientFastDirection
  let Cs := ambientSlowDirection
  have hf : Cf = ambientFastDirection ∨ Cf = ambientSlowDirection := Or.inl rfl
  have hs : Cs = ambientFastDirection ∨ Cs = ambientSlowDirection := Or.inr rfl
  have hC := jets.nonneg
  have ha₀ : 0 ≤ C*M^2 := mul_nonneg hC (sq_nonneg M)
  have hb₀ : 0 ≤ C*M*D+C*M^2*B := by positivity
  refine ⟨movingFrameBound_of_evaluation ha₀ ?_,movingFrameBound_of_evaluation ha₀ ?_,movingFrameBound_of_evaluation hb₀ ?_⟩
  · intro z
    rw [U.columnError_at hI A hID hUJ]
    exact ⟨triple_of_max (by simpa using ha₀),
      triple_of_max (projected_column_error_absolute jets (stripInclusion ha z) (hBall z) hf (hx z) (hu z)),
      triple_of_max (projected_column_error_absolute jets (stripInclusion ha z) (hBall z) hs (hx z) (hu z))⟩
  · intro z
    rw [V.columnError_at hJ A hJD hVJ]
    exact ⟨triple_of_max (by simpa using ha₀),
      triple_of_max (projected_column_error_absolute jets (stripInclusion ha z) (hBall z) hf (hy z) (hv z)),
      triple_of_max (projected_column_error_absolute jets (stripInclusion ha z) (hBall z) hs (hy z) (hv z))⟩
  · intro z
    rw [movingFrameEvaluation_delta,U.columnError_at hI A hID hUJ,V.columnError_at hJ A hJD hVJ]
    have hh (d : NewtonParameterizedState) (hd : d = ambientFastDirection ∨ d = ambientSlowDirection) :=
      projected_column_error_mixed jets (stripInclusion ha z) (hBall z) hd (hx z) (hy z) (hu z) (hv z)
    have hsq : ‖J.physicalIncrement z‖^2 ≤ M^2 := pow_le_pow_left₀ (norm_nonneg _) (hv z) 2
    have hc := add_le_add (mul_le_mul_of_nonneg_left (hInc z) (mul_nonneg hC hM))
      (mul_le_mul (mul_le_mul_of_nonneg_left hsq hC) (hBase z) (norm_nonneg _) ha₀)
    exact ⟨triple_of_max (by simpa [MovingFrameColumns.delta] using hb₀),triple_of_max ((hh Cf hf).trans hc),triple_of_max ((hh Cs hs).trans hc)⟩

#print axioms exists_projected_scale_jets
#print axioms scale_column_errors_on_common_balls

end
end CoupledNewtonData
end BasinCrisis
