import NT.DynamicalSystems.BasinCrisis.NewtonSeedTubeNeighborhood
import NT.DynamicalSystems.BasinCrisis.NewtonLiteralDeckAmbient

namespace BasinCrisis

open Set Metric
noncomputable section

/-- The two vertical reference responses are entries of the actual
ambient Hessian, obtained by differentiating the actual first jet along
the vertical axis through the literal seed. -/
theorem literalReferenceHessian_vertical (L δ ε η α : ℝ) (θ : ℂ)
    (U : Set NewtonParameterizedState) (ho : IsOpen U)
    (hD : MapsTo (fun x => x+newtonAmbientDeck) U U)
    (hx : newtonSeedInput α θ ∈ U) :
    let A := literalReferenceDeckAmbient L δ ε η U ho hD
    A.second (newtonSeedInput α θ) ambientSlowDirection ambientFastDirection = 0 ∧
    A.second (newtonSeedInput α θ) ambientSlowDirection ambientSlowDirection = (0,0,-(2*(ε:ℂ))) := by
  let A := literalReferenceDeckAmbient L δ ε η U ho hD
  let u : ℂ → NewtonParameterizedState := fun z => ((θ,0,z),0,(α:ℂ))
  have hu : HasDerivAt u ambientSlowDirection 0 := by
    exact (((hasDerivAt_const (0:ℂ) θ).prodMk
      ((hasDerivAt_const (0:ℂ) (0:ℂ)).prodMk (hasDerivAt_id (0:ℂ)))).prodMk
        ((hasDerivAt_const (0:ℂ) (0:ℂ)).prodMk (hasDerivAt_const (0:ℂ) (α:ℂ))))
  have hJ (z : ℂ) : A.first (u z) = complexReferenceAxisJet L δ ε θ z :=
    (complexLiteralReference_axis_deriv L δ ε η θ z 0 α).fderiv
  have hd : HasFDerivAt A.first (A.second (u 0)) (u 0) :=
    (A.first_analytic (u 0) hx).differentiableAt.hasFDerivAt
  have hcol (w : NewtonParameterizedState) :
      HasDerivAt (fun z => complexReferenceAxisJet L δ ε θ z w)
        (A.second (u 0) ambientSlowDirection w) 0 := by
    let E := ContinuousLinearMap.apply ℂ NewtonFrameVec w
    have he := (E.hasFDerivAt.comp (u 0) hd).comp_hasDerivAt (0:ℂ) hu
    change HasDerivAt (fun z => A.first (u z) w) (A.second (u 0) ambientSlowDirection w) 0 at he
    simpa only [hJ] using he
  exact ⟨(hcol ambientFastDirection).unique (complexReference_vertical_fast L δ ε θ),
    (hcol ambientSlowDirection).unique (complexReference_vertical_slow L δ ε θ)⟩

/-- The Hessian column along the pure slow state direction. -/
def NewtonDeckAmbient.verticalColumn (A : NewtonDeckAmbient) (w : NewtonParameterizedState)
    (x : NewtonParameterizedState) : NewtonFrameVec :=
  A.second x ambientSlowDirection w

/-- Bounded variation of the only two needed projected Hessian
columns can be proved with their derivatives as vector-valued maps. -/
theorem NewtonDeckAmbient.verticalColumn_variation_on_ball (A : NewtonDeckAmbient)
    (w : NewtonParameterizedState) {x y z : NewtonParameterizedState} {r M : ℝ}
    (hball : closedBall x r ⊆ A.tube)
    (hM : ∀ u ∈ closedBall x r, ‖fderiv ℂ (A.verticalColumn w) u‖ ≤ M)
    (hy : y ∈ closedBall x r) (hz : z ∈ closedBall x r) :
    ‖A.verticalColumn w z - A.verticalColumn w y‖ ≤ M*‖z-y‖ := by
  have hd : DifferentiableOn ℂ (A.verticalColumn w) A.tube :=
    (A.second_analytic.differentiableOn.clm_apply (differentiableOn_const ambientSlowDirection)).clm_apply
      (differentiableOn_const w)
  exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun u hu => (hd.differentiableAt (A.openTube.mem_nhds (hball hu))).hasFDerivAt.hasFDerivWithinAt)
    hM (convex_closedBall x r) hy hz

/-- Hessian data required for the third pivot. Only the two seed
entries along the literal vertical direction need comparison. -/
structure NewtonSeedHessianBounds (A : NewtonDeckAmbient)
    (W α L δ ε r M σ N σ₂ : ℝ) : Prop where
  base : NewtonSeedTubeBounds A W α L δ ε r M σ
  third_nonneg : 0 ≤ N
  seed_error_nonneg : 0 ≤ σ₂
  third : ∀ z ∈ fourierStrip W, ∀ u ∈ closedBall (newtonSeedInput α z) r,
    ∀ w, (w = ambientFastDirection ∨ w = ambientSlowDirection) → ‖fderiv ℂ (A.verticalColumn w) u‖ ≤ N
  fast : ∀ z ∈ fourierStrip W,
    ‖A.second (newtonSeedInput α z) ambientSlowDirection ambientFastDirection‖ ≤ σ₂
  slow : ∀ z ∈ fourierStrip W,
    ‖A.second (newtonSeedInput α z) ambientSlowDirection ambientSlowDirection -
      (0,0,-(2*(ε:ℂ)))‖ ≤ σ₂

private theorem normalDir_norm :
    ‖ambientFastDirection‖ = 1 ∧ ‖ambientSlowDirection‖ = 1 := by
  norm_num [ambientFastDirection,ambientSlowDirection,newtonFastUnit,newtonSlowUnit,Prod.norm_def]

namespace NewtonSeedHessianBounds

variable {A : NewtonDeckAmbient} {W α L δ ε r M σ N σ₂ d : ℝ}

theorem of_reference_comparison (B : NewtonSeedTubeBounds A W α L δ ε r M σ)
    (hN : 0 ≤ N) (hσ₂ : 0 ≤ σ₂)
    (hthird : ∀ z ∈ fourierStrip W, ∀ u ∈ closedBall (newtonSeedInput α z) r,
      ∀ w, (w = ambientFastDirection ∨ w = ambientSlowDirection) → ‖fderiv ℂ (A.verticalColumn w) u‖ ≤ N)
    (η : ℝ)
    (hclose : ∀ z ∈ fourierStrip W, ‖A.second (newtonSeedInput α z) -
      fderiv ℂ (fderiv ℂ (complexLiteralReference L δ ε η)) (newtonSeedInput α z)‖ ≤ σ₂) :
    NewtonSeedHessianBounds A W α L δ ε r M σ N σ₂ := by
  let V := literalReferenceDeckAmbient L δ ε η (univ:Set NewtonParameterizedState) isOpen_univ
    (mapsTo_univ _ _)
  have hentry (z : ℂ) (hz : z ∈ fourierStrip W) (w : NewtonParameterizedState) (hw : ‖w‖=1) :
      ‖A.second (newtonSeedInput α z) ambientSlowDirection w -
        V.second (newtonSeedInput α z) ambientSlowDirection w‖ ≤ σ₂ := by
    let D := A.second (newtonSeedInput α z) - V.second (newtonSeedInput α z)
    have h := (D ambientSlowDirection).le_opNorm w
    rw [hw,mul_one] at h
    have hn := D.le_opNorm ambientSlowDirection
    rw [normalDir_norm.2,mul_one] at hn
    exact h.trans (hn.trans (hclose z hz))
  refine ⟨B,hN,hσ₂,hthird,?_,?_⟩
  · intro z hz
    have h := hentry z hz ambientFastDirection normalDir_norm.1
    rw [(literalReferenceHessian_vertical L δ ε η α z _ _ _ (mem_univ _)).1,sub_zero] at h
    exact h
  · intro z hz
    have h := hentry z hz ambientSlowDirection normalDir_norm.2
    rw [(literalReferenceHessian_vertical L δ ε η α z _ _ _ (mem_univ _)).2] at h
    exact h

theorem vertical_near (B : NewtonSeedHessianBounds A W α L δ ε r M σ N σ₂)
    {z : ℂ} (hz : z ∈ fourierStrip W) {y : NewtonParameterizedState}
    (hy : dist y (newtonSeedInput α z) ≤ d) (hd : d ≤ r) :
    ‖A.second y ambientSlowDirection ambientFastDirection‖ ≤ σ₂+N*d ∧
    ‖A.second y ambientSlowDirection ambientSlowDirection - (0,0,-(2*(ε:ℂ)))‖ ≤ σ₂+N*d := by
  have hentry (w : NewtonParameterizedState) (hw : w = ambientFastDirection ∨ w = ambientSlowDirection) :
      ‖A.second y ambientSlowDirection w -
        A.second (newtonSeedInput α z) ambientSlowDirection w‖ ≤ N*d := by
    have hv := A.verticalColumn_variation_on_ball w (B.base.tube z hz)
      (fun u hu => B.third z hz u hu w hw)
      (mem_closedBall_self B.base.radius) (hy.trans hd)
    rw [dist_eq_norm] at hy
    exact hv.trans (mul_le_mul_of_nonneg_left hy B.third_nonneg)
  constructor
  · have htri := norm_add_le (A.second y ambientSlowDirection ambientFastDirection -
      A.second (newtonSeedInput α z) ambientSlowDirection ambientFastDirection)
      (A.second (newtonSeedInput α z) ambientSlowDirection ambientFastDirection)
    rw [sub_add_cancel] at htri
    exact htri.trans ((add_le_add (hentry _ (Or.inl rfl)) (B.fast z hz)).trans_eq (add_comm _ _))
  · have htri := norm_add_le (A.second y ambientSlowDirection ambientSlowDirection -
      A.second (newtonSeedInput α z) ambientSlowDirection ambientSlowDirection)
      (A.second (newtonSeedInput α z) ambientSlowDirection ambientSlowDirection - (0,0,-(2*(ε:ℂ))))
    rw [sub_add_sub_cancel] at htri
    exact htri.trans ((add_le_add (hentry _ (Or.inr rfl)) (B.slow z hz)).trans_eq (add_comm _ _))

end NewtonSeedHessianBounds

#print axioms literalReferenceHessian_vertical
#print axioms NewtonDeckAmbient.verticalColumn_variation_on_ball
#print axioms NewtonSeedHessianBounds.of_reference_comparison
#print axioms NewtonSeedHessianBounds.vertical_near

end
end BasinCrisis
