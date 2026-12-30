import NT.DynamicalSystems.BasinCrisis.NewtonSeedHessianNeighborhood

namespace BasinCrisis

open Set Metric BigOperators
open scoped Topology
noncomputable section

/-- Coordinate basis of the lift, including the two parameters. -/
def newtonAmbientBasis : Fin 5 → NewtonParameterizedState :=
  ![((newtonTangentUnit,0,0):NewtonParameterizedState),ambientFastDirection,
    ambientSlowDirection,((0,1,0):NewtonParameterizedState),((0,0,1):NewtonParameterizedState)]

def newtonAmbientCoord (u : NewtonParameterizedState) : Fin 5 → ℂ :=
  ![u.1.1,u.1.2.1,u.1.2.2,u.2.1,u.2.2]

theorem newtonAmbientBasis_norm (i : Fin 5) : ‖newtonAmbientBasis i‖ = 1 := by
  fin_cases i <;>
    norm_num [newtonAmbientBasis,ambientFastDirection,ambientSlowDirection,newtonTangentUnit,
      newtonFastUnit,newtonSlowUnit,Prod.norm_def]

private theorem newtonAmbientCoord_le (u : NewtonParameterizedState) (i : Fin 5) :
    ‖newtonAmbientCoord u i‖ ≤ ‖u‖ := by
  fin_cases i
  · exact (le_max_left _ _).trans (le_max_left _ _)
  · exact (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)

theorem newtonAmbientBasis_expansion (u : NewtonParameterizedState) :
    (∑ i : Fin 5, newtonAmbientCoord u i • newtonAmbientBasis i) = u := by
  rcases u with ⟨⟨θ,x,z⟩,μ,ν⟩
  simp [Fin.sum_univ_succ,newtonAmbientBasis,newtonAmbientCoord,ambientFastDirection,
    ambientSlowDirection,newtonTangentUnit,newtonFastUnit,newtonSlowUnit,Prod.smul_mk,
    Prod.mk_add_mk,smul_eq_mul]

/-- A bound on the five actual coordinate columns controls the
operator norm on the max-norm ambient space. -/
theorem newtonAmbient_opNorm_basis {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (D : NewtonParameterizedState →L[ℂ] E) {C : ℝ} (hC : 0 ≤ C)
    (hD : ∀ i, ‖D (newtonAmbientBasis i)‖ ≤ C) : ‖D‖ ≤ 5*C := by
  apply D.opNorm_le_bound (by positivity)
  intro u
  have e := congrArg D (newtonAmbientBasis_expansion u)
  rw [map_sum] at e
  rw [← e]
  calc
    _ ≤ ∑ i : Fin 5, ‖D (newtonAmbientCoord u i • newtonAmbientBasis i)‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 5, ‖u‖*C := Finset.sum_le_sum (fun i _ => by
      rw [map_smul]
      exact (norm_smul_le _ _).trans
        (mul_le_mul (newtonAmbientCoord_le u i) (hD i) (norm_nonneg _) (norm_nonneg u)))
    _ = 5*C*‖u‖ := by simp; ring

/-- Control the full Hessian norm from evaluations on the finite
ambient basis. This uses the existing twice-curried operator norm. -/
theorem newtonAmbient_hessian_opNorm_basis
    (D : NewtonParameterizedState →L[ℂ] NewtonParameterizedState →L[ℂ] NewtonFrameVec)
    {C : ℝ} (hC : 0 ≤ C) (hD : ∀ i j, ‖D (newtonAmbientBasis i) (newtonAmbientBasis j)‖ ≤ C) :
    ‖D‖ ≤ 25*C := by
  have h := newtonAmbient_opNorm_basis D (show 0 ≤ 5*C by positivity)
    (fun i => newtonAmbient_opNorm_basis (D (newtonAmbientBasis i)) hC (hD i))
  exact h.trans_eq (by ring)

/-- Evaluating a Hessian in two fixed directions gives an analytic
vector-valued map, so we can bound its derivative without introducing
a three-times-curried operator norm. -/
def NewtonDeckAmbient.hessianEntry (A : NewtonDeckAmbient) (u v : NewtonParameterizedState)
    (x : NewtonParameterizedState) : NewtonFrameVec :=
  A.second x u v

theorem NewtonDeckAmbient.hessianEntry_analytic (A : NewtonDeckAmbient)
    (u v : NewtonParameterizedState) : AnalyticOnNhd ℂ (A.hessianEntry u v) A.tube := by
  let E₁ := ContinuousLinearMap.apply ℂ (NewtonParameterizedState →L[ℂ] NewtonFrameVec) u
  let E₂ := ContinuousLinearMap.apply ℂ NewtonFrameVec v
  intro x hx
  exact ((E₂.comp E₁).analyticAt (A.second x)).comp (A.second_analytic x hx)

theorem NewtonDeckAmbient.hessianEntry_fderiv_deck (A : NewtonDeckAmbient)
    (u v : NewtonParameterizedState) {x : NewtonParameterizedState} (hx : x ∈ A.tube) :
    fderiv ℂ (A.hessianEntry u v) (x+newtonAmbientDeck) =
      fderiv ℂ (A.hessianEntry u v) x := by
  let f := A.hessianEntry u v
  have hd := (A.hessianEntry_analytic u v x hx).differentiableAt.hasFDerivAt
  have hd' := (A.hessianEntry_analytic u v _ (A.deckTube hx)).differentiableAt.hasFDerivAt
  have ht : HasFDerivAt (fun y : NewtonParameterizedState => y+newtonAmbientDeck)
      (ContinuousLinearMap.id ℂ NewtonParameterizedState) x := by
    simpa only [id_eq] using (hasFDerivAt_id x).add_const newtonAmbientDeck
  have hf : HasFDerivAt (fun y => f (y+newtonAmbientDeck)) (fderiv ℂ f (x+newtonAmbientDeck)) x := by
    simpa only [Function.comp_def,ContinuousLinearMap.comp_id] using hd'.comp x ht
  have he : (fun y => f (y+newtonAmbientDeck)) =ᶠ[𝓝 x] f := by
    filter_upwards [A.openTube.mem_nhds hx] with y hy
    exact congrArg (fun D : NewtonParameterizedState →L[ℂ] NewtonParameterizedState →L[ℂ] NewtonFrameVec =>
      D u v) (A.second_deck hy)
  exact (hf.congr_of_eventuallyEq he.symm).unique hd

/-- Uniform bounds for the derivatives of the 25 ordinary
vector-valued entries give a Lipschitz bound for the full Hessian. -/
theorem NewtonDeckAmbient.hessian_variation_on_ball (A : NewtonDeckAmbient)
    {x y z : NewtonParameterizedState} {r N : ℝ}
    (hBall : closedBall x r ⊆ A.tube) (hN : 0 ≤ N)
    (hDer : ∀ w ∈ closedBall x r, ∀ i j,
      ‖fderiv ℂ (A.hessianEntry (newtonAmbientBasis i) (newtonAmbientBasis j)) w‖ ≤ N)
    (hy : y ∈ closedBall x r) (hz : z ∈ closedBall x r) :
    ‖A.second z-A.second y‖ ≤ (25*N)*‖z-y‖ := by
  have hD : ∀ i j, ‖(A.second z-A.second y) (newtonAmbientBasis i) (newtonAmbientBasis j)‖ ≤ N*‖z-y‖ := by
    intro i j
    let u := newtonAmbientBasis i
    let v := newtonAmbientBasis j
    have hDiff : DifferentiableOn ℂ (A.hessianEntry u v) A.tube :=
      (A.hessianEntry_analytic u v).differentiableOn
    exact Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun w hw => (hDiff.differentiableAt (A.openTube.mem_nhds (hBall hw))).hasFDerivAt.hasFDerivWithinAt)
      (fun w hw => hDer w hw i j) (convex_closedBall x r) hy hz
  exact (newtonAmbient_hessian_opNorm_basis _ (mul_nonneg hN (norm_nonneg _)) hD).trans_eq (by ring)

#print axioms newtonAmbientBasis_expansion
#print axioms newtonAmbient_hessian_opNorm_basis
#print axioms NewtonDeckAmbient.hessianEntry_fderiv_deck
#print axioms NewtonDeckAmbient.hessian_variation_on_ball

end
end BasinCrisis
