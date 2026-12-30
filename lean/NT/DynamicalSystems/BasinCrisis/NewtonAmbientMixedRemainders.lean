import NT.DynamicalSystems.BasinCrisis.NewtonMixedTaylor
import NT.DynamicalSystems.BasinCrisis.NewtonHessianOperatorBounds

namespace BasinCrisis

open Metric Set

noncomputable section

/-- The mixed Taylor bound for the literal ambient map. The existing
25-entry comparison provides the full Hessian variation on the common
seed ball. -/
theorem NewtonDeckAmbient.mixed_taylor_on_ball (A : NewtonDeckAmbient)
    {c x y w v : NewtonParameterizedState} {r M B N : ℝ}
    (hBall : closedBall c r ⊆ A.tube) (hB : 0 ≤ B) (hN : 0 ≤ N)
    (hx : x ∈ closedBall c (r-M)) (hy : y ∈ closedBall c (r-M))
    (hw : ‖w‖ ≤ M) (hv : ‖v‖ ≤ M)
    (hHB : ∀ z ∈ closedBall c r, ‖A.second z‖ ≤ B)
    (hEntries : ∀ z ∈ closedBall c r, ∀ i j,
      ‖fderiv ℂ (A.hessianEntry (newtonAmbientBasis i) (newtonAmbientBasis j)) z‖ ≤ N) :
    ‖newtonTaylorRemainder A.G A.first x w-newtonTaylorRemainder A.G A.first y v‖ ≤
      B*M*‖w-v‖+25*N*‖v‖^2*‖x-y‖ :=
  newton_mixed_taylor_bound hB (by positivity) hx hy hw hv
    (fun z hz => (A.analytic z (hBall hz)).differentiableAt.hasFDerivAt)
    (fun z hz => (A.first_analytic z (hBall hz)).differentiableAt.hasFDerivAt) hHB
    (fun _ hz _ hz' => A.hessian_variation_on_ball hBall hN hEntries hz' hz)

set_option synthInstance.maxHeartbeats 150000 in
set_option maxHeartbeats 2600000 in
/-- The same comparison applies to a literal predicted normal column,
using the second derivative of the projected first derivative. The
higher jet is taken after evaluation on the fixed ambient direction. -/
theorem NewtonDeckAmbient.mixed_first_column_taylor_on_ball (A : NewtonDeckAmbient)
    {c x y w v d : NewtonParameterizedState} {r M B L : ℝ}
    (D₃ : NewtonParameterizedState → NewtonParameterizedState →L[ℂ]
      NewtonParameterizedState →L[ℂ] NewtonFrameVec)
    (hBall : closedBall c r ⊆ A.tube) (hB : 0 ≤ B) (hL : 0 ≤ L)
    (hx : x ∈ closedBall c (r-M)) (hy : y ∈ closedBall c (r-M))
    (hw : ‖w‖ ≤ M) (hv : ‖v‖ ≤ M)
    (hD₃ : ∀ z ∈ closedBall c r, HasFDerivAt (fun a => (A.second a).flip d) (D₃ z) z)
    (hBound : ∀ z ∈ closedBall c r, ‖D₃ z‖ ≤ B)
    (hLip : ∀ z ∈ closedBall c r, ∀ z' ∈ closedBall c r, ‖D₃ z-D₃ z'‖ ≤ L*‖z-z'‖) :
    ‖(A.first (x+w) d-A.first x d-A.second x w d)-
      (A.first (y+v) d-A.first y d-A.second y v d)‖ ≤ B*M*‖w-v‖+L*‖v‖^2*‖x-y‖ := by
  let F := fun a : NewtonParameterizedState => A.first a d
  let D := fun a : NewtonParameterizedState => (A.second a).flip d
  have hD (z : NewtonParameterizedState) (hz : z ∈ closedBall c r) :
      HasFDerivAt F (D z) z := by
    have h := (A.first_analytic z (hBall hz)).differentiableAt.hasFDerivAt
    change HasFDerivAt A.first (A.second z) z at h
    have he := h.clm_apply (hasFDerivAt_const d z)
    rw [ContinuousLinearMap.comp_zero,zero_add] at he
    exact he
  have he := newton_mixed_taylor_bound (F:=F) (D:=D) (H:=D₃) hB hL hx hy hw hv
    hD hD₃ hBound hLip
  exact he

#print axioms NewtonDeckAmbient.mixed_taylor_on_ball
#print axioms NewtonDeckAmbient.mixed_first_column_taylor_on_ball

end
end BasinCrisis
