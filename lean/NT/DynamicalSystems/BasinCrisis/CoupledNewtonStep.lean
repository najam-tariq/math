import NT.DynamicalSystems.BasinCrisis.CoupledNewtonResidual
import NT.DynamicalSystems.BasinCrisis.SlowLogResponse
import NT.DynamicalSystems.BasinCrisis.NewtonCauchy

namespace BasinCrisis

noncomputable section

/-- The retained operator, in tangent, fast, slow order. The literal
phase and normal cross terms come from the shifted old frame. -/
def newtonRetainedFrameOp (A : NewtonFrameVec →ₗ[ℂ] NewtonFrameVec)
    (t' : NewtonFrameVec) (ht' : t'.1 ≠ 0) (P P' h h' : ℂ) (ξ : NewtonFrameVec) :
    NewtonFrameVec :=
  let f := (newtonBaseFrame t' ht').symm (A newtonFastUnit)
  let s := (newtonBaseFrame t' ht').symm (A newtonSlowUnit)
  (ξ.1 + f.1 * ξ.2.1 + Complex.exp h * (P * f.1 + s.1) * ξ.2.2,
    (f.2.1 - P' * f.2.2) * ξ.2.1, Complex.exp (-h') * f.2.2 * ξ.2.1 + ξ.2.2)

def newtonFrameSlowMultiplier (A : NewtonFrameVec →ₗ[ℂ] NewtonFrameVec)
    (t' : NewtonFrameVec) (ht' : t'.1 ≠ 0) (P : ℂ) : ℂ :=
  let N := newtonNormalBlock A t' ht'
  N.a + N.c * P

theorem newton_frame_step_exact {A : NewtonFrameVec →ₗ[ℂ] NewtonFrameVec}
    {t t' : NewtonFrameVec} (ht : t.1 ≠ 0) (ht' : t'.1 ≠ 0)
    {P P' h h' : ℂ}
    (hP : let N := newtonNormalBlock A t' ht'
      N.lam * P + N.b = P' * (N.a + N.c * P))
    (hn : newtonFrameSlowMultiplier A t' ht' P ≠ 0)
    (ξ : NewtonFrameVec) :
    let M := newtonCoupledFrame t ht P h
    let M' := newtonCoupledFrame t' ht' P' h'
    let d := Complex.log (newtonFrameSlowMultiplier A t' ht' P) + h - h'
    M'.symm (A (M ξ)) = newtonRetainedFrameOp A t' ht' P P' h h' ξ +
      ξ.1 • M'.symm (A t - t') + (0,0,(Complex.exp d - 1)*ξ.2.2) := by
  dsimp only
  rw [newton_slow_exp_defect hn]
  exact newtonCoupledFrame_exact ht ht' hP ξ

/-- One actual conjugacy Newton step. The phase derivative is taken
from the unnormalized defect on the wider analytic strip. The Taylor
error of the ambient map and parameter change remains explicit. -/
theorem newton_actual_conjugacy_step {s R B C : ℝ} (hSR : s < R) (hC : 0 ≤ C)
    {K : ℂ → NewtonFrameVec} {F Fnew : NewtonFrameVec → NewtonFrameVec} {α : ℝ} {z : ℂ}
    {A : NewtonFrameVec →L[ℂ] NewtonFrameVec} {t t' : NewtonFrameVec}
    (hz : |z.im| ≤ s) (hF : HasFDerivAt F A (K z))
    (hK : HasDerivAt K t z) (hK' : HasDerivAt K t' (z+(α:ℂ)))
    (hE : DifferentiableOn ℂ (fun w => F (K w) - K (w+(α:ℂ))) (fourierStrip R))
    (hB : ∀ w ∈ fourierStrip R, ‖F (K w) - K (w+(α:ℂ))‖ ≤ B)
    (ht : t.1 ≠ 0) (ht' : t'.1 ≠ 0) {P P' h h' : ℂ}
    (hP : let N := newtonNormalBlock A.toLinearMap t' ht'
      N.lam * P + N.b = P' * (N.a + N.c * P))
    (hn : ‖newtonFrameSlowMultiplier A.toLinearMap t' ht' P - 1‖ ≤ 5/32)
    (ξ ξ' pμ pν Remainder : NewtonFrameVec) (m v : ℂ)
    (hM : ∀ w, ‖newtonCoupledFrame t' ht' P' h' w‖ ≤ C * ‖w‖)
    (hd : ‖Complex.log (newtonFrameSlowMultiplier A.toLinearMap t' ht' P) + h - h'‖ ≤ 1)
    (hsolve :
      let M' := newtonCoupledFrame t' ht' P' h'
      M'.symm (F (K z) - K (z+(α:ℂ))) +
        newtonRetainedFrameOp A.toLinearMap t' ht' P P' h h' ξ +
        m • M'.symm pμ + v • M'.symm pν - ξ' = 0)
    (hTaylor :
      let M := newtonCoupledFrame t ht P h
      Fnew (K z + M ξ) = F (K z) + A (M ξ) + m • pμ + v • pν + Remainder) :
    let M := newtonCoupledFrame t ht P h
    let M' := newtonCoupledFrame t' ht' P' h'
    let d := Complex.log (newtonFrameSlowMultiplier A.toLinearMap t' ht' P) + h - h'
    ‖Fnew (K z + M ξ) - (K (z+(α:ℂ)) + M' ξ')‖ ≤
      ‖ξ‖ * (B / ((R-s)/2)) + 2*C*‖d‖*‖ξ‖ + ‖Remainder‖ := by
  let M := newtonCoupledFrame t ht P h
  let M' := newtonCoupledFrame t' ht' P' h'
  let d := Complex.log (newtonFrameSlowMultiplier A.toLinearMap t' ht' P) + h - h'
  let k := K (z+(α:ℂ))
  let e := F (K z) - k
  let eNew := Fnew (K z + M ξ) - (k + M' ξ')
  let dE := A t - t'
  let a := newtonRetainedFrameOp A.toLinearMap t' ht' P P' h h' ξ
  have hstep : M'.symm (A (M ξ)) = a + ξ.1 • M'.symm dE + (0,0,(Complex.exp d-1)*ξ.2.2) :=
    newton_frame_step_exact ht ht' hP (slow_multiplier_nonzero hn) ξ
  have hT : eNew = e + A (M ξ) + m • pμ + v • pν - M' ξ' + Remainder := by
    change Fnew (K z + M ξ) - (k + M' ξ') = _
    rw [hTaylor]
    dsimp only [e]
    abel
  have hnew := coupled_newton_actual_defect M' e eNew dE (A (M ξ)) pμ pν ξ ξ' a Remainder m v d
    hstep hsolve hT
  have hbound := coupled_newton_actual_defect_bound M' hC hM hd hnew
  have hderiv := (newton_defect_tangent hF hK hK').deriv
  have hcauchy := newton_strip_derivative_bound hSR hE hB hz
  rw [hderiv] at hcauchy
  change ‖eNew‖ ≤ ‖ξ‖ * (B / ((R-s)/2)) + 2*C*‖d‖*‖ξ‖ + ‖Remainder‖
  exact hbound.trans (add_le_add (add_le_add (mul_le_mul_of_nonneg_left hcauchy (norm_nonneg _)) le_rfl) le_rfl)

#print axioms newton_frame_step_exact
#print axioms newton_actual_conjugacy_step

end
end BasinCrisis
