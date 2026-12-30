import NT.DynamicalSystems.BasinCrisis.NewtonAmbientTaylor
import NT.DynamicalSystems.BasinCrisis.CoupledNewtonStep

namespace BasinCrisis

open Set Metric

noncomputable section

/-- The conjugacy part of the Newton estimate for one literal
parameterized map. The state and both parameter columns come from the
same ambient derivative, and its Taylor remainder is now bounded. -/
theorem newton_actual_parameterized_step
    {s R B C b L : ℝ} (hSR : s < R) (hC : 0 ≤ C) (hL : 0 ≤ L)
    {G : NewtonParameterizedState → NewtonFrameVec}
    {D : NewtonParameterizedState → NewtonParameterizedState →L[ℂ] NewtonFrameVec}
    {K : ℂ → NewtonFrameVec} {α μ ν : ℝ} {z : ℂ}
    (hz : |z.im| ≤ s) {t t' : NewtonFrameVec} (ht : t.1 ≠ 0) (ht' : t'.1 ≠ 0)
    (hK : HasDerivAt K t z) (hK' : HasDerivAt K t' (z+(α:ℂ)))
    (hE : DifferentiableOn ℂ (fun w => G (K w,(μ:ℂ),(ν:ℂ)) - K (w+(α:ℂ))) (fourierStrip R))
    (hB : ∀ w ∈ fourierStrip R, ‖G (K w,(μ:ℂ),(ν:ℂ)) - K (w+(α:ℂ))‖ ≤ B)
    {P P' h h' : ℂ} (ξ ξ' : NewtonFrameVec) (m v : ℂ)
    (hball : let w := newtonCoupledFrame t ht P h ξ
      ‖((w,m,v) : NewtonParameterizedState)‖ ≤ b)
    (hD : ∀ y ∈ closedBall ((K z,(μ:ℂ),(ν:ℂ)) : NewtonParameterizedState) b,
      HasFDerivAt G (D y) y)
    (hLip : ∀ y ∈ closedBall ((K z,(μ:ℂ),(ν:ℂ)) : NewtonParameterizedState) b,
      ‖D y - D (K z,(μ:ℂ),(ν:ℂ))‖ ≤ L * ‖y-(K z,(μ:ℂ),(ν:ℂ))‖)
    (hM : ∀ w, ‖newtonCoupledFrame t' ht' P' h' w‖ ≤ C * ‖w‖) :
    let u : NewtonParameterizedState := (K z,(μ:ℂ),(ν:ℂ))
    let A := newtonStatePartial (D u)
    let N := newtonNormalBlock A.toLinearMap t' ht'
    let n := newtonFrameSlowMultiplier A.toLinearMap t' ht' P
    let d := Complex.log n + h - h'
    let M := newtonCoupledFrame t ht P h
    let M' := newtonCoupledFrame t' ht' P' h'
    N.lam*P + N.b = P'*(N.a+N.c*P) →
    ‖n-1‖ ≤ 5/32 → ‖d‖ ≤ 1 →
    (M'.symm (G u - K (z+(α:ℂ))) + newtonRetainedFrameOp A.toLinearMap t' ht' P P' h h' ξ +
      m • M'.symm (newtonHeightParameterColumn (D u)) +
      v • M'.symm (newtonAngleParameterColumn (D u)) - ξ' = 0) →
    ‖G (K z + M ξ, (μ:ℂ)+m, (ν:ℂ)+v) - (K (z+(α:ℂ)) + M' ξ')‖ ≤
      ‖ξ‖ * (B / ((R-s)/2)) + 2*C*‖d‖*‖ξ‖ + L*‖((M ξ,m,v) : NewtonParameterizedState)‖^2 := by
  dsimp only
  intro hp hn hd hsolve
  let u : NewtonParameterizedState := (K z,(μ:ℂ),(ν:ℂ))
  let M := newtonCoupledFrame t ht P h
  let A := newtonStatePartial (D u)
  let F := fun x : NewtonFrameVec => G (x,(μ:ℂ),(ν:ℂ))
  let Fnew := fun x : NewtonFrameVec => G (x,(μ:ℂ)+m,(ν:ℂ)+v)
  have hb : 0 ≤ b := (norm_nonneg _).trans hball
  have hD0 := hD u (mem_closedBall_self hb)
  let inj := ContinuousLinearMap.inl ℂ NewtonFrameVec (ℂ × ℂ)
  have hinj : HasFDerivAt (fun x : NewtonFrameVec => ((x,(μ:ℂ),(ν:ℂ)) : NewtonParameterizedState))
      inj (K z) := by
    have hh := inj.hasFDerivAt (x := K z)
    convert hh.add_const ((0,(μ:ℂ),(ν:ℂ)) : NewtonParameterizedState) using 1
    funext x
    change (x,(μ:ℂ),(ν:ℂ)) = (x,0,0) + (0,(μ:ℂ),(ν:ℂ))
    simp
  have hF : HasFDerivAt F A (K z) := hD0.comp (K z) hinj
  obtain ⟨Remainder, hTaylor, hR⟩ := newton_parameterized_taylor hL hball hD hLip
  have hstep := newton_actual_conjugacy_step hSR hC (Fnew := Fnew) hz hF hK hK' hE hB
    ht ht' hp hn ξ ξ' (newtonHeightParameterColumn (D u)) (newtonAngleParameterColumn (D u))
    Remainder m v hM hd hsolve hTaylor
  exact hstep.trans (add_le_add le_rfl hR)

#print axioms newton_actual_parameterized_step

end
end BasinCrisis
