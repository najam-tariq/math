import NT.DynamicalSystems.BasinCrisis.CoupledNewtonFrame

namespace BasinCrisis

open Metric Set

noncomputable section

/-- A bound on variation of the ambient derivative controls the
finite Newton Taylor error on the actual increment ball. -/
theorem newton_ambient_taylor_bound
    {E G : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℂ G]
    {F : E → G} {D : E → E →L[ℂ] G} {x w : E} {r L : ℝ}
    (hL : 0 ≤ L) (hw : ‖w‖ ≤ r)
    (hD : ∀ y ∈ closedBall x r, HasFDerivAt F (D y) y)
    (hLip : ∀ y ∈ closedBall x r, ‖D y - D x‖ ≤ L * ‖y-x‖) :
    ‖F (x+w) - F x - D x w‖ ≤ L * ‖w‖^2 := by
  let U := closedBall x ‖w‖
  have hm : U ⊆ closedBall x r := closedBall_subset_closedBall hw
  have hx : x ∈ U := mem_closedBall_self (norm_nonneg _)
  have hy : x+w ∈ U := by
    change dist (x+w) x ≤ ‖w‖
    rw [dist_eq_norm, add_sub_cancel_left]
  have hW (y : E) (hy : y ∈ U) : ‖D y - D x‖ ≤ L * ‖w‖ := by
    exact (hLip y (hm hy)).trans (mul_le_mul_of_nonneg_left (by simpa only [U, mem_closedBall, dist_eq_norm] using hy) hL)
  have hh := Convex.norm_image_sub_le_of_norm_hasFDerivWithin_le'
    (fun y hy => (hD y (hm hy)).hasFDerivWithinAt (s := U))
    hW (convex_closedBall x ‖w‖) hx hy
  simpa only [add_sub_cancel_left, pow_two, mul_assoc] using hh

abbrev NewtonParameterizedState := NewtonFrameVec × ℂ × ℂ

def newtonStatePartial (D : NewtonParameterizedState →L[ℂ] NewtonFrameVec) :
    NewtonFrameVec →L[ℂ] NewtonFrameVec :=
  D.comp (ContinuousLinearMap.inl ℂ NewtonFrameVec (ℂ × ℂ))

def newtonHeightParameterColumn (D : NewtonParameterizedState →L[ℂ] NewtonFrameVec) :
    NewtonFrameVec := D (0,1,0)

def newtonAngleParameterColumn (D : NewtonParameterizedState →L[ℂ] NewtonFrameVec) :
    NewtonFrameVec := D (0,0,1)

theorem newton_parameter_columns (D : NewtonParameterizedState →L[ℂ] NewtonFrameVec)
    (w : NewtonFrameVec) (m v : ℂ) :
    D (w,m,v) = newtonStatePartial D w + m • newtonHeightParameterColumn D +
      v • newtonAngleParameterColumn D := by
  have he : (w,m,v) = (w,0,0) + m • (0,1,0) + v • (0,0,1) := by
    simp only [Prod.smul_mk, Prod.mk_add_mk, smul_zero, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  calc
    _ = D ((w,0,0) + m • (0,1,0) + v • (0,0,1)) := congrArg D he
    _ = _ := by simp only [map_add, map_smul, newtonStatePartial, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply, newtonHeightParameterColumn, newtonAngleParameterColumn]; rfl

/-- The ambient Taylor remainder for a simultaneous change in the
embedding and both physical parameters. The derivative columns are
actual restrictions of one derivative on the product space. -/
theorem newton_parameterized_taylor
    {G : NewtonParameterizedState → NewtonFrameVec}
    {D : NewtonParameterizedState → NewtonParameterizedState →L[ℂ] NewtonFrameVec}
    {x w : NewtonFrameVec} {μ ν m v : ℂ} {b C : ℝ}
    (hC : 0 ≤ C) (hw : ‖((w,m,v) : NewtonParameterizedState)‖ ≤ b)
    (hD : ∀ y ∈ closedBall ((x,μ,ν) : NewtonParameterizedState) b, HasFDerivAt G (D y) y)
    (hLip : ∀ y ∈ closedBall ((x,μ,ν) : NewtonParameterizedState) b,
      ‖D y - D (x,μ,ν)‖ ≤ C * ‖y-(x,μ,ν)‖) :
    ∃ Remainder : NewtonFrameVec,
      G (x+w, μ+m, ν+v) = G (x,μ,ν) + newtonStatePartial (D (x,μ,ν)) w +
        m • newtonHeightParameterColumn (D (x,μ,ν)) +
        v • newtonAngleParameterColumn (D (x,μ,ν)) + Remainder ∧
      ‖Remainder‖ ≤ C * ‖((w,m,v) : NewtonParameterizedState)‖ ^ 2 := by
  let u : NewtonParameterizedState := (x,μ,ν)
  let du : NewtonParameterizedState := (w,m,v)
  let Remainder := G (u+du) - G u - D u du
  have hR : ‖Remainder‖ ≤ C*‖du‖^2 := newton_ambient_taylor_bound hC hw hD hLip
  refine ⟨Remainder, ?_, hR⟩
  change G (u+du) = G u + newtonStatePartial (D u) w +
        m • newtonHeightParameterColumn (D u) + v • newtonAngleParameterColumn (D u) + Remainder
  dsimp only [Remainder]
  rw [show D u du = newtonStatePartial (D u) w + m • newtonHeightParameterColumn (D u) +
    v • newtonAngleParameterColumn (D u) from newton_parameter_columns (D u) w m v]
  abel

#print axioms newton_ambient_taylor_bound
#print axioms newton_parameter_columns
#print axioms newton_parameterized_taylor

end
end BasinCrisis
