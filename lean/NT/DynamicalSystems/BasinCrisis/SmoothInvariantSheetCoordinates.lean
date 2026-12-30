import NT.DynamicalSystems.BasinCrisis.ExplicitSmoothInvariantSheet

namespace BasinCrisis

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Put the invariant center sheet at transverse coordinate zero,
leaving the center and passive parameter coordinates in place. -/
def sheetZeroCoords (g : E→ℝ) (p : E×ℝ) : E×ℝ :=
  (p.1,p.2-g p.1)

def sheetGraphCoords (g : E→ℝ) (p : E×ℝ) : E×ℝ :=
  (p.1,p.2+g p.1)

def sheetZeroHomeomorph (g : E→ℝ) (hg : Continuous g) : (E×ℝ) ≃ₜ (E×ℝ) where
  toFun := sheetZeroCoords g
  invFun := sheetGraphCoords g
  left_inv p := by simp [sheetZeroCoords,sheetGraphCoords]
  right_inv p := by simp [sheetZeroCoords,sheetGraphCoords]
  continuous_toFun := by unfold sheetZeroCoords; fun_prop
  continuous_invFun := by unfold sheetGraphCoords; fun_prop

def sheetCoordinateMap (F : E×ℝ→E×ℝ) (g : E→ℝ) : E×ℝ→E×ℝ :=
  sheetZeroCoords g ∘ F ∘ sheetGraphCoords g

theorem sheetCoordinateMap_contDiff {n : WithTop ℕ∞} {F : E×ℝ→E×ℝ} {g : E→ℝ}
    (hF : ContDiff ℝ n F) (hg : ContDiff ℝ n g) : ContDiff ℝ n (sheetCoordinateMap F g) := by
  unfold sheetCoordinateMap sheetZeroCoords sheetGraphCoords
  fun_prop

theorem sheetCoordinateMap_invariant_zero {F : E×ℝ→E×ℝ} {g : E→ℝ}
    (hG : ∀ z, (F (z,g z)).2 = g (F (z,g z)).1) (z : E) :
    (sheetCoordinateMap F g (z,0)).2 = 0 := by
  unfold sheetCoordinateMap sheetZeroCoords sheetGraphCoords
  simp only [Function.comp_apply,zero_add,hG,sub_self]

/-- The normalized horizontal output has no derivative in any
center direction on the invariant zero sheet. In particular this
does not assume the original horizontal coordinate ignored height. -/
theorem sheetCoordinateMap_center_derivative_zero
    {F : E×ℝ→E×ℝ} {g : E→ℝ}
    (hF : Differentiable ℝ F) (hg : Differentiable ℝ g)
    (hG : ∀ z, (F (z,g z)).2 = g (F (z,g z)).1) (z u : E) :
    (fderiv ℝ (sheetCoordinateMap F g) (z,0) (u,0)).2 = 0 := by
  let T := sheetCoordinateMap F g
  have hT : Differentiable ℝ T := by
    unfold T sheetCoordinateMap sheetZeroCoords sheetGraphCoords
    fun_prop
  let J := ContinuousLinearMap.inl ℝ E ℝ
  let S := ContinuousLinearMap.snd ℝ E ℝ
  have e : (fun z => S (T (J z))) = fun _ => (0:ℝ) :=
    funext fun z => sheetCoordinateMap_invariant_zero hG z
  have hD : HasFDerivAt (fun z => S (T (J z))) (S.comp ((fderiv ℝ T (J z)).comp J)) z :=
    S.hasFDerivAt.comp z (((hT (J z)).hasFDerivAt).comp z J.hasFDerivAt)
  rw [e] at hD
  exact congrArg (fun D : E→L[ℝ] ℝ => D u) (hD.unique (hasFDerivAt_const 0 z))

#print axioms sheetZeroHomeomorph
#print axioms sheetCoordinateMap_center_derivative_zero

end
end BasinCrisis
