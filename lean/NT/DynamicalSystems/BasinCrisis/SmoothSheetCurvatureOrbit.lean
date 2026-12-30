import NT.DynamicalSystems.BasinCrisis.SmoothSheetSecondBudget
import NT.DynamicalSystems.BasinCrisis.SmoothSheetTransformOrbit

namespace BasinCrisis

open Filter Function
open scoped Topology NNReal

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The first derivative of a small graph is controlled by its
metric slope bound. -/
theorem SmallSheet.fderiv_bound {g : E→ℝ} {a w τ : ℝ}
    (hg : SmallSheet g a w τ) (hτ : 0 ≤ τ) (z : E) : ‖fderiv ℝ g z‖ ≤ τ := by
  have hL : LipschitzWith (Real.toNNReal τ) g := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [Real.dist_eq,Real.coe_toNNReal _ hτ]
    exact hg.2 x y
  simpa only [Real.coe_toNNReal _ hτ] using (norm_fderiv_le_of_lipschitz ℝ (x₀:=z) hL)

private theorem const_second_zero (a : ℝ) (z : E) : sheetSecond (Function.const E a) z = 0 := by
  unfold sheetSecond
  rw [fderiv_const]
  change fderiv ℝ (Function.const E (0:E→L[ℝ] ℝ)) z = 0
  rw [fderiv_const]
  rfl

set_option maxHeartbeats 1900000 in
set_option synthInstance.maxHeartbeats 120000 in
set_option maxRecDepth 3600 in
/-- Under quadratic domination, the exact smooth root iterates
have a common curvature bound. Both forcing terms use derivatives
of the ambient map; the old curvature enters linearly. -/
theorem ExpandingSheetBounds.transform_orbit_curvature
    {X : ℝ→E→ℝ} {Y : ℝ→E→E} {Λ A B a w τ k B₁ Cx Cy : ℝ}
    (h : ExpandingSheetBounds X Y Λ A B)
    (hτ : 0 ≤ τ) (hτ' : τ ≤ 1)
    (hB₁ : 0 ≤ B₁) (hCx : 0 ≤ Cx) (hCy : 0 ≤ Cy)
    (hDom : B₁^2 < Λ-τ*B)
    (hX : ContDiff ℝ 2 (fun p : E×ℝ => X p.2 p.1))
    (hY : ContDiff ℝ 2 (fun p : E×ℝ => Y p.2 p.1))
    (f : ℕ→E→ℝ) (h0 : f 0 = Function.const E a)
    (hF : ∀ i, ContDiff ℝ 2 (f i) ∧ SmallSheet (f i) a w τ)
    (hRoot : ∀ i z, sheetResidual X Y k (f i) z (f (i+1) z)=0)
    (hy₁ : ∀ i z, ‖fderiv ℝ (fun p : E×ℝ => Y p.2 p.1) (z,f (i+1) z)‖ ≤ B₁)
    (hx₂ : ∀ i z, ‖sheetSecond (fun p : E×ℝ => X p.2 p.1) (z,f (i+1) z)‖ ≤ Cx)
    (hy₂ : ∀ i z, ‖sheetSecond (fun p : E×ℝ => Y p.2 p.1) (z,f (i+1) z)‖ ≤ Cy) :
    ∀ i z, ‖sheetSecond (f i) z‖ ≤ (Cx+τ*Cy)/(Λ-τ*B-B₁^2) := by
  let P := Λ-τ*B
  let C := (Cx+τ*Cy)/(P-B₁^2)
  have hDiff : 0 < P-B₁^2 := sub_pos.mpr hDom
  have hP : 0 < P := (sq_nonneg B₁).trans_lt hDom
  have hC : 0 ≤ C := by unfold C; positivity
  have hCeq : C*(P-B₁^2)=Cx+τ*Cy := div_mul_cancel₀ _ hDiff.ne'
  have hInv : (Cx+τ*Cy+B₁^2*C)/P ≤ C := (div_le_iff₀ hP).2 (by nlinarith only [hCeq])
  let X₀ := fun p : E×ℝ => X p.2 p.1
  let Y₀ := fun p : E×ℝ => Y p.2 p.1
  intro i
  induction i with
  | zero =>
    intro z
    rw [h0,const_second_zero]
    exact ((show ‖(0 : E →L[ℝ] E →L[ℝ] ℝ)‖ = 0 by exact ContinuousLinearMap.opNorm_zero).le).trans hC
  | succ i ih =>
    intro z
    let p : E×ℝ := (z,f (i+1) z)
    let R (p : E×ℝ) := X₀ p-k-f i (Y₀ p)
    have hRd : ContDiff ℝ 2 R := (hX.sub contDiff_const).sub ((hF i).1.comp hY)
    have hSlope := expanding_residual_deriv_lower (R:=R) (z:=z) (x:=f (i+1) z)
      (hRd.differentiable (by norm_num) p)
      (fun a b hab => h.residual_mono (k:=k) (hF i).2 hτ z hab)
    have hRder : fderiv ℝ R p (0,1) = fderiv ℝ X₀ p (0,1)-
        fderiv ℝ (f i) (Y₀ p) (fderiv ℝ Y₀ p (0,1)) := by
      have hLft := (((hX.differentiable (by norm_num)) p).hasFDerivAt.sub_const k)
      have hRgt := (((hF i).1.differentiable (by norm_num) (Y₀ p)).hasFDerivAt).comp p
        ((hY.differentiable (by norm_num) p).hasFDerivAt)
      exact congrArg (fun J : (E×ℝ) →L[ℝ] ℝ => J (0,1)) (hLft.sub hRgt).fderiv
    change P ≤ fderiv ℝ R p (0,1) at hSlope
    rw [hRder] at hSlope
    have h := inverse_sheet_second_bound X₀ Y₀ (f i) (f (i+1)) k hX hY (hF i).1 (hF (i+1)).1
      (hRoot i) z hP hSlope (((hF (i+1)).2.fderiv_bound hτ z).trans hτ')
      (hy₁ i z) (hx₂ i z) (hy₂ i z) ((hF i).2.fderiv_bound hτ (Y₀ p)) (ih (Y₀ p))
    exact h.trans hInv

#print axioms SmallSheet.fderiv_bound
#print axioms ExpandingSheetBounds.transform_orbit_curvature

end
end BasinCrisis
