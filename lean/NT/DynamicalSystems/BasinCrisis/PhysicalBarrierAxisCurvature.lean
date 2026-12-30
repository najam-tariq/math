import NT.DynamicalSystems.BasinCrisis.MovingBarrierAxisCurvature
import NT.DynamicalSystems.BasinCrisis.PhysicalBarrierAxisBudgets
import NT.DynamicalSystems.BasinCrisis.PhysicalSheetHeightCurvature

namespace BasinCrisis

noncomputable section

/-- The literal reference forcing on the critical axis fixes the
positive scale in the lower-edge curvature comparison. -/
theorem reference_barrier_axis_second_height (k : ℕ) (δ ν ε η μ θ : ℝ) :
    (sheetSecond (referenceRealLift k δ ν ε η μ) (0,θ,0)
      barrierHorizontalUnit barrierHorizontalUnit).2.2 = ε*η*(2*Real.pi)^2 := by
  let F := referenceRealLift k δ ν ε η μ
  let q := fun z : ℝ => (z,θ,(0:ℝ))
  let e := barrierHorizontalUnit
  have hq (z : ℝ) : HasDerivAt q e z :=
    (hasDerivAt_id z).prodMk ((hasDerivAt_const z θ).prodMk (hasDerivAt_const z (0:ℝ)))
  have hF : ContDiff ℝ 2 F := referenceRealLift_contDiff k δ ν ε η μ
  have h₁ (z : ℝ) : HasDerivAt (fun u => (F (q u)).2.2)
      (barrierHeightRead (fderiv ℝ F (q z) e)) z :=
    barrierHeightRead.hasFDerivAt.comp_hasDerivAt z
      (((hF.differentiable (by norm_num)) (q z)).hasFDerivAt.comp_hasDerivAt z (hq z))
  have h₂ := (hF.fderiv_right (m:=1) (by norm_num)).differentiable_one (q 0)
  let P := barrierHeightRead.comp (ContinuousLinearMap.apply ℝ BarrierRealState e)
  have hh := P.hasFDerivAt.comp_hasDerivAt 0 (h₂.hasFDerivAt.comp_hasDerivAt 0 (hq 0))
  have e₁ : deriv (fun u => (F (q u)).2.2) = fun z => barrierHeightRead (fderiv ℝ F (q z) e) :=
    funext fun z => (h₁ z).deriv
  have e₂ : deriv (deriv (fun u => (F (q u)).2.2)) 0 =
      (sheetSecond F (q 0) e e).2.2 := by
    rw [e₁]
    exact hh.deriv
  let p : PhysicalSheetInput := (((θ,0),(μ,ν)),0)
  let R := physicalSheetMap (physicalReferenceFamily k δ ε η)
  have hRef := physicalReference_horizontal_height_curvature k δ ε η p
  rw [physicalHorizontalHeightCurvature_eq_deriv
    (physicalSheetMap_contDiff (physicalReferenceFamily_contDiff k δ ε η 2))] at hRef
  change deriv (deriv (fun z => (F (q z)).2.2)) 0 =
    ε*η*(2*Real.pi)^2*Real.cos ((2*Real.pi)*0) at hRef
  rw [e₂,mul_zero,Real.cos_zero,mul_one] at hRef
  exact hRef

/-- The explicit error budget that preserves the reference
quadratic curvature on the moving critical edge. -/
theorem CriticalBarrierAxis.bottom_second_lower_of_reference
    {F : BarrierRealState→BarrierRealState} {α : ℝ} (hF : CriticalBarrierAxis F α)
    (hC : ContDiff ℝ 2 F) {l : ℝ→ℝ} (hl : ContDiff ℝ 2 l)
    (k : ℕ) (δ ν ε η μ θ : ℝ) {B M a b e : ℝ}
    (ha : 0 ≤ a) (ha₁ : a ≤ 1) (hb : 0 ≤ b)
    (ha0 : |l θ| ≤ a) (haPlus : |l (θ+α)| ≤ a) (hbPlus : |deriv l (θ+α)| ≤ b)
    (hB : ‖fderiv ℝ F (0,θ,0)‖ ≤ B) (hM : ‖sheetSecond F (0,θ,0)‖ ≤ M)
    (hE : ‖sheetSecond F (0,θ,0)-sheetSecond (referenceRealLift k δ ν ε η μ) (0,θ,0)‖ ≤ e) :
    ε*η*(2*Real.pi)^2-e-3*M*a-2*B^2*b ≤
      deriv (deriv (fun z => shiftedFeedbackHeight F (movingBarrierGraph l) z θ 0)) 0 := by
  let p : BarrierRealState := (0,θ,0)
  let u := barrierHorizontalUnit
  let D := sheetSecond F p-sheetSecond (referenceRealLift k δ ν ε η μ) p
  have hu : ‖u‖=1 := by norm_num [u,barrierHorizontalUnit,Prod.norm_def]
  have h₁ := D.le_opNorm u
  have h₂ := (D u).le_opNorm u
  rw [hu,mul_one] at h₁ h₂
  have hh := (norm_snd_le (D u u).2).trans ((norm_snd_le _).trans (h₂.trans (h₁.trans hE)))
  change |(D u u).2.2|≤e at hh
  have eD : (D u u).2.2=(sheetSecond F p u u).2.2-
      (sheetSecond (referenceRealLift k δ ν ε η μ) p u u).2.2 := by
    unfold D
    rfl
  rw [eD,reference_barrier_axis_second_height k δ ν ε η μ θ] at hh
  have hκ : ε*η*(2*Real.pi)^2-e ≤ (sheetSecond F p u u).2.2 := by
    linarith [(abs_le.mp hh).1]
  exact hF.bottom_second_lower_at_axis hC hl θ ha ha₁ hb ha0 haPlus hbPlus hB hM hκ

#print axioms reference_barrier_axis_second_height
#print axioms CriticalBarrierAxis.bottom_second_lower_of_reference

end
end BasinCrisis
