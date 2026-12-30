import NT.DynamicalSystems.BasinCrisis.MovingBarrierSecondContact
import NT.DynamicalSystems.BasinCrisis.SheetChartJetBounds

namespace BasinCrisis

open Filter Function Set Real
open scoped Topology
noncomputable section

theorem movingBarrierProfile_abs_global (x : ℝ) : |movingBarrierProfile x| ≤ 1 := by
  have hp : 1 ≤ 2*Real.pi := by linarith [Real.pi_gt_three]
  rw [movingBarrierProfile,abs_div,abs_of_nonneg (by linarith : 0 ≤ 2*Real.pi)]
  exact (div_le_self (abs_nonneg _) hp).trans (Real.abs_sin_le_one _)

theorem movingBarrierProfile_second_hasDerivAt (x : ℝ) :
    HasDerivAt (fun z => Real.cos ((2*Real.pi)*z)) (-(2*Real.pi)*Real.sin ((2*Real.pi)*x)) x := by
  have h : HasDerivAt (fun z : ℝ => (2*Real.pi)*z) (2*Real.pi) x := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id x).const_mul (2*Real.pi)
  exact h.cos.congr_deriv (by ring)

def movingBarrierBottomInput (l : ℝ→ℝ) (θ z : ℝ) : BarrierRealState :=
  (z,θ,movingBarrierProfile z*l θ)

def movingBarrierBottomTangent (l : ℝ→ℝ) (θ z : ℝ) : BarrierRealState :=
  (1,0,Real.cos ((2*Real.pi)*z)*l θ)

def movingBarrierBottomAcceleration (l : ℝ→ℝ) (θ z : ℝ) : BarrierRealState :=
  (0,0,(-(2*Real.pi)*Real.sin ((2*Real.pi)*z))*l θ)

theorem movingBarrierBottomInput_hasDerivAt (l : ℝ→ℝ) (θ z : ℝ) :
    HasDerivAt (movingBarrierBottomInput l θ) (movingBarrierBottomTangent l θ z) z :=
  (hasDerivAt_id z).prodMk ((hasDerivAt_const z θ).prodMk
    ((movingBarrierProfile_hasDerivAt z).mul_const (l θ)))

theorem movingBarrierBottomTangent_hasDerivAt (l : ℝ→ℝ) (θ z : ℝ) :
    HasDerivAt (movingBarrierBottomTangent l θ) (movingBarrierBottomAcceleration l θ z) z :=
  (hasDerivAt_const z (1:ℝ)).prodMk ((hasDerivAt_const z (0:ℝ)).prodMk
    ((movingBarrierProfile_second_hasDerivAt z).mul_const (l θ)))

private def barrierPhaseRead : BarrierRealState→L[ℝ]ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ))

set_option maxHeartbeats 1200000 in
/-- The exact lower-edge second derivative at an arbitrary
horizontal point. In the last term the second phase derivative of
the slope is multiplied by the sine profile of the outgoing
horizontal coordinate. -/
theorem movingBarrierBottom_second_derivative
    {F : BarrierRealState→BarrierRealState} (hF : ContDiff ℝ 2 F)
    {l : ℝ→ℝ} (hl : ContDiff ℝ 2 l) (θ z : ℝ) :
    let p := movingBarrierBottomInput l θ z
    let u := movingBarrierBottomTangent l θ z
    let w := movingBarrierBottomAcceleration l θ z
    let p' := F p
    let f₁ := fderiv ℝ F p u
    let f₂ := sheetSecond F p u u+fderiv ℝ F p w
    let U := movingBarrierProfile p'.1
    let U₁ := Real.cos ((2*Real.pi)*p'.1)*f₁.1
    let U₂ := -(2*Real.pi)*Real.sin ((2*Real.pi)*p'.1)*f₁.1^2+
      Real.cos ((2*Real.pi)*p'.1)*f₂.1
    let V := l p'.2.1
    let V₁ := deriv l p'.2.1*f₁.2.1
    let V₂ := deriv (deriv l) p'.2.1*f₁.2.1^2+deriv l p'.2.1*f₂.2.1
    deriv (deriv (fun x => shiftedFeedbackHeight F (movingBarrierGraph l) x θ 0)) z =
      f₂.2.2-(U₂*V+2*U₁*V₁+U*V₂) := by
  dsimp only
  let p := movingBarrierBottomInput l θ
  let v := movingBarrierBottomTangent l θ
  let w := movingBarrierBottomAcceleration l θ
  let F₁ t := fderiv ℝ F (p t) (v t)
  let F₂ t := sheetSecond F (p t) (v t) (v t)+fderiv ℝ F (p t) (w t)
  let X t := (F (p t)).1
  let A t := (F (p t)).2.1
  let Y t := (F (p t)).2.2
  let X₁ t := (F₁ t).1
  let A₁ t := (F₁ t).2.1
  let Y₁ t := (F₁ t).2.2
  have hfd := hF.differentiable (by norm_num)
  have hp := movingBarrierBottomInput_hasDerivAt l θ
  have hv := movingBarrierBottomTangent_hasDerivAt l θ z
  have hX (t : ℝ) : HasDerivAt X (X₁ t) t :=
    barrier_read_along_curve_hasDerivAt hfd barrierHorizontalRead hp t
  have hA (t : ℝ) : HasDerivAt A (A₁ t) t :=
    barrier_read_along_curve_hasDerivAt hfd barrierPhaseRead hp t
  have hY (t : ℝ) : HasDerivAt Y (Y₁ t) t :=
    barrier_read_along_curve_hasDerivAt hfd barrierHeightRead hp t
  have hX₂ : HasDerivAt X₁ (F₂ z).1 z := by
    have h := barrier_read_along_curve_deriv_hasDerivAt hF barrierHorizontalRead hp hv
    change HasDerivAt (deriv X) (F₂ z).1 z at h
    rwa [show deriv X=X₁ from funext fun t => (hX t).deriv] at h
  have hA₂ : HasDerivAt A₁ (F₂ z).2.1 z := by
    have h := barrier_read_along_curve_deriv_hasDerivAt hF barrierPhaseRead hp hv
    change HasDerivAt (deriv A) (F₂ z).2.1 z at h
    rwa [show deriv A=A₁ from funext fun t => (hA t).deriv] at h
  have hY₂ : HasDerivAt Y₁ (F₂ z).2.2 z := by
    have h := barrier_read_along_curve_deriv_hasDerivAt hF barrierHeightRead hp hv
    change HasDerivAt (deriv Y) (F₂ z).2.2 z at h
    rwa [show deriv Y=Y₁ from funext fun t => (hY t).deriv] at h
  let U := movingBarrierProfile ∘ X
  let U₁ t := Real.cos ((2*Real.pi)*X t)*X₁ t
  let U₂ := -(2*Real.pi)*Real.sin ((2*Real.pi)*X z)*(X₁ z)^2+Real.cos ((2*Real.pi)*X z)*(F₂ z).1
  let V := l ∘ A
  let V₁ t := deriv l (A t)*A₁ t
  let V₂ := deriv (deriv l) (A z)*(A₁ z)^2+deriv l (A z)*(F₂ z).2.1
  have hU (t : ℝ) : HasDerivAt U (U₁ t) t :=
    (movingBarrierProfile_hasDerivAt (X t)).comp t (hX t)
  have hU₂ : HasDerivAt U₁ U₂ z := by
    have h := ((movingBarrierProfile_second_hasDerivAt (X z)).comp z (hX z)).mul hX₂
    change HasDerivAt U₁ _ z at h
    exact h.congr_deriv (by unfold U₂; simp only [Function.comp_apply]; ring)
  have hl₁ := hl.differentiable (by norm_num)
  have hl₂ := hl.differentiable_deriv_two
  have hV (t : ℝ) : HasDerivAt V (V₁ t) t := (hl₁ (A t)).hasDerivAt.comp t (hA t)
  have hV₂ : HasDerivAt V₁ V₂ z := by
    have h := ((hl₂ (A z)).hasDerivAt.comp z (hA z)).mul hA₂
    change HasDerivAt V₁ _ z at h
    exact h.congr_deriv (by unfold V₂; simp only [Function.comp_apply]; ring)
  have e : (fun x => shiftedFeedbackHeight F (movingBarrierGraph l) x θ 0)=Y-U*V := by
    funext x
    simp only [shiftedFeedbackHeight,barrierShift,barrierUnshift,movingBarrierGraph,zero_add,
      Pi.sub_apply,Pi.mul_apply,p,Y,U,V,X,A,Function.comp_apply,movingBarrierBottomInput]
  have e₁ : deriv (fun x => shiftedFeedbackHeight F (movingBarrierGraph l) x θ 0)=
      Y₁-(U₁*V+U*V₁) := by
    rw [e]
    funext t
    exact ((hY t).sub ((hU t).mul (hV t))).deriv
  rw [e₁, (hY₂.sub ((hU₂.mul (hV z)).add ((hU z).mul hV₂))).deriv]
  change _ = (F₂ z).2.2-(U₂*V z+2*U₁ z*V₁ z+U z*V₂)
  ring

#print axioms movingBarrierBottom_second_derivative

end
end BasinCrisis
