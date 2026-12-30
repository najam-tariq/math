import NT.DynamicalSystems.BasinCrisis.MovingBarrierAxisCoefficients
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.ContDiff.Deriv

namespace BasinCrisis

open Function Real
noncomputable section

theorem barrier_read_along_curve_hasDerivAt
    {F : BarrierRealState→BarrierRealState} (hF : Differentiable ℝ F)
    (P : BarrierRealState→L[ℝ]ℝ) {v u : ℝ→BarrierRealState}
    (hv : ∀ t, HasDerivAt v (u t) t) (t : ℝ) :
    HasDerivAt (fun t => P (F (v t))) (P (fderiv ℝ F (v t) (u t))) t :=
  P.hasFDerivAt.comp_hasDerivAt t (((hF (v t)).hasFDerivAt).comp_hasDerivAt t (hv t))

theorem barrier_read_along_curve_deriv_hasDerivAt
    {F : BarrierRealState→BarrierRealState} (hF : ContDiff ℝ 2 F)
    (P : BarrierRealState→L[ℝ]ℝ) {v u : ℝ→BarrierRealState} {u₂ : BarrierRealState} {t : ℝ}
    (hv : ∀ t, HasDerivAt v (u t) t) (hu : HasDerivAt u u₂ t) :
    HasDerivAt (deriv (fun t => P (F (v t))))
      (P (sheetSecond F (v t) (u t) (u t)+fderiv ℝ F (v t) u₂)) t := by
  have hd := hF.differentiable (by norm_num)
  have hdf := (hF.fderiv_right (m:=1) (by norm_num)).differentiable_one
  have e : deriv (fun t => P (F (v t))) = fun t => P (fderiv ℝ F (v t) (u t)) :=
    funext fun t => (barrier_read_along_curve_hasDerivAt hd P hv t).deriv
  have hh := ((hdf (v t)).hasFDerivAt.comp_hasDerivAt t (hv t)).hasFDerivAt.clm_apply hu.hasFDerivAt
  have hh' := P.hasFDerivAt.comp_hasDerivAt t hh.hasDerivAt
  rw [e]
  convert hh' using 1
  simp [sheetSecond,add_comm]

/-- The second derivative at the critical edge includes two phase
shear terms but no second phase derivative of the slope. Both
potential (l'') terms have zero profile factor at the axis. -/
theorem CriticalBarrierAxis.bottom_second_derivative
    {F : BarrierRealState→BarrierRealState} {α : ℝ} (hF : CriticalBarrierAxis F α)
    (hC : ContDiff ℝ 2 F) {l : ℝ→ℝ} (hl : ContDiff ℝ 2 l) (θ : ℝ) :
    let p : BarrierRealState := (0,θ,0)
    let v : BarrierRealState := (1,0,l θ)
    let W := sheetSecond F p v v
    let β := (fderiv ℝ F p v).2.1
    deriv (deriv (fun z => shiftedFeedbackHeight F (movingBarrierGraph l) z θ 0)) 0 =
      W.2.2-W.1*l (θ+α)-2*movingBarrierMultiplier F θ*deriv l (θ+α)*β := by
  dsimp only
  let p : BarrierRealState := (0,θ,0)
  let v : BarrierRealState := (1,0,l θ)
  let vpath (t : ℝ) : BarrierRealState := (t,θ,movingBarrierProfile t*l θ)
  let vder (t : ℝ) : BarrierRealState := (1,0,Real.cos ((2*Real.pi)*t)*l θ)
  let Rd := ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ)
  let Ap := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp Rd
  let X : ℝ→ℝ := fun t => (F (vpath t)).1
  let A : ℝ→ℝ := fun t => (F (vpath t)).2.1
  let Y : ℝ→ℝ := fun t => (F (vpath t)).2.2
  let W := sheetSecond F p v v
  let β := (fderiv ℝ F p v).2.1
  let Λ := movingBarrierMultiplier F θ
  have hv (t : ℝ) : HasDerivAt vpath (vder t) t :=
    (hasDerivAt_id t).prodMk ((hasDerivAt_const t θ).prodMk
      ((movingBarrierProfile_hasDerivAt t).mul_const (l θ)))
  have hder : HasDerivAt vder (0:BarrierRealState) 0 := by
    have h : HasDerivAt (fun t : ℝ => (2*Real.pi)*t) (2*Real.pi) 0 := by
      simpa only [id_eq,mul_one] using (hasDerivAt_id (0:ℝ)).const_mul (2*Real.pi)
    have hh : HasDerivAt (fun t : ℝ => Real.cos ((2*Real.pi)*t)*l θ) 0 0 := by
      simpa only [mul_zero,Real.sin_zero,neg_zero,zero_mul] using h.cos.mul_const (l θ)
    exact (hasDerivAt_const 0 (1:ℝ)).prodMk ((hasDerivAt_const 0 (0:ℝ)).prodMk hh)
  have hp : vpath 0=p := by simp [vpath,p,movingBarrierProfile_zero]
  have hu : vder 0=v := by simp [vder,v]
  have hX0 : X 0=0 := by unfold X; rw [hp]; exact congrArg Prod.fst (hF.orbit θ)
  have hA0 : A 0=θ+α := by unfold A; rw [hp]; exact congrArg (fun a : BarrierRealState => a.2.1) (hF.orbit θ)
  have hfd := hC.differentiable (by norm_num)
  have hXd : Differentiable ℝ X := fun x =>
    (barrier_read_along_curve_hasDerivAt hfd barrierHorizontalRead hv x).differentiableAt
  have hAd : Differentiable ℝ A := fun x =>
    (barrier_read_along_curve_hasDerivAt hfd Ap hv x).differentiableAt
  have hYd : Differentiable ℝ Y := fun x =>
    (barrier_read_along_curve_hasDerivAt hfd barrierHeightRead hv x).differentiableAt
  have hXd0 : deriv X 0=Λ := by
    have hx := (barrier_read_along_curve_hasDerivAt hfd barrierHorizontalRead hv 0).deriv
    change deriv X 0=(fderiv ℝ F (vpath 0) (vder 0)).1 at hx
    rw [hx,hp,hu]
    have he : v=barrierHorizontalUnit+l θ • barrierHeightUnit := by
      simp [v,Prod.smul_mk,smul_eq_mul,Prod.mk_add_mk]
    rw [he,map_add,map_smul]
    change (fderiv ℝ F p barrierHorizontalUnit).1 + l θ*(fderiv ℝ F p barrierHeightUnit).1 = _
    rw [show (fderiv ℝ F p barrierHeightUnit).1=0 from hF.transverse θ,mul_zero,add_zero]
    rfl
  have hAd0 : deriv A 0=β := by
    have hx := (barrier_read_along_curve_hasDerivAt hfd Ap hv 0).deriv
    change deriv A 0=(fderiv ℝ F (vpath 0) (vder 0)).2.1 at hx
    rw [hx,hp,hu]
  have hXdd : HasDerivAt (deriv X) W.1 0 := by
    have hh := barrier_read_along_curve_deriv_hasDerivAt hC barrierHorizontalRead hv hder
    rw [hp,hu,map_zero,add_zero] at hh
    exact hh
  have hAdd : DifferentiableAt ℝ (deriv A) 0 :=
    (barrier_read_along_curve_deriv_hasDerivAt hC Ap hv hder).differentiableAt
  have hYdd : HasDerivAt (deriv Y) W.2.2 0 := by
    have hh := barrier_read_along_curve_deriv_hasDerivAt hC barrierHeightRead hv hder
    rw [hp,hu,map_zero,add_zero] at hh
    exact hh
  let U := movingBarrierProfile ∘ X
  let V := l ∘ A
  let U₁ := fun t => Real.cos ((2*Real.pi)*X t)*deriv X t
  let V₁ := fun t => deriv l (A t)*deriv A t
  have hU (t : ℝ) : HasDerivAt U (U₁ t) t :=
    (movingBarrierProfile_hasDerivAt (X t)).comp t (hXd t).hasDerivAt
  have hlD := hl.differentiable (by norm_num)
  have hV (t : ℝ) : HasDerivAt V (V₁ t) t := (hlD (A t)).hasDerivAt.comp t (hAd t).hasDerivAt
  have hU₁ : HasDerivAt U₁ W.1 0 := by
    have hh := ((hXd 0).hasDerivAt.const_mul (2*Real.pi)).cos.mul hXdd
    simpa only [U₁,hX0,mul_zero,Real.sin_zero,neg_zero,zero_mul,zero_add,add_zero,Real.cos_zero,one_mul] using hh
  have hV₁ : DifferentiableAt ℝ V₁ 0 := by
    have hh := (hl.differentiable_deriv_two (A 0)).comp 0 (hAd 0)
    change DifferentiableAt ℝ (fun t => deriv l (A t)) 0 at hh
    exact hh.mul hAdd
  have hgraph : deriv (fun t => U t*V t) =
      fun t => U₁ t*V t+U t*V₁ t := funext fun t => ((hU t).mul (hV t)).deriv
  have hUV := (hU₁.mul (hV 0)).add ((hU 0).mul hV₁.hasDerivAt)
  have hU0 : U 0=0 := by simp [U,hX0,movingBarrierProfile_zero]
  have hV0 : V 0=l (θ+α) := by simp [V,hA0]
  have hU10 : U₁ 0=Λ := by simp [U₁,hX0,hXd0]
  have hV10 : V₁ 0=deriv l (θ+α)*β := by simp [V₁,hA0,hAd0]
  have e : (fun z => shiftedFeedbackHeight F (movingBarrierGraph l) z θ 0) =
      fun z => Y z-U z*V z := by
    funext z
    simp only [shiftedFeedbackHeight,barrierShift,barrierUnshift,movingBarrierGraph,zero_add,Y,U,V,X,A,vpath,
      Function.comp_apply]
  have ep : deriv (fun z => shiftedFeedbackHeight F (movingBarrierGraph l) z θ 0) =
      fun z => deriv Y z-(U₁ z*V z+U z*V₁ z) := by
    rw [e]
    funext z
    change deriv (Y-U*V) z = _
    rw [deriv_sub (hYd z) ((hU z).differentiableAt.mul (hV z).differentiableAt)]
    exact congrArg (fun a : ℝ => deriv Y z-a) (congrFun hgraph z)
  rw [ep]
  change deriv (deriv Y-(U₁*V+U*V₁)) 0 = W.2.2-W.1*l (θ+α)-2*Λ*deriv l (θ+α)*β
  rw [(hYdd.sub hUV).deriv]
  rw [hU0,hV0,hU10,hV10,zero_mul,add_zero]
  ring

#print axioms CriticalBarrierAxis.bottom_second_derivative

end
end BasinCrisis
