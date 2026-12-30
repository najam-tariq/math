import NT.DynamicalSystems.BasinCrisis.ShiftedBarrierFeedback
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

namespace BasinCrisis

open Function Real
noncomputable section

/-- Use a periodic profile with the required first-order contact.
Its bounded derivatives also control the barrier away from the
critical edge. -/
def movingBarrierProfile (x : ℝ) : ℝ := Real.sin ((2*Real.pi)*x)/(2*Real.pi)

theorem movingBarrierProfile_periodic : Periodic movingBarrierProfile 1 := by
  intro x
  unfold movingBarrierProfile
  rw [show (2*Real.pi)*(x+1)=(2*Real.pi)*x+2*Real.pi by ring,Real.sin_add_two_pi]

theorem movingBarrierProfile_zero : movingBarrierProfile 0=0 := by simp [movingBarrierProfile]

theorem movingBarrierProfile_hasDerivAt (x : ℝ) :
    HasDerivAt movingBarrierProfile (Real.cos ((2*Real.pi)*x)) x := by
  have h : HasDerivAt (fun y : ℝ => (2*Real.pi)*y) (2*Real.pi) x := by
    simpa only [id_eq,mul_one] using (hasDerivAt_id x).const_mul (2*Real.pi)
  apply (h.sin.div_const (2*Real.pi)).congr_deriv
  field_simp [Real.pi_ne_zero]

theorem movingBarrierProfile_abs_le (x : ℝ) : |movingBarrierProfile x| ≤ |x| := by
  have hp : 0 < 2*Real.pi := by positivity
  rw [movingBarrierProfile,abs_div,abs_of_pos hp]
  exact (div_le_iff₀ hp).2 (Real.abs_sin_le_abs.trans_eq (by rw [abs_mul,abs_of_pos hp,mul_comm]))

theorem movingBarrierProfile_contDiff (n : WithTop ℕ∞) : ContDiff ℝ n movingBarrierProfile := by
  unfold movingBarrierProfile
  fun_prop

def movingBarrierGraph (l : ℝ→ℝ) (p : ℝ×ℝ) : ℝ :=
  movingBarrierProfile p.1*l p.2

theorem movingBarrierGraph_contDiff {l : ℝ→ℝ} (hl : ContDiff ℝ 2 l) :
    ContDiff ℝ 2 (movingBarrierGraph l) := by
  unfold movingBarrierGraph
  exact ((movingBarrierProfile_contDiff 2).comp contDiff_fst).mul (hl.comp contDiff_snd)

abbrev barrierHorizontalUnit : BarrierRealState := (1,0,0)
abbrev barrierHeightUnit : BarrierRealState := (0,0,1)

/-- Only the three conditions used on the actual normalized
critical axis; neither angular nor horizontal feedback is removed
from the map off this axis. -/
structure CriticalBarrierAxis (F : BarrierRealState→BarrierRealState) (α : ℝ) : Prop where
  orbit : ∀ θ, F (0,θ,0)=(0,θ+α,0)
  differential : ∀ θ, DifferentiableAt ℝ F (0,θ,0)
  transverse : ∀ θ, (fderiv ℝ F (0,θ,0) barrierHeightUnit).1=0
  neutral : ∀ θ, (fderiv ℝ F (0,θ,0) barrierHeightUnit).2.2=1

def movingBarrierMultiplier (F : BarrierRealState→BarrierRealState) (θ : ℝ) : ℝ :=
  (fderiv ℝ F (0,θ,0) barrierHorizontalUnit).1

def movingBarrierForcing (F : BarrierRealState→BarrierRealState) (θ : ℝ) : ℝ :=
  (fderiv ℝ F (0,θ,0) barrierHorizontalUnit).2.2

theorem CriticalBarrierAxis.bottom_zero {F : BarrierRealState→BarrierRealState} {α : ℝ}
    (hF : CriticalBarrierAxis F α) (l : ℝ→ℝ) (θ : ℝ) :
    shiftedFeedbackHeight F (movingBarrierGraph l) 0 θ 0 = 0 := by
  unfold shiftedFeedbackHeight barrierShift barrierUnshift movingBarrierGraph
  simp only [movingBarrierProfile_zero,zero_mul,add_zero,hF.orbit,sub_self]

/-- The bottom residual's true horizontal derivative on the
axis, with both feedback terms included before simplification. -/
theorem CriticalBarrierAxis.bottom_hasDerivAt {F : BarrierRealState→BarrierRealState} {α : ℝ}
    (hF : CriticalBarrierAxis F α) {l : ℝ→ℝ} (hl : Differentiable ℝ l) (θ : ℝ) :
    HasDerivAt (fun x => shiftedFeedbackHeight F (movingBarrierGraph l) x θ 0)
      (movingBarrierForcing F θ + l θ-movingBarrierMultiplier F θ*l (θ+α)) 0 := by
  let v (t : ℝ) : BarrierRealState := (t,θ,movingBarrierProfile t*l θ)
  let D := fderiv ℝ F (0,θ,0)
  let u : BarrierRealState := (1,0,l θ)
  let R := ContinuousLinearMap.snd ℝ ℝ (ℝ×ℝ)
  let H := (ContinuousLinearMap.snd ℝ ℝ ℝ).comp R
  let A := (ContinuousLinearMap.fst ℝ ℝ ℝ).comp R
  let X := ContinuousLinearMap.fst ℝ ℝ (ℝ×ℝ)
  have h₀ : v 0=(0,θ,0) := by simp [v,movingBarrierProfile_zero]
  have hv : HasDerivAt v u 0 := by
    have hh : HasDerivAt (fun t => movingBarrierProfile t*l θ) (l θ) 0 := by
      simpa only [mul_zero,Real.cos_zero,one_mul] using (movingBarrierProfile_hasDerivAt 0).mul_const (l θ)
    exact (hasDerivAt_id 0).prodMk ((hasDerivAt_const 0 θ).prodMk hh)
  have hD : HasFDerivAt F D (v 0) := by
    rw [h₀]
    exact (hF.differential θ).hasFDerivAt
  have hf := hD.comp_hasDerivAt 0 hv
  have hX : HasDerivAt (fun t => (F (v t)).1) (D u).1 0 := X.hasFDerivAt.comp_hasDerivAt 0 hf
  have hA : HasDerivAt (fun t => (F (v t)).2.1) (D u).2.1 0 := A.hasFDerivAt.comp_hasDerivAt 0 hf
  have hH : HasDerivAt (fun t => (F (v t)).2.2) (D u).2.2 0 := H.hasFDerivAt.comp_hasDerivAt 0 hf
  have hProfile := (movingBarrierProfile_hasDerivAt (F (v 0)).1).comp 0 hX
  have hPhase := ((hl (F (v 0)).2.1).hasDerivAt).comp 0 hA
  have hGraph := hProfile.mul hPhase
  have hFX : (F (v 0)).1=0 := by rw [h₀,hF.orbit]
  have hFA : (F (v 0)).2.1=θ+α := by rw [h₀,hF.orbit]
  have hGraph' : HasDerivAt (fun t => movingBarrierProfile (F (v t)).1*l (F (v t)).2.1)
      ((D u).1*l (θ+α)) 0 := by
    simpa only [Function.comp_apply,hFX,hFA,mul_zero,Real.cos_zero,one_mul,movingBarrierProfile_zero,
      zero_mul,add_zero] using hGraph
  have hu : u=barrierHorizontalUnit+l θ • barrierHeightUnit := by
    simp [u,barrierHorizontalUnit,barrierHeightUnit,Prod.smul_mk,Prod.mk_add_mk,smul_eq_mul]
  have hx : (D u).1=movingBarrierMultiplier F θ := by
    rw [hu,map_add,map_smul]
    change (D barrierHorizontalUnit).1 + l θ*(D barrierHeightUnit).1 = _
    rw [hF.transverse θ,mul_zero,add_zero]
    rfl
  have hy : (D u).2.2=movingBarrierForcing F θ+l θ := by
    rw [hu,map_add,map_smul]
    change (D barrierHorizontalUnit).2.2 + l θ*(D barrierHeightUnit).2.2 = _
    rw [hF.neutral θ,mul_one]
    rfl
  have hh := hH.sub hGraph'
  rw [hx,hy] at hh
  convert hh using 1
  funext t
  simp only [shiftedFeedbackHeight,barrierShift,barrierUnshift,movingBarrierGraph,zero_add,Pi.sub_apply,v]

theorem CriticalBarrierAxis.bottom_double_zero {F : BarrierRealState→BarrierRealState} {α : ℝ}
    (hF : CriticalBarrierAxis F α) {l : ℝ→ℝ} (hl : Differentiable ℝ l)
    (hSlope : ∀ θ, movingBarrierMultiplier F θ*l (θ+α)=l θ+movingBarrierForcing F θ) (θ : ℝ) :
    shiftedFeedbackHeight F (movingBarrierGraph l) 0 θ 0=0 ∧
      HasDerivAt (fun x => shiftedFeedbackHeight F (movingBarrierGraph l) x θ 0) 0 0 := by
  refine ⟨hF.bottom_zero l θ,?_⟩
  apply (hF.bottom_hasDerivAt hl θ).congr_deriv
  rw [hSlope]
  ring

#print axioms CriticalBarrierAxis.bottom_hasDerivAt
#print axioms CriticalBarrierAxis.bottom_double_zero

end
end BasinCrisis
