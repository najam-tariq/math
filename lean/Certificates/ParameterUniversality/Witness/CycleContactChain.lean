import Witness.ContactTransferAlgebra
import Witness.FlipMultiplierCriterion

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter Function
open scoped Topology
noncomputable section

def periodTwoSlope (U : ℝ→ℝ→ℝ) (t x : ℝ) := deriv (U t) (U t x)*deriv (U t) x

variable {P : ℝ×ℝ→ℝ} {t x v : ℝ} {X : ℝ→ℝ}

private theorem space_eq (hp : ContDiff ℝ shapeSmoothOrder P) (t x : ℝ) :
    deriv (fun y => P (t,y)) x=planePartial (0,1) P (t,x) := by
  simpa only [iteratedDeriv_one,iterate_one] using spaceSlice_iteratedDeriv_eq_planePartial hp 1 t x

private theorem time_eq (hp : ContDiff ℝ shapeSmoothOrder P) (t x : ℝ) :
    deriv (fun s => P (s,x)) t=planePartial (1,0) P (t,x) := by
  simpa only [iteratedDeriv_one,iterate_one,timeDirection] using timeSlice_iteratedDeriv_eq_planePartial hp 1 t x

private theorem moving_value (hp : ContDiff ℝ shapeSmoothOrder P) (hX : HasDerivAt X v t) :
    let U := fun s y => P (s,y)
    HasDerivAt (fun s => U s (X s)) (timeVelocity U t (X t)+deriv (U t) (X t)*v) t := by
  intro U
  have h := (hp.differentiable (by simp [shapeSmoothOrder]) (t,X t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk hX)
  have he : ((1:ℝ),v)=(1,0)+v • (((0:ℝ),(1:ℝ))) := by ext <;> simp
  rw [he,map_add,map_smul] at h
  change HasDerivAt (fun s => P (s,X s))
    (deriv (fun s => P (s,X t)) t + deriv (fun y => P (t,y)) (X t)*v) t
  rw [time_eq hp,space_eq hp]
  simpa only [id_eq,planePartial,smul_eq_mul,mul_comm] using h

private theorem moving_derivative (hp : ContDiff ℝ shapeSmoothOrder P) (hX : HasDerivAt X v t) :
    let U := fun s y => P (s,y)
    HasDerivAt (fun s => deriv (U s) (X s))
      (deriv (timeVelocity U t) (X t)+deriv (deriv (U t)) (X t)*v) t := by
  intro U
  let Q := planePartial (0,1) P
  have hQ := planePartial_smooth hp (0,1)
  have hder (s : ℝ) : deriv (U s)=fun y => Q (s,y) := funext (space_eq hp s)
  have ht : timeVelocity U t=fun y => planePartial (1,0) P (t,y) := funext (time_eq hp t)
  simp only [hder,ht,space_eq (planePartial_smooth hp (1,0)),planePartial_commute hp (0,1) (1,0)]
  have h := moving_value hQ hX
  dsimp only [timeVelocity] at h
  rw [time_eq hQ] at h
  exact h

theorem implicit_multiplier_derivative (hp : ContDiff ℝ shapeSmoothOrder P)
    (hX : HasDerivAt X v t)
    (hfix : ∀ᶠ s in 𝓝 t, P (s,P (s,X s))=X s)
    (hflip : periodTwoSlope (fun s y => P (s,y)) t (X t)= -1) :
    HasDerivAt (fun s => periodTwoSlope (fun a y => P (a,y)) s (X s))
      (finiteContact (fun s y => P (s,y)) t (X t)) t := by
  let U := fun s y => P (s,y)
  let Y := fun s => U s (X s)
  let A := deriv (U t) (X t)
  let B := deriv (U t) (Y t)
  let V := timeVelocity U t
  have hY : HasDerivAt Y (V (X t)+A*v) t := moving_value hp hX
  have hZ : HasDerivAt (fun s => U s (Y s)) (V (Y t)+B*(V (X t)+A*v)) t :=
    moving_value hp hY
  have he := hX.unique (hZ.congr_of_eventuallyEq (show X =ᶠ[𝓝 t] (fun s => U s (Y s)) from hfix.mono fun _ he => he.symm))
  change B*A= -1 at hflip
  have hv : v=(1/2)*(V (Y t)+B*V (X t)) := by
    linarith only [he,congrArg (fun r => r*v) hflip]
  have hM := (moving_derivative hp hY).mul (moving_derivative hp hX)
  refine hM.congr_deriv ?_
  change (deriv V (Y t)+deriv (deriv (U t)) (Y t)*(V (X t)+A*v))*A+
    B*(deriv V (X t)+deriv (deriv (U t)) (X t)*v) =
    contactJet A B (deriv (deriv (U t)) (X t)) (deriv (deriv (U t)) (Y t))
      (V (X t)) (V (Y t)) (deriv V (X t)) (deriv V (Y t))
  rw [hv]
  unfold contactJet
  ring

#print axioms implicit_multiplier_derivative
end
end FeigenbaumTangency.LanfordFlipBox
