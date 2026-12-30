import Witness.UniformDerivativeTransfer
import Witness.LanfordFiniteSuffixCurvature

namespace FeigenbaumTangency.LanfordFlipBox
open Set Filter Function
open scoped Topology
noncomputable section

def timeVelocity (U : ℝ→ℝ→ℝ) (t x : ℝ) := deriv (fun s => U s x) t

def LiftBudget (U : ℝ→ℝ→ℝ) (M t : ℝ) : Prop :=
  ∃ P, OldSmoothReturnLift P U t ∧ OldReturnTimeBudget P t M

variable {U : ℝ→ℝ→ℝ} {M t : ℝ}

private theorem cap_of_smooth {f g : ℝ→ℝ} {x : ℝ}
    (h : ContDiff ℝ shapeSmoothOrder f)
    (hj : FiniteJetBound 2 f (Icc (-1:ℝ) 1) M)
    (hx : x∈Ioo (-1:ℝ) 1) (he : f =ᶠ[𝓝 x] g) :
    DifferentiableAt ℝ g x ∧ DifferentiableAt ℝ (deriv g) x ∧
      |deriv (deriv g) x|≤M ∧ |deriv g x|≤M := by
  have h' := (contDiff_infty_iff_deriv.mp h).2
  have hh := hj 2 le_rfl x (Ioo_subset_Icc_self hx)
  have h1 := hj 1 (by decide) x (Ioo_subset_Icc_self hx)
  rw [show (2:ℕ)=1+1 by decide,iteratedDeriv_succ,iteratedDeriv_one,he.deriv.deriv_eq] at hh
  rw [iteratedDeriv_one,he.deriv_eq] at h1
  exact ⟨(h.differentiable (by simp [shapeSmoothOrder]) x).congr_of_eventuallyEq he.symm,
    (h'.differentiable (by simp) x).congr_of_eventuallyEq he.deriv.symm,hh,h1⟩

theorem LiftBudget.space (h : LiftBudget U M t) :
    CurvatureCap (deriv (U t)) (Ioo (-1:ℝ) 1) M ∧
    CurvatureCap (timeVelocity U t) (Ioo (-1:ℝ) 1) M ∧
    ∀ x∈Ioo (-1:ℝ) 1, |deriv (timeVelocity U t) x|≤M := by
  obtain ⟨P,hP,hB⟩ := h
  have hm : ContDiff ℝ shapeSmoothOrder (fun x => P (t,x)) :=
    hP.smooth.comp (contDiff_const.prodMk contDiff_id)
  have hv : ContDiff ℝ shapeSmoothOrder (fun x => deriv (fun s => P (s,x)) t) := by
    simpa only [iteratedDeriv_one] using timeSlice_deriv_smooth_in_space hP.smooth 1 t
  have hs (x : ℝ) (hx : x∈Ioo (-1:ℝ) 1) :
      (fun y => deriv (fun s => P (s,y)) t) =ᶠ[𝓝 x] timeVelocity U t := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
    exact (show (fun s => P (s,y)) =ᶠ[𝓝 t] fun s => U s y from
      hP.agrees.mono fun s he => he hy).deriv_eq
  have hvel (x : ℝ) (hx : x∈Ioo (-1:ℝ) 1) :=
    cap_of_smooth hv hB.velocity hx (hs x hx)
  refine ⟨?_,fun x hx => ⟨(hvel x hx).1,(hvel x hx).2.1,(hvel x hx).2.2.1⟩,
    fun x hx => (hvel x hx).2.2.2⟩
  intro x hx
  have he : (fun y => P (t,y)) =ᶠ[𝓝 x] U t :=
    Eventually.mono (Icc_mem_nhds hx.1 hx.2) (fun y hy => hP.agrees.self_of_nhds hy)
  have hh := cap_of_smooth (contDiff_infty_iff_deriv.mp hm).2 hB.map.derivative hx he.deriv
  exact ⟨hh.1,hh.2.1,hh.2.2.1⟩

theorem time_cap_of_lifts {I : Set ℝ} (h : ∀ t∈I, LiftBudget U M t)
    {x : ℝ} (hx : x∈Icc (-1:ℝ) 1) :
    CurvatureCap (fun s => U s x) I M := by
  intro t ht
  obtain ⟨P,hP,hB⟩ := h t ht
  have he : (fun s => P (s,x)) =ᶠ[𝓝 t] fun s => U s x := hP.agrees.mono fun _ h => h hx
  have hc : ContDiff ℝ shapeSmoothOrder (fun s => P (s,x)) :=
    hP.smooth.comp (contDiff_id.prodMk contDiff_const)
  have hd := (contDiff_infty_iff_deriv.mp hc).2
  have hh := hB.acceleration 0 le_rfl x hx
  rw [iteratedDeriv_zero,he.deriv.deriv_eq] at hh
  exact ⟨(hc.differentiable (by simp [shapeSmoothOrder]) t).congr_of_eventuallyEq he.symm,
    (hd.differentiable (by simp) t).congr_of_eventuallyEq he.deriv.symm,hh⟩

#print axioms LiftBudget.space
#print axioms time_cap_of_lifts
end
end FeigenbaumTangency.LanfordFlipBox
