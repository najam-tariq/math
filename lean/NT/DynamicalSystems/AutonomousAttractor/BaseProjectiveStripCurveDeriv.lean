import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFirstHigherBaseWidth
import NT.DynamicalSystems.AutonomousAttractor.ResponseSectionSmoothLifts

namespace AutonomousStrange.BaseProjective

open Filter Function Set
open scoped Topology
noncomputable section

/-- Scalar derivative of a circle-valued curve in a local real lift
centered at the current value. The source parameter is real, so this
also applies while varying the twist. -/
def HasCircleDerivAt (F : ℝ → UnitAddCircle) (a t : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, g t=0 ∧ HasDerivAt g a t ∧
    ∀ᶠ s in 𝓝 t, F s=F t+(g s:UnitAddCircle)

theorem HasCircleDerivAt.of_real {f : ℝ→ℝ} {a t : ℝ} (h : HasDerivAt f a t) :
    HasCircleDerivAt (fun s => (f s:UnitAddCircle)) a t := by
  refine ⟨fun s => f s-f t,sub_self _,h.sub_const _,Eventually.of_forall (fun s => ?_)⟩
  rw [AddCircle.coe_sub]
  abel

theorem HasCircleDerivAt.const (t : ℝ) (x : UnitAddCircle) :
    HasCircleDerivAt (fun _ => x) 0 t := by
  exact ⟨fun _ => 0,rfl,hasDerivAt_const t _,Eventually.of_forall (by simp)⟩

theorem HasCircleDerivAt.add {F G : ℝ→UnitAddCircle} {a b t : ℝ}
    (hF : HasCircleDerivAt F a t) (hG : HasCircleDerivAt G b t) :
    HasCircleDerivAt (fun s => F s+G s) (a+b) t := by
  obtain ⟨u,hu,hu',huEq⟩ := hF
  obtain ⟨v,hv,hv',hvEq⟩ := hG
  refine ⟨fun s => u s+v s,by change u t+v t=0; rw [hu,hv,add_zero],hu'.add hv',?_⟩
  filter_upwards [huEq,hvEq] with s hs ht
  rw [hs,ht,AddCircle.coe_add]
  abel

theorem HasCircleDerivAt.sub {F G : ℝ→UnitAddCircle} {a b t : ℝ}
    (hF : HasCircleDerivAt F a t) (hG : HasCircleDerivAt G b t) :
    HasCircleDerivAt (fun s => F s-G s) (a-b) t := by
  obtain ⟨u,hu,hu',huEq⟩ := hF
  obtain ⟨v,hv,hv',hvEq⟩ := hG
  refine ⟨fun s => u s-v s,by change u t-v t=0; rw [hu,hv,sub_self],hu'.sub hv',?_⟩
  filter_upwards [huEq,hvEq] with s hs ht
  rw [hs,ht,AddCircle.coe_sub]
  abel

theorem HasCircleDerivAt.comp_angular {F : UnitAddCircle→UnitAddCircle}
    {G : ℝ→UnitAddCircle} {x a b t : ℝ} (hx : G t=(x:UnitAddCircle))
    (hF : HasAngularDerivAt F x b) (hG : HasCircleDerivAt G a t) :
    HasCircleDerivAt (fun s => F (G s)) (b*a) t := by
  obtain ⟨u,hu,hu',huEq⟩ := hF
  obtain ⟨v,hv,hv',hvEq⟩ := hG
  let q (s : ℝ) := x+v s
  have hqt : q t=x := by simp [q,hv]
  have hq : HasDerivAt q a t := hv'.const_add x
  have hq' : Tendsto q (𝓝 t) (𝓝 x) := hqt ▸ hq.continuousAt
  refine ⟨fun s => u (q s),by change u (q t)=0; rw [hqt,hu],hu'.comp_of_eq t hq hqt.symm,?_⟩
  filter_upwards [hvEq,hq'.eventually huEq] with s hs hs'
  have he : G s=(q s:UnitAddCircle) := by
    change G s=((x+v s:ℝ):UnitAddCircle)
    rw [hs,hx,AddCircle.coe_add]
  rw [he,hx]
  exact hs'

/-- Recover the real derivative of a continuous lift of a circle curve,
without imposing a branch convention on the derivative witness. -/
theorem HasCircleDerivAt.of_continuous_lift {F : ℝ→UnitAddCircle} {f : ℝ→ℝ} {a t : ℝ}
    (hF : HasCircleDerivAt F a t) (hf : ContinuousAt f t)
    (hEq : ∀ᶠ s in 𝓝 t, F s=(f s:UnitAddCircle)) : HasDerivAt f a t := by
  obtain ⟨g,hg₀,hg,hgEq⟩ := hF
  have ht := hEq.self_of_nhds
  have hsmall : ∀ᶠ s in 𝓝 t, |f s-(f t+g s)| < 1 :=
    (hf.sub (hg.continuousAt.const_add _)).abs.eventually (gt_mem_nhds (by simp [hg₀]))
  have hreal : (fun s => f t+g s) =ᶠ[𝓝 t] f := by
    filter_upwards [hEq,hgEq,hsmall] with s hs hs' hlt
    have hc : (f s:UnitAddCircle)=((f t+g s:ℝ):UnitAddCircle) := by
      rw [← hs,hs',ht,AddCircle.coe_add]
    have hz : ((f s-(f t+g s):ℝ):UnitAddCircle)=0 := by rw [AddCircle.coe_sub,hc,sub_self]
    obtain ⟨k,hk⟩ := (AddCircle.coe_eq_zero_iff (p := (1:ℝ))).mp hz
    have hval : (k:ℝ)=f s-(f t+g s) := by simpa only [zsmul_eq_mul,mul_one] using hk
    have hk₀ : |k| < 1 := by exact_mod_cast (show |(k:ℝ)| < 1 from hval.symm ▸ hlt)
    have hkz : k=0 := by
      have hcmp := abs_lt.mp hk₀
      omega
    rw [hkz,Int.cast_zero] at hval
    exact sub_eq_zero.mp hval.symm |>.symm
  exact (hg.const_add _).congr_of_eventuallyEq hreal.symm

theorem HasCircleDerivAt.continuousAt {F : ℝ→UnitAddCircle} {a t : ℝ}
    (hF : HasCircleDerivAt F a t) : ContinuousAt F t := by
  obtain ⟨g,hg₀,hg,hgEq⟩ := hF
  have hc : ContinuousAt (fun s => F t+(g s:UnitAddCircle)) t :=
    continuousAt_const.add ((AddCircle.continuous_mk' (1:ℝ)).continuousAt.comp hg.continuousAt)
  have hh : Tendsto (fun s => F t+(g s:UnitAddCircle)) (𝓝 t) (𝓝 (F t+(g t:UnitAddCircle))) := hc
  have he : F t+(g t:UnitAddCircle)=F t := by simp [hg₀]
  rw [he] at hh
  have hgEq' : F =ᶠ[𝓝 t] (fun s => F t+(g s:UnitAddCircle)) := hgEq
  exact hh.congr' hgEq'.symm

theorem HasCircleDerivAt.smallAngleLift {F : ℝ→UnitAddCircle} {a t : ℝ}
    (hF : HasCircleDerivAt F a t) (hsmall : dist (F t) 0 < 1/4) :
    HasDerivAt (fun s => smallAngleLift (F s)) a t := by
  have hc := hF.continuousAt
  apply hF.of_continuous_lift (smallAngleLift_continuous.continuousAt.comp hc)
  have hc' : ContinuousAt (fun s => dist (F s) 0) t := hc.dist continuousAt_const
  filter_upwards [hc'.eventually (gt_mem_nhds hsmall)] with s hs
  exact (smallAngleLift_exact hs le_rfl).1.symm

def stretchJacobian (a : Pos) (x : ℝ) : ℝ :=
  fiberJacobian (pureStretchParam a) 0 1 x

theorem stretchJacobian_pos (a : Pos) (x : ℝ) : 0 < stretchJacobian a x :=
  fiberJacobian_pos _ _ _ _

theorem stretch_angularDeriv (a : Pos) (x : ℝ) : HasAngularDerivAt (stretch a) x (stretchJacobian a x) := by
  have h : iterFiber (pureStretchParam a) 0 1=stretch a := funext (pureStretch_fiber a)
  simpa only [h,stretchJacobian] using fiberJacobian_hasAngularDeriv (pureStretchParam a) 0 1 x

theorem inverse_stretchJacobian (a : Pos) {x y : ℝ}
    (hy : (stretch a).symm (y:UnitAddCircle)=(x:UnitAddCircle)) :
    stretchJacobian (reciprocalPos a) y=(stretchJacobian a x)⁻¹ := by
  have hx : stretch (reciprocalPos a) (y:UnitAddCircle)=(x:UnitAddCircle) := by
    rwa [← stretch_inverse_point]
  have h := (stretch_angularDeriv a x).comp hx (stretch_angularDeriv (reciprocalPos a) y)
  have he : (stretch a : UnitAddCircle→UnitAddCircle) ∘ stretch (reciprocalPos a) = id := by
    funext z
    change stretch a (stretch (reciprocalPos a) z)=z
    rw [← stretch_inverse_point,(stretch a).apply_symm_apply]
  rw [he] at h
  have hId : HasAngularDerivAt id y 1 := by
    exact HasCircleDerivAt.of_real (hasDerivAt_id y)
  have hm := h.unique hId
  apply mul_left_cancel₀ (stretchJacobian_pos a x).ne'
  rw [hm,mul_inv_cancel₀ (stretchJacobian_pos a x).ne']

def curveKick (r τ : ℝ→ℝ) (s : ℝ) : ℝ :=
  BaseSine.sine (r s:UnitAddCircle)+τ s

theorem curveKick_deriv {r τ : ℝ→ℝ} {dr dτ t : ℝ}
    (hr : HasDerivAt r dr t) (hτ : HasDerivAt τ dτ t) :
    HasDerivAt (curveKick r τ) (BaseSine.slope (r t:UnitAddCircle)*dr+dτ) t :=
  ((BaseSine.slope_is_derivative (r t)).comp t hr).add hτ

/-- Exact chain rule for the real phase and twist paths through one
forward fiber step of the displayed map. -/
theorem firstFiberForward_curve_deriv (α : ℝ) (a : Pos) {r τ : ℝ→ℝ}
    {G : ℝ→UnitAddCircle} {t dr dτ v x : ℝ}
    (hr : HasDerivAt r dr t) (hτ : HasDerivAt τ dτ t)
    (hG : HasCircleDerivAt G v t) (hx : G t=(x:UnitAddCircle)) :
    HasCircleDerivAt (fun s => fiberForward (α,a,τ s) (r s:UnitAddCircle) (G s))
      (stretchJacobian a x*v+(BaseSine.slope (r t:UnitAddCircle)*dr+dτ)) t := by
  have hS := (stretch_angularDeriv a x)
  have h := (HasCircleDerivAt.comp_angular hx hS hG).add
    (HasCircleDerivAt.of_real (curveKick_deriv hr hτ))
  simpa only [fiberForward,curveKick,BaseSine.forcing,AddCircle.coe_add,add_assoc] using h

/-- Exact chain rule for one inverse step. The angular multiplier
is the reciprocal of the forward multiplier at the recovered point. -/
theorem firstFiberBackward_curve_deriv (α : ℝ) (a : Pos) {r τ : ℝ→ℝ}
    {G : ℝ→UnitAddCircle} {t dr dτ v x : ℝ}
    (hr : HasDerivAt r dr t) (hτ : HasDerivAt τ dτ t)
    (hG : HasCircleDerivAt G v t)
    (hx : fiberBackward (α,a,τ t) (r t:UnitAddCircle) (G t)=(x:UnitAddCircle)) :
    HasCircleDerivAt (fun s => fiberBackward (α,a,τ s) (r s:UnitAddCircle) (G s))
      ((stretchJacobian a x)⁻¹*(v-(BaseSine.slope (r t:UnitAddCircle)*dr+dτ))) t := by
  let H (s : ℝ) := G s-(curveKick r τ s:UnitAddCircle)
  have hH : HasCircleDerivAt H (v-(BaseSine.slope (r t:UnitAddCircle)*dr+dτ)) t :=
    hG.sub (HasCircleDerivAt.of_real (curveKick_deriv hr hτ))
  obtain ⟨y,hy⟩ := QuotientAddGroup.mk_surjective (H t)
  have he (s : ℝ) : (stretch a).symm (H s)=fiberBackward (α,a,τ s) (r s:UnitAddCircle) (G s) := by
    unfold H fiberBackward curveKick BaseSine.forcing
    rw [AddCircle.coe_add]
    congr 1
    abel
  have hy' : (stretch a).symm (y:UnitAddCircle)=(x:UnitAddCircle) := by rw [hy,he,hx]
  have hh := HasCircleDerivAt.comp_angular hy.symm (stretch_angularDeriv (reciprocalPos a) y) hH
  rw [inverse_stretchJacobian a hy'] at hh
  simpa only [← stretch_inverse_point,he] using hh

#print axioms HasCircleDerivAt.of_continuous_lift
#print axioms inverse_stretchJacobian
#print axioms firstFiberForward_curve_deriv
#print axioms firstFiberBackward_curve_deriv

end
end AutonomousStrange.BaseProjective
