import Mathlib

namespace FeigenbaumSpatial

open Filter Set Function
open scoped Topology

def transition (a x : ℝ) : ℝ := 1-a*x^2
def core (a : ℝ) : Set ℝ := Icc (-a) 1

theorem transition_hasDerivAt (a x : ℝ) :
    HasDerivAt (transition a) (-2*a*x) x := by
  convert (hasDerivAt_const x (1:ℝ)).sub (((hasDerivAt_id x).pow 2).const_mul a) using 1
  simp only [id_eq]
  ring

theorem fixed_mem {a q : ℝ} (ha : 0<a) (ha' : a≤1/4)
    (hq : q∈Icc (0:ℝ) 1) (hf : transition a q=q) :
    1-a≤q ∧ q<1 := by
  have h0 : 0≤q := hq.1
  have h1 : q≤1 := hq.2
  have hs : q^2≤1 := by nlinarith [mul_nonneg h0 (sub_nonneg.mpr h1)]
  have hmul := mul_le_mul_of_nonneg_left hs ha.le
  have hfix : 1-a*q^2=q := hf
  have hl : 1-a≤q := by linarith
  have hpos : 0<q := by linarith
  have hp : 0<a*q^2 := mul_pos ha (sq_pos_of_pos hpos)
  exact ⟨hl,by linarith⟩

/-- Differentiating the exact tile identity at a fixed point forces a
stationary inverse, because the transition multiplier is not -a. -/
theorem fixed_inverse_stationary {a q : ℝ} {F : ℝ → ℝ}
    (ha : 0<a) (ha' : a≤1/4) (hq : q∈Icc (0:ℝ) 1) (hf : transition a q=q)
    (hscale : ∀ x∈Icc (0:ℝ) 1, F (transition a x)=(-a)*F x)
    (hF : DifferentiableAt ℝ F q) :
    F q=0 ∧ HasDerivAt F 0 q := by
  obtain ⟨hl,hr⟩ := fixed_mem ha ha' hq hf
  have hpos : 0<q := by linarith
  have hval : F q=(-a)*F q := by simpa only [hf] using hscale q hq
  have hy0 : F q=0 := by
    have hp : (1+a)*F q=0 := by linarith only [hval]
    exact (mul_eq_zero.mp hp).resolve_left (by positivity)
  have hloc : (fun x => (-a)*F x) =ᶠ[𝓝 q] (F ∘ transition a) := by
    filter_upwards [Icc_mem_nhds hpos hr] with x hx
    exact (hscale x hx).symm
  have h₁ := hF.hasDerivAt.comp_of_eq q (transition_hasDerivAt a q) hf.symm
  have h₂ := hF.hasDerivAt.const_mul (-a)
  have hd := (h₁.congr_of_eventuallyEq hloc).unique h₂
  have hm : (-2*a*q+a)*deriv F q=0 := by linarith only [hd]
  have hnon : -2*a*q+a≠0 := by
    have hq2 : 0<2*q-1 := by linarith
    have hp := mul_pos ha hq2
    nlinarith only [hp]
  have hz := (mul_eq_zero.mp hm).resolve_left hnon
  exact ⟨hy0,hz ▸ hF.hasDerivAt⟩

theorem transition_has_fixed_point {a : ℝ} (ha : 0<a) :
    ∃ q ∈ Icc (0:ℝ) 1, transition a q=q := by
  let f : ℝ → ℝ := fun x => transition a x-x
  have hcont : Continuous f := by unfold f transition; fun_prop
  have h0 : f 0=1 := by simp [f,transition]
  have h1 : f 1 = -a := by simp [f,transition]
  have he : (0:ℝ)∈Icc (f 1) (f 0) := by rw [h0,h1]; exact ⟨neg_nonpos.mpr ha.le,by norm_num⟩
  obtain ⟨q,hq,hf⟩ := intermediate_value_Icc' (by norm_num : (0:ℝ)≤1) hcont.continuousOn he
  exact ⟨q,hq,sub_eq_zero.mp hf⟩

/-- An exact quadratic tip composed with a stationary preimage does not
have a positive limiting quadratic drop there. The entire punctured
quadratic-drop quotient tends to zero. -/
theorem second_return_loses_quadratic_tip {a q : ℝ} {F : ℝ → ℝ}
    (ha : 0<a) (h₀ : F q=0) (hd : HasDerivAt F 0 q)
    (htip : ∀ x∈Icc (-a) a, F x=1-x^2/a) :
    Tendsto (fun x => (F (F q)-F (F x))/(x-q)^2) (𝓝[≠] q) (𝓝 0) := by
  have hs : Tendsto (fun x => F x/(x-q)) (𝓝[≠] q) (𝓝 0) := by
    have he : slope F q = fun x => F x/(x-q) := by
      funext x
      rw [slope_def_field,h₀,sub_zero]
    rw [← he]
    exact hasDerivAt_iff_tendsto_slope.mp hd
  have hp := (hs.pow 2).div_const a
  simp only [zero_pow (by decide : (2:ℕ)≠0),zero_div] at hp
  have ht₀ : F (F q)=1 := by rw [h₀,htip 0 ⟨by linarith,ha.le⟩]; simp
  have hclose : ∀ᶠ x in 𝓝 q, F x∈Icc (-a) a :=
    hd.continuousAt.tendsto (Icc_mem_nhds (by simpa [h₀] using (neg_lt_zero.mpr ha))
      (by simpa [h₀] using ha))
  apply hp.congr'
  filter_upwards [hclose.filter_mono nhdsWithin_le_nhds] with x hx
  rw [ht₀,htip (F x) hx]
  rw [show (1:ℝ)-(1-(F x)^2/a)=(F x)^2/a by ring,div_pow]
  exact div_right_comm _ _ _

#print axioms fixed_inverse_stationary
#print axioms second_return_loses_quadratic_tip

end FeigenbaumSpatial
