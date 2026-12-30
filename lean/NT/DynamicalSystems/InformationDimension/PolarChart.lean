import NT.DynamicalSystems.InformationDimension.GridGeometry

open Set Real MeasureTheory
open scoped Topology

namespace FOY
noncomputable section

def polarDomain : Set (ℝ × ℝ) := Ioi (-1:ℝ) ×ˢ Ico 0 1

def planePunctured : Set ℂ := {0}ᶜ

theorem annularPoint_norm_pos {x θ : ℝ} (hx : -1<x) :
    ‖annularPoint x θ‖ = 1+x := by
  rw [annularPoint,norm_mul,ray_norm,mul_one,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos (by linarith only [hx])]

theorem ray_period_one (y : ℝ) : ray (y+1) = ray y := by
  unfold ray
  apply Complex.exp_eq_exp_iff_exists_int.mpr
  refine ⟨1,?_⟩
  push_cast
  ring

theorem ray_injOn : InjOn ray (Ico (0:ℝ) 1) := by
  intro u hu v hv he
  unfold ray at he
  obtain ⟨k,hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp he
  have hh := congrArg Complex.im hk
  simp only [Complex.mul_im,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,
    Complex.I_re,Complex.I_im,Complex.intCast_re,Complex.intCast_im,
    add_zero,zero_mul,mul_zero,mul_one] at hh
  have hroot : (2*π)*(u-v)=(2*π)*(k:ℝ) := by
    calc
      _ = 2*π*u-(2*π*v) := by ring
      _ = _ := by
        rw [show (2*π*u:ℝ)=2*π*v+(k:ℝ)*(2*π) from by
          norm_num [Complex.mul_re, Complex.mul_im] at hh
          exact hh]
        ring
  have hdiff : u-v=(k:ℝ) := mul_left_cancel₀ (mul_pos (by norm_num) pi_pos).ne' hroot
  have hl : (-1:ℝ)<(k:ℝ) := by linarith only [hdiff,hu.1,hv.2]
  have hr : (k:ℝ)<1 := by linarith only [hdiff,hu.2,hv.1]
  have hl' : (-1:ℤ)<k := by exact_mod_cast hl
  have hr' : k<(1:ℤ) := by exact_mod_cast hr
  have hz : k=0 := by omega
  simp only [hz,Int.cast_zero] at hdiff
  linarith only [hdiff]

theorem polar_injOn : InjOn (fun z : ℝ × ℝ => annularPoint z.1 z.2) polarDomain := by
  intro u hu v hv he
  have hnorm := congrArg norm he
  rw [annularPoint_norm_pos hu.1,annularPoint_norm_pos hv.1] at hnorm
  have hx : u.1=v.1 := by linarith only [hnorm]
  apply Prod.ext hx
  apply ray_injOn hu.2 hv.2
  dsimp only [annularPoint] at he
  rw [hx] at he
  apply mul_left_cancel₀ (b := ray u.2) (c := ray v.2) _ he
  have hv' : -1 < v.1 := hv.1
  exact Complex.ofReal_ne_zero.mpr (by linarith only [hv'])

def normalizedAngle (z : ℂ) : ℝ :=
  if 0≤z.arg then z.arg/(2*π) else z.arg/(2*π)+1

theorem normalizedAngle_mem (z : ℂ) : normalizedAngle z ∈ Ico (0:ℝ) 1 := by
  have hp : 0<2*π := by positivity
  have ha := Complex.arg_le_pi z
  have hb := Complex.neg_pi_lt_arg z
  by_cases h : 0≤z.arg
  · rw [normalizedAngle,if_pos h]
    exact ⟨div_nonneg h hp.le,(div_lt_iff₀ hp).mpr (by linarith only [ha,pi_pos])⟩
  · rw [normalizedAngle,if_neg h]
    have hl : -1<z.arg/(2*π) := (lt_div_iff₀ hp).mpr (by linarith only [hb,pi_pos])
    have hr : z.arg/(2*π)<0 := div_neg_of_neg_of_pos (lt_of_not_ge h) hp
    exact ⟨by linarith only [hl], by linarith only [hr]⟩

theorem normalizedAngle_ray (z : ℂ) :
    ray (normalizedAngle z) = Complex.exp (z.arg*Complex.I) := by
  have h : ray (z.arg/(2*π)) = Complex.exp (z.arg*Complex.I) := by
    unfold ray
    rw [show (2*π*(z.arg/(2*π)):ℝ)=z.arg by field_simp [pi_pos.ne']]
  by_cases h' : 0≤z.arg
  · rw [normalizedAngle,if_pos h',h]
  · rw [normalizedAngle,if_neg h',ray_period_one,h]

def polarRead (z : ℂ) : ℝ × ℝ := (‖z‖-1,normalizedAngle z)

theorem polarRead_mem {z : ℂ} (hz : z≠0) : polarRead z ∈ polarDomain := by
  exact ⟨by change -1 < ‖z‖-1; linarith only [norm_pos_iff.mpr hz],normalizedAngle_mem z⟩

theorem polarRead_right (z : ℂ) : annularPoint (polarRead z).1 (polarRead z).2 = z := by
  unfold polarRead
  rw [annularPoint,normalizedAngle_ray]
  have he : (1+(‖z‖-1):ℝ)=‖z‖ := by ring
  change ((1+(‖z‖-1):ℝ):ℂ) * Complex.exp (z.arg*Complex.I) = z
  rw [he]
  exact Complex.norm_mul_exp_arg_mul_I z

theorem polarPoint_ne_zero {z : ℝ × ℝ} (hz : z ∈ polarDomain) :
    annularPoint z.1 z.2 ≠ 0 := by
  have hz' : -1 < z.1 := hz.1
  have h : 0<‖annularPoint z.1 z.2‖ := by rw [annularPoint_norm_pos hz']; linarith only [hz']
  exact norm_pos_iff.mp h

theorem polarRead_left {z : ℝ × ℝ} (hz : z ∈ polarDomain) :
    polarRead (annularPoint z.1 z.2) = z :=
  polar_injOn (polarRead_mem (polarPoint_ne_zero hz)) hz (polarRead_right _)

theorem normalizedAngle_measurable : Measurable normalizedAngle := by
  let A := {z : ℂ | 0≤z.arg}
  have hA : MeasurableSet A := measurableSet_le measurable_const Complex.measurable_arg
  exact (Complex.measurable_arg.div_const _).piecewise hA
    ((Complex.measurable_arg.div_const _).add_const _)

theorem polarRead_measurable : Measurable polarRead :=
  (continuous_norm.measurable.sub_const _).prodMk normalizedAngle_measurable

#print axioms polarRead_left
#print axioms polarRead_right

end
end FOY
