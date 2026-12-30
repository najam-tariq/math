import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveSplitSelection
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveSelection
import Mathlib.Analysis.Normed.Operator.NNNorm
import Mathlib.Analysis.Normed.Module.Normalize

namespace AutonomousStrange.BaseProjective

open Filter Function Set
open scoped Topology

noncomputable section

def planePerp (v : ℂ) : ℂ := Complex.I*v

def planeDot (v w : ℂ) : ℝ := v.re*w.re+v.im*w.im

theorem norm_planePerp (v : ℂ) : ‖planePerp v‖=‖v‖ := by
  simp [planePerp,Complex.norm_I]

theorem wedge_planePerp (v : ℂ) : wedge v (planePerp v)=‖v‖^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp only [wedge,planePerp,Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,
    zero_mul,one_mul,zero_sub,zero_add]
  ring

theorem wedge_real_smul_right (v w : ℂ) (t : ℝ) : wedge v (t • w)=t*wedge v w := by
  simp only [wedge,Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]
  ring

theorem wedge_dot_sq (v w : ℂ) : (wedge v w)^2+(planeDot v w)^2=(‖v‖*‖w‖)^2 := by
  rw [mul_pow,Complex.sq_norm,Complex.sq_norm,Complex.normSq_apply,Complex.normSq_apply]
  unfold wedge planeDot
  ring

theorem abs_wedge_le_norm_mul (v w : ℂ) : |wedge v w|≤‖v‖*‖w‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [sq_abs]
  nlinarith only [wedge_dot_sq v w,sq_nonneg (planeDot v w)]

theorem abs_planeDot_le_norm_mul (v w : ℂ) : |planeDot v w|≤‖v‖*‖w‖ := by
  apply le_of_sq_le_sq _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  rw [sq_abs]
  nlinarith only [wedge_dot_sq v w,sq_nonneg (wedge v w)]

theorem plane_decompose_unit {v : ℂ} (hv : ‖v‖=1) (w : ℂ) :
    w=planeDot v w • v + wedge v w • planePerp v := by
  have hs := Complex.sq_norm v
  rw [hv,one_pow,Complex.normSq_apply] at hs
  apply Complex.ext <;>
    simp only [Complex.add_re,Complex.add_im,Complex.real_smul,Complex.mul_re,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im,
      zero_mul,one_mul,zero_sub,sub_zero,zero_add,planePerp,planeDot,wedge]
  · linear_combination w.re*hs
  · linear_combination w.im*hs

theorem norm_real_smul_plane (t : ℝ) (z : ℂ) : ‖t • z‖=|t| *‖z‖ := by
  simp [Complex.real_smul,Complex.norm_real,Real.norm_eq_abs]

theorem norm_normalized_perp {v : ℂ} (hv : v≠0) :
    ‖‖v‖⁻¹ • planePerp v‖=1 := by
  rw [norm_real_smul_plane,abs_of_nonneg (by positivity),norm_planePerp,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]

theorem wedge_normalized_perp {v : ℂ} (hv : v≠0) :
    wedge v (‖v‖⁻¹ • planePerp v)=‖v‖ := by
  rw [wedge_real_smul_right,wedge_planePerp,pow_two,← mul_assoc,
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv),one_mul]

/-- Every area-preserving real plane map stretches no vector by less than
the reciprocal of its operator norm. This follows by testing the area
against the normalized perpendicular. -/
theorem plane_area_norm_lower (A : ℂ →L[ℝ] ℂ)
    (hA : ∀ v w, wedge (A v) (A w)=wedge v w) (v : ℂ) :
    ‖v‖≤‖A‖*‖A v‖ := by
  by_cases h : v=0
  · simp [h]
  · let w := ‖v‖⁻¹ • planePerp v
    have hw : ‖w‖=1 := norm_normalized_perp h
    have he : wedge v w=‖v‖ := wedge_normalized_perp h
    have hq := abs_wedge_le_norm_mul (A v) (A w)
    rw [hA,he,abs_of_nonneg (norm_nonneg _)] at hq
    have hb := A.le_opNorm w
    rw [hw,mul_one] at hb
    exact hq.trans (by rw [mul_comm ‖A‖]; exact mul_le_mul_of_nonneg_left hb (norm_nonneg _))

theorem plane_area_opNorm_pos (A : ℂ →L[ℝ] ℂ)
    (hA : ∀ v w, wedge (A v) (A w)=wedge v w) : 0<‖A‖ := by
  by_contra! h
  have h0 : ‖A‖=0 := le_antisymm h (norm_nonneg _)
  have he := plane_area_norm_lower A hA 1
  norm_num [h0] at he

theorem plane_area_surjective (A : ℂ →L[ℝ] ℂ)
    (hA : ∀ v w, wedge (A v) (A w)=wedge v w) : Surjective A := by
  change Surjective A.toLinearMap
  apply LinearMap.injective_iff_surjective.mp
  intro v w h
  have hc := plane_area_norm_lower A hA (v-w)
  have he : A (v-w)=0 := by rw [map_sub]; exact sub_eq_zero.mpr h
  rw [he,norm_zero,mul_zero] at hc
  exact sub_eq_zero.mp (norm_eq_zero.mp (le_antisymm hc (norm_nonneg _)))

theorem plane_opNorm_attained (A : ℂ →L[ℝ] ℂ) :
    ∃ v : ℂ, ‖v‖=1 ∧ ‖A v‖=‖A‖ := by
  obtain ⟨v,hv,hMax⟩ := (isCompact_sphere (0:ℂ) 1).exists_isMaxOn
    ⟨1,mem_sphere_zero_iff_norm.2 norm_one⟩ A.continuous.norm.continuousOn
  have hEq := mem_sphere_zero_iff_norm.1 hv
  refine ⟨v,hEq,le_antisymm (by simpa only [hEq,mul_one] using A.le_opNorm v) ?_⟩
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (norm_nonneg _)
  intro x hx
  exact hMax (mem_sphere_zero_iff_norm.2 hx)

/-- The least unit stretch is exactly the reciprocal operator norm
for a real area-preserving plane map. -/
theorem plane_area_min_unit_stretch (A : ℂ →L[ℝ] ℂ)
    (hA : ∀ v w, wedge (A v) (A w)=wedge v w) :
    ∃ u : ℂ, ‖u‖=1 ∧ ‖A u‖=‖A‖⁻¹ := by
  obtain ⟨v,hv,hMax⟩ := plane_opNorm_attained A
  have hp := plane_area_opNorm_pos A hA
  have hvA : A v≠0 := norm_ne_zero_iff.mp (hMax.trans_ne hp.ne')
  let y := ‖A v‖⁻¹ • planePerp (A v)
  have hy : ‖y‖=1 := norm_normalized_perp hvA
  obtain ⟨w,hw⟩ := plane_area_surjective A hA y
  have hAw : ‖A w‖=1 := hw ▸ hy
  have hwNorm : ‖w‖=‖A‖ := by
    refine le_antisymm (by simpa only [hAw,mul_one] using plane_area_norm_lower A hA w) ?_
    have he : wedge v w=‖A‖ := by
      rw [← hA,hw]
      exact (wedge_normalized_perp hvA).trans hMax
    have h := abs_wedge_le_norm_mul v w
    rwa [he,abs_of_nonneg (norm_nonneg _),hv,one_mul] at h
  refine ⟨‖w‖⁻¹ • w, ?_, ?_⟩
  · rw [norm_real_smul_plane,abs_of_nonneg (by positivity),hwNorm,inv_mul_cancel₀ hp.ne']
  · rw [map_smul,norm_real_smul_plane,abs_of_nonneg (by positivity),hAw,hwNorm,mul_one]

/-- On unit representatives the wedge is at most π times the projective
distance. The estimate is unchanged by either choice of sign. -/
theorem abs_wedge_le_pi_dist {v w : ℂ} (hv : ‖v‖=1) (hw : ‖w‖=1)
    (hv' : v≠0) (hw' : w≠0) :
    |wedge v w|≤Real.pi*dist (circleLine v hv') (circleLine w hw') := by
  have he := phaseCircle_chord_upper (circleLine v hv') (circleLine w hw')
  rw [phaseCircle_line,phaseCircle_line,lineUnit_chord,hv,hw,mul_one,div_one] at he
  linarith only [he]

#print axioms plane_area_min_unit_stretch
#print axioms plane_area_norm_lower
#print axioms abs_wedge_le_pi_dist

end
end AutonomousStrange.BaseProjective
