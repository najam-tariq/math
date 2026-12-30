import NT.DynamicalSystems.AutonomousAttractor.PlaneAreaNorm

namespace AutonomousStrange.BaseProjective

open Filter Function Set
open scoped Topology
noncomputable section

def leastStretchUnit (A : ℂ →L[ℝ] ℂ)
    (hA : ∀ v w, wedge (A v) (A w)=wedge v w) : ℂ :=
  (plane_area_min_unit_stretch A hA).choose

theorem leastStretchUnit_norm (A : ℂ →L[ℝ] ℂ)
    (hA : ∀ v w, wedge (A v) (A w)=wedge v w) :
    ‖leastStretchUnit A hA‖=1 :=
  (plane_area_min_unit_stretch A hA).choose_spec.1

theorem leastStretchUnit_ne (A : ℂ →L[ℝ] ℂ)
    (hA : ∀ v w, wedge (A v) (A w)=wedge v w) :
    leastStretchUnit A hA≠0 :=
  norm_ne_zero_iff.mp ((leastStretchUnit_norm A hA).trans_ne one_ne_zero)

theorem leastStretchUnit_image_norm (A : ℂ →L[ℝ] ℂ)
    (hA : ∀ v w, wedge (A v) (A w)=wedge v w) :
    ‖A (leastStretchUnit A hA)‖=‖A‖⁻¹ :=
  (plane_area_min_unit_stretch A hA).choose_spec.2

def leastStretchLine (A : ℂ →L[ℝ] ℂ)
    (hA : ∀ v w, wedge (A v) (A w)=wedge v w) : UnitAddCircle :=
  circleLine (leastStretchUnit A hA) (leastStretchUnit_ne A hA)

/-- One more bounded area-preserving step rotates the previous least
stretch line by at most the reciprocal product of the two accumulated
operator norms, times half the step bound. -/
theorem leastStretchLine_step (A B : ℂ →L[ℝ] ℂ)
    (hA : ∀ v w, wedge (A v) (A w)=wedge v w)
    (hB : ∀ v w, wedge (B v) (B w)=wedge v w)
    (hBA : ∀ v w, wedge ((B.comp A) v) ((B.comp A) w)=wedge v w)
    {K : ℝ} (hK : ‖B‖≤K) :
    dist (leastStretchLine A hA) (leastStretchLine (B.comp A) hBA)≤
      K/(2*(‖A‖*‖B.comp A‖)) := by
  let u := leastStretchUnit A hA
  let v := leastStretchUnit (B.comp A) hBA
  have hu : ‖u‖=1 := leastStretchUnit_norm _ _
  have hv : ‖v‖=1 := leastStretchUnit_norm _ _
  have huA : ‖A u‖=‖A‖⁻¹ := leastStretchUnit_image_norm _ _
  have hvBA : ‖B (A v)‖=‖B.comp A‖⁻¹ := leastStretchUnit_image_norm (B.comp A) hBA
  have hvA : ‖A v‖≤K*‖B.comp A‖⁻¹ := by
    have hb := plane_area_norm_lower B hB (A v)
    rw [hvBA] at hb
    exact hb.trans (mul_le_mul_of_nonneg_right hK (inv_nonneg.mpr (norm_nonneg _)))
  have hW := abs_wedge_le_norm_mul (A u) (A v)
  rw [hA,huA] at hW
  have h₂ := circleLine_dist_le u v (leastStretchUnit_ne _ _) (leastStretchUnit_ne _ _)
  rw [hu,hv,mul_one,div_one] at h₂
  change dist (leastStretchLine A hA) (leastStretchLine (B.comp A) hBA)≤|wedge u v|/2 at h₂
  calc
    _ ≤ |wedge u v|/2 := h₂
    _ ≤ (‖A‖⁻¹*(K*‖B.comp A‖⁻¹))/2 :=
      div_le_div_of_nonneg_right (hW.trans
        (mul_le_mul_of_nonneg_left hvA (inv_nonneg.mpr (norm_nonneg _)))) (by norm_num)
    _ = _ := by
      rw [div_eq_mul_inv,div_eq_mul_inv,mul_inv,mul_inv]
      ring

/-- An arbitrary unit line near the least stretch line gains at most
operator norm times projective error, in addition to the least stretch. -/
theorem norm_apply_le_of_leastStretchLine (A : ℂ →L[ℝ] ℂ)
    (hA : ∀ v w, wedge (A v) (A w)=wedge v w) {w : ℂ} (hw : ‖w‖=1) (hw' : w≠0) :
    ‖A w‖≤‖A‖⁻¹+
      Real.pi*dist (leastStretchLine A hA) (circleLine w hw')*‖A‖ := by
  let v := leastStretchUnit A hA
  have hv : ‖v‖=1 := leastStretchUnit_norm _ _
  have hv' : v≠0 := leastStretchUnit_ne _ _
  have hV : ‖A v‖=‖A‖⁻¹ := leastStretchUnit_image_norm _ _
  have hp : ‖A (planePerp v)‖≤‖A‖ := by
    simpa only [norm_planePerp,hv,mul_one] using A.le_opNorm (planePerp v)
  have hD : |planeDot v w|≤1 := by
    simpa only [hv,hw,mul_one] using abs_planeDot_le_norm_mul v w
  have hW := abs_wedge_le_pi_dist hv hw hv' hw'
  have hh : ‖A w‖≤|planeDot v w| *‖A v‖+|wedge v w| *‖A (planePerp v)‖ := by
    conv_lhs => rw [plane_decompose_unit hv w,map_add,map_smul,map_smul]
    simpa only [norm_real_smul_plane] using
      norm_add_le (planeDot v w • A v) (wedge v w • A (planePerp v))
  rw [hV] at hh
  refine hh.trans (add_le_add ?_ ?_)
  · exact mul_le_of_le_one_left (inv_nonneg.mpr (norm_nonneg _)) hD
  · exact mul_le_mul hW hp (norm_nonneg _) (by positivity)

#print axioms leastStretchLine_step
#print axioms norm_apply_le_of_leastStretchLine

end
end AutonomousStrange.BaseProjective
