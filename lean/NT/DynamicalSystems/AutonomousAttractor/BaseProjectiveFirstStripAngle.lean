import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveFirstHigherRegion
import Mathlib.Analysis.Real.Pi.Bounds

namespace AutonomousStrange.BaseProjective

open Set
noncomputable section

def firstStripAngleSize (b : ℝ) : ℝ := (b⁻¹)^3/2

def smallAngleLift (x : UnitAddCircle) : ℝ := sineInverse (BaseSine.sine x)

theorem smallAngleLift_continuous : Continuous smallAngleLift := by
  obtain ⟨L,hL⟩ := circleTest_lipschitz true
  exact (Real.continuous_arcsin.comp hL.continuous).div_const _

theorem smallAngleLift_exact {x : UnitAddCircle} {d : ℝ} (hd : d < 1/4)
    (hx : dist x 0 ≤ d) : (smallAngleLift x:UnitAddCircle)=x ∧ |smallAngleLift x| ≤ d := by
  have hu : x∈((↑) : ℝ→UnitAddCircle) '' Icc (-1/2:ℝ) (-1/2+1) := by
    rw [AddCircle.coe_image_Icc_eq]
    exact mem_univ _
  obtain ⟨u,hu,rfl⟩ := hu
  have ha : |u| ≤ 1/2 := abs_le.mpr ⟨by linarith [hu.1],by linarith [hu.2]⟩
  have he : ‖(u:UnitAddCircle)‖=|u| := (AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr (by simpa using ha)
  rw [dist_zero_right,he] at hx
  have h₁ : -(Real.pi/2) ≤ 2*Real.pi*u := by
    have ht : -(1/4:ℝ) ≤ u := (abs_lt.mp (hx.trans_lt hd)).1.le
    nlinarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*Real.pi by positivity)]
  have h₂ : 2*Real.pi*u ≤ Real.pi/2 := by
    have ht : u ≤ (1/4:ℝ) := (abs_lt.mp (hx.trans_lt hd)).2.le
    nlinarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ 2*Real.pi by positivity)]
  have hs : smallAngleLift (u:UnitAddCircle)=u := by
    rw [smallAngleLift,BaseSine.sine_coe,sineInverse,Real.arcsin_sin h₁ h₂]
    exact mul_div_cancel_left₀ _ (by positivity)
  rw [hs]
  exact ⟨rfl,hx⟩

theorem firstExpanding_dist_zero (b : ℝ) (hb : 0 < b) {x : UnitAddCircle}
    (hx : x∈firstExpanding b) : dist x 0 ≤ firstStripAngleSize b := by
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk_surjective x
  change verticalWeight (u:UnitAddCircle) ≤ (b⁻¹)^6 at hx
  rw [verticalWeight_coe,show (b⁻¹)^6=((b⁻¹)^3)^2 by ring] at hx
  have hs := sq_le_sq.mp hx
  rw [abs_of_nonneg (by positivity : 0 ≤ (b⁻¹)^3)] at hs
  have h := circleLine_dist_le (unitVector u) (unitVector 0) (unitVector_ne _) (unitVector_ne _)
  have hw : wedge (unitVector u) (unitVector 0)= -Real.sin (Real.pi*u) := by
    rw [wedge,(unitVector_parts u).2,(unitVector_parts 0).1,(unitVector_parts 0).2]
    simp
  rw [circleLine_unitVector,circleLine_unitVector,hw,abs_neg,
    show ‖unitVector u‖=1 from Circle.norm_coe _,show ‖unitVector 0‖=1 from Circle.norm_coe _,
    mul_one,div_one,AddCircle.coe_zero] at h
  exact h.trans (div_le_div_of_nonneg_right hs (by norm_num))

private theorem circleLine_stretch_diag (a : Pos) (v : ℂ) (hv : v≠0) :
    circleLine (planeStretch a v) (planeStretch_ne a hv)=stretch a (circleLine v hv) := by
  apply phaseCircle.injective
  rw [phaseCircle_line,lineUnit_stretch]
  change _ = phaseCircle (phaseCircle.symm (mobius (stretchParameter a) (phaseCircle (circleLine v hv))))
  rw [phaseCircle.apply_symm_apply,phaseCircle_line]

theorem firstContracting_stretch_dist_half (b : ℝ) (hb : 0 < b) {x : UnitAddCircle}
    (hx : x∈firstContracting b) :
    dist (stretch (scaleAnisotropy b hb) x) ((1/2:ℝ):UnitAddCircle) ≤ firstStripAngleSize b := by
  obtain ⟨u,rfl⟩ := QuotientAddGroup.mk_surjective x
  let a := scaleAnisotropy b hb
  let v := planeStretch a (unitVector u)
  have hW : wedge v (unitVector (1/2))=v.re := by
    rw [wedge,(unitVector_parts (1/2)).1,(unitVector_parts (1/2)).2,
      show Real.pi*(1/2)=Real.pi/2 by ring,Real.cos_pi_div_two,Real.sin_pi_div_two,mul_one,mul_zero,sub_zero]
  have hN : b ≤ ‖v‖ := by
    have h := firstStep_norm_on_C b hb 0 0 0 u hx
    simpa only [planeStep,norm_mul,Circle.norm_coe,one_mul] using h
  have hR : |v.re| ≤ (b⁻¹)^2 := by
    change |(b^2)⁻¹*(unitVector u).re| ≤ (b⁻¹)^2
    rw [← inv_pow,(unitVector_parts u).1,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (b⁻¹)^2)]
    have h := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one (Real.pi*u)) (by positivity : 0 ≤ (b⁻¹)^2)
    simpa only [mul_one] using h
  have h := circleLine_dist_le v (unitVector (1/2)) (planeStretch_ne a (unitVector_ne u)) (unitVector_ne _)
  rw [circleLine_stretch_diag a (unitVector u) (unitVector_ne u),circleLine_unitVector,circleLine_unitVector,hW,
    show ‖unitVector (1/2)‖=1 from Circle.norm_coe _,mul_one] at h
  refine h.trans ?_
  calc
    _ ≤ ((b⁻¹)^2/2)/‖v‖ := div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right hR (by norm_num)) (norm_nonneg _)
    _ ≤ ((b⁻¹)^2/2)/b := div_le_div_of_nonneg_left (by positivity) hb hN
    _ = _ := by unfold firstStripAngleSize; ring

theorem firstStripAngleSize_lt_quarter {b : ℝ} (hb : 24 ≤ b) : firstStripAngleSize b < 1/4 := by
  have hpos : 0 < b := by linarith
  have ht : b⁻¹ ≤ (1/2:ℝ) := by rw [← one_div]; exact (div_le_iff₀ hpos).mpr (by linarith)
  have h := pow_le_pow_left₀ (inv_nonneg.mpr hpos.le) ht 3
  unfold firstStripAngleSize
  linarith

theorem firstStripAngleSize_lt_band_half {b : ℝ} (hb : 24 ≤ b) :
    2*firstStripAngleSize b < initialBandRadius b := by
  have hpos : 0 < b := by linarith
  have ht : 0 ≤ 3/b := by positivity
  have ht₁ : 3/b ≤ 1 := (div_le_iff₀ hpos).mpr (by linarith)
  have ha := Real.abs_sin_le_abs (x := Real.arcsin (3/b))
  rw [Real.sin_arcsin (by linarith) ht₁,abs_of_nonneg ht,abs_of_nonneg (Real.arcsin_nonneg.mpr ht)] at ha
  have hle : (3/b)/Real.pi ≤ initialBandRadius b :=
    div_le_div_of_nonneg_right ha Real.pi_pos.le
  have hlt : 2*firstStripAngleSize b < (3/b)/Real.pi := by
    unfold firstStripAngleSize
    field_simp [hpos.ne',Real.pi_ne_zero]
    nlinarith [Real.pi_lt_four]
  exact hlt.trans_le hle

theorem firstExpanding_zero_interior (b : ℝ) (hb : 0 < b) :
    (0:UnitAddCircle)∈interior (firstExpanding b) := by
  have hu : IsOpen {x | verticalWeight x < (b⁻¹)^6} :=
    isOpen_lt verticalWeight_continuous continuous_const
  have hsub : {x | verticalWeight x < (b⁻¹)^6} ⊆ firstExpanding b :=
    fun x hx => le_of_lt (show verticalWeight x < (b⁻¹)^6 from hx)
  refine interior_maximal hsub hu ?_
  change verticalWeight (0:UnitAddCircle) < (b⁻¹)^6
  rw [← AddCircle.coe_zero,verticalWeight_coe,mul_zero,Real.sin_zero,zero_pow (by decide)]
  positivity

theorem firstContracting_half_interior (b : ℝ) (hb : 1 < b) :
    ((1/2:ℝ):UnitAddCircle)∈interior (firstContracting b) := by
  have hu : IsOpen {x | (b⁻¹)^2 < verticalWeight x} := isOpen_lt continuous_const verticalWeight_continuous
  have hsub : {x | (b⁻¹)^2 < verticalWeight x} ⊆ firstContracting b :=
    fun x hx => le_of_lt (show (b⁻¹)^2 < verticalWeight x from hx)
  refine interior_maximal hsub hu ?_
  change (b⁻¹)^2 < verticalWeight ((1/2:ℝ):UnitAddCircle)
  rw [verticalWeight_coe,show Real.pi*(1/2)=Real.pi/2 by ring,Real.sin_pi_div_two,one_pow]
  have hpos : 0 < b := by linarith
  exact pow_lt_one₀ (inv_nonneg.mpr hpos.le) ((inv_lt_one₀ hpos).mpr hb) (by decide)

#print axioms smallAngleLift_exact
#print axioms firstExpanding_dist_zero
#print axioms firstContracting_stretch_dist_half
#print axioms firstStripAngleSize_lt_band_half

end
end AutonomousStrange.BaseProjective
