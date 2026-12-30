import NT.DynamicalSystems.BasinCrisis.ShiftedPhysicalParameterDerivative
import NT.DynamicalSystems.BasinCrisis.ConcaveHeightDrift
import NT.DynamicalSystems.BasinCrisis.ReferenceHeightStatistics

namespace BasinCrisis

open Set Function Metric Filter Real
open scoped Topology
noncomputable section

def physicalCenterInput (μ ν θ z : ℝ) : PhysicalSheetInput := (((θ,z),(μ,ν)),0)

def physicalCenterHeight (T : PhysicalSheetInput→PhysicalSheetInput)
    (ν μ θ z : ℝ) : ℝ := (T (physicalCenterInput μ ν θ z)).1.1.2

def physicalCenterStep (T : PhysicalSheetInput→PhysicalSheetInput)
    (μ ν : ℝ) (p : ℝ×ℝ) : ℝ×ℝ := (T (physicalCenterInput μ ν p.1 p.2)).1.1

theorem radial_second_at_zero : deriv (deriv radial) 0=2 := by
  let d := fun z : ℝ => 2*(sin z*sin (z+1)+(1-cos z)*cos (z+1))/sin 1
  have he : deriv radial=d := funext fun z => (radial_hasDerivAt z).deriv
  have hi : HasDerivAt (fun z : ℝ => z+1) 1 0 := (hasDerivAt_id 0).add_const 1
  have hs := (Real.hasDerivAt_sin ((0:ℝ)+1)).comp 0 hi
  have hc := (Real.hasDerivAt_cos ((0:ℝ)+1)).comp 0 hi
  have hh := ((((Real.hasDerivAt_sin 0).mul hs).add
    (((Real.hasDerivAt_cos 0).const_sub 1).mul hc)).const_mul 2).div_const (sin 1)
  have hz : HasDerivAt d 2 0 := by
    convert hh using 1
    simp only [Function.comp_apply,add_zero,zero_add,Real.sin_zero,Real.cos_zero,one_mul,mul_one,
      neg_zero,sub_self,zero_mul]
    field_simp [sin_one_pos.ne']
  rw [he,hz.deriv]

theorem radial_uniform_second_near_zero :
    ∃ r : ℝ, 0< r ∧ r≤ 1 ∧ ∀ z, |z|≤ r → 1≤ deriv (deriv radial) z ∧ deriv (deriv radial) z≤ 3 := by
  have hc : Continuous (deriv (deriv radial)) :=
    ((radial_contDiff 3 : ContDiff ℝ (2+1) radial).deriv' : ContDiff ℝ (1+1) (deriv radial)).deriv'.continuous
  have h₀ : IsOpen ((deriv (deriv radial))⁻¹' Ioo (1:ℝ) 3) := isOpen_Ioo.preimage hc
  have hmem : (0:ℝ)∈(deriv (deriv radial))⁻¹' Ioo (1:ℝ) 3 := by
    change deriv (deriv radial) 0∈Ioo 1 3
    rw [radial_second_at_zero]
    constructor <;> norm_num
  obtain ⟨d,hd,hs⟩ := Metric.mem_nhds_iff.mp (h₀.mem_nhds hmem)
  let r := min 1 (d/2)
  refine ⟨r,lt_min (by norm_num) (by positivity),min_le_left _ _,fun z hz => ?_⟩
  have hb : z∈ball (0:ℝ) d := by
    rw [mem_ball,Real.dist_eq,sub_zero]
    exact (hz.trans (min_le_right _ _)).trans_lt (by linarith)
  have hh : deriv (deriv radial) z∈Ioo (1:ℝ) 3 := hs hb
  exact ⟨hh.1.le,hh.2.le⟩

private theorem physicalCenterInput_vertical_hasDerivAt (μ ν θ z : ℝ) :
    HasDerivAt (physicalCenterInput μ ν θ) physicalVerticalUnit z :=
  (((hasDerivAt_const z θ).prodMk (hasDerivAt_id z)).prodMk (hasDerivAt_const z (μ,ν))).prodMk
    (hasDerivAt_const z (0:ℝ))

theorem physicalCenterHeight_vertical_hasDerivAt
    {T : PhysicalSheetInput→PhysicalSheetInput} (μ ν θ z : ℝ)
    (hT : DifferentiableAt ℝ T (physicalCenterInput μ ν θ z)) :
    HasDerivAt (physicalCenterHeight T ν μ θ)
      (barrierPhysicalHeightRead (fderiv ℝ T (physicalCenterInput μ ν θ z) physicalVerticalUnit)) z :=
  barrierPhysicalHeightRead.hasFDerivAt.comp_hasDerivAt z
    (hT.hasFDerivAt.comp_hasDerivAt z (physicalCenterInput_vertical_hasDerivAt μ ν θ z))

theorem physicalCenterHeight_second_vertical
    {T : PhysicalSheetInput→PhysicalSheetInput} (hT : ContDiff ℝ 2 T)
    (μ ν θ z : ℝ) :
    deriv (deriv (physicalCenterHeight T ν μ θ)) z=
      barrierPhysicalHeightRead
        (sheetSecond T (physicalCenterInput μ ν θ z) physicalVerticalUnit physicalVerticalUnit) := by
  let Q := barrierPhysicalHeightRead.comp (ContinuousLinearMap.apply ℝ PhysicalSheetInput physicalVerticalUnit)
  have e : deriv (physicalCenterHeight T ν μ θ) =
      fun z => Q (fderiv ℝ T (physicalCenterInput μ ν θ z)) := by
    funext z
    exact (physicalCenterHeight_vertical_hasDerivAt μ ν θ z (hT.differentiable (by norm_num) _)).deriv
  have hD := (hT.fderiv_right (m:=1) (by norm_num)).differentiable_one
  have hh := Q.hasFDerivAt.comp_hasDerivAt z
    ((hD (physicalCenterInput μ ν θ z)).hasFDerivAt.comp_hasDerivAt z
      (physicalCenterInput_vertical_hasDerivAt μ ν θ z))
  rw [e]
  exact hh.deriv

theorem physicalCenterHeight_parameter_hasDerivAt
    {T : PhysicalSheetInput→PhysicalSheetInput} (μ ν θ z : ℝ)
    (hT : DifferentiableAt ℝ T (physicalCenterInput μ ν θ z)) :
    HasDerivAt (fun m => physicalCenterHeight T ν m θ z)
      (barrierPhysicalHeightRead (fderiv ℝ T (physicalCenterInput μ ν θ z) physicalHeightParameterUnit)) μ := by
  have hq : HasDerivAt (fun m => physicalCenterInput m ν θ z) physicalHeightParameterUnit μ :=
    ((hasDerivAt_const μ (θ,z)).prodMk ((hasDerivAt_id μ).prodMk (hasDerivAt_const μ ν))).prodMk
      (hasDerivAt_const μ (0:ℝ))
  exact barrierPhysicalHeightRead.hasFDerivAt.comp_hasDerivAt μ
    (hT.hasFDerivAt.comp_hasDerivAt μ hq)

theorem physicalCenterHeight_parameter_reference_error
    {T : PhysicalSheetInput→PhysicalSheetInput} (k : ℕ) (δ ε η μ ν θ z : ℝ) {e : ℝ}
    (hT : DifferentiableAt ℝ T (physicalCenterInput μ ν θ z))
    (hNear : ‖fderiv ℝ T (physicalCenterInput μ ν θ z)-
      fderiv ℝ (physicalSheetMap (physicalReferenceFamily k δ ε η)) (physicalCenterInput μ ν θ z)‖≤ e) :
    |deriv (fun m => physicalCenterHeight T ν m θ z) μ+ε|≤ e := by
  let p := physicalCenterInput μ ν θ z
  let R := physicalSheetMap (physicalReferenceFamily k δ ε η)
  let v := physicalHeightParameterUnit
  have hv : ‖v‖=1 := by norm_num [v,physicalHeightParameterUnit,Prod.norm_def]
  have hh := ((fderiv ℝ T p-fderiv ℝ R p).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hNear (norm_nonneg _))
  rw [hv,mul_one,ContinuousLinearMap.sub_apply,physicalReferenceFamily_height_parameter_column] at hh
  have h := ((barrierPhysicalHeightRead.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) barrierPhysicalHeightRead_norm)).trans hh
  rw [map_sub,Real.norm_eq_abs] at h
  have hd := (physicalCenterHeight_parameter_hasDerivAt μ ν θ z hT).deriv
  rw [hd,← sub_neg_eq_add]
  exact h

theorem physicalCenterHeight_vertical_reference_error
    {T : PhysicalSheetInput→PhysicalSheetInput} (k : ℕ) (δ ε η μ ν θ z : ℝ) {e : ℝ}
    (hT : DifferentiableAt ℝ T (physicalCenterInput μ ν θ z))
    (hNear : ‖fderiv ℝ T (physicalCenterInput μ ν θ z)-
      fderiv ℝ (physicalSheetMap (physicalReferenceFamily k δ ε η)) (physicalCenterInput μ ν θ z)‖≤e) :
    |deriv (physicalCenterHeight T ν μ θ) z-(1-ε*deriv radial z)|≤e := by
  let p := physicalCenterInput μ ν θ z
  let R := physicalSheetMap (physicalReferenceFamily k δ ε η)
  let v := physicalVerticalUnit
  have hv : ‖v‖=1 := by norm_num [v,physicalVerticalUnit,Prod.norm_def]
  have hh := ((fderiv ℝ T p-fderiv ℝ R p).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right hNear (norm_nonneg _))
  rw [hv,mul_one,ContinuousLinearMap.sub_apply,physicalReferenceFamily_vertical_column] at hh
  have h := ((barrierPhysicalHeightRead.le_opNorm _).trans
    (mul_le_of_le_one_left (norm_nonneg _) barrierPhysicalHeightRead_norm)).trans hh
  rw [map_sub,Real.norm_eq_abs] at h
  rw [(physicalCenterHeight_vertical_hasDerivAt μ ν θ z hT).deriv]
  exact h

set_option maxHeartbeats 1200000 in
theorem physicalCenterHeight_curvature_reference_error
    {T : PhysicalSheetInput→PhysicalSheetInput} (k : ℕ) (δ ε η μ ν θ z : ℝ) {e : ℝ}
    (hT : ContDiff ℝ 2 T)
    (hNear : ‖iteratedFDeriv ℝ 2 (T-physicalSheetMap (physicalReferenceFamily k δ ε η))
        (physicalCenterInput μ ν θ z)‖≤ e) :
    |deriv (deriv (physicalCenterHeight T ν μ θ)) z+ε*deriv (deriv radial) z|≤ e := by
  let p := physicalCenterInput μ ν θ z
  let R := physicalSheetMap (physicalReferenceFamily k δ ε η)
  let u := physicalVerticalUnit
  let W := sheetSecond T p-sheetSecond R p
  have hu : ‖u‖=1 := by norm_num [u,physicalVerticalUnit,Prod.norm_def]
  have hRc : ContDiff ℝ 2 R := physicalSheetMap_contDiff (physicalReferenceFamily_contDiff k δ ε η 2)
  have h := hNear
  rw [← norm_iteratedFDeriv_fderiv,norm_iteratedFDeriv_one] at h
  change ‖sheetSecond (T-R) p‖≤ e at h
  rw [chart_second_sub hT hRc] at h
  have h1 := W.le_opNorm u
  have h2 := (W u).le_opNorm u
  rw [hu,mul_one] at h1 h2
  have hErr := ((barrierPhysicalHeightRead.le_opNorm (W u u)).trans
    (mul_le_of_le_one_left (norm_nonneg _) barrierPhysicalHeightRead_norm)).trans
      (h2.trans (h1.trans h))
  unfold W at hErr
  rw [ContinuousLinearMap.sub_apply,ContinuousLinearMap.sub_apply,map_sub,Real.norm_eq_abs] at hErr
  have hRef : physicalCenterHeight R ν μ θ = fun v => v-ε*radial v-ε*μ := by
    funext v
    unfold physicalCenterHeight physicalCenterInput R physicalSheetMap physicalSheetForwardCenter
      physicalReferenceFamily physicalReferenceCenter referenceCenterLift
    simp only [mul_zero,Real.cos_zero,sub_self,zero_sub]
    ring
  have hRef₂ :
      deriv (deriv (physicalCenterHeight R ν μ θ)) z=-(ε*deriv (deriv radial) z) := by
    rw [hRef]
    have h₁ (v : ℝ) : HasDerivAt (fun u => u-ε*radial u-ε*μ) (1-ε*deriv radial v) v :=
      (((hasDerivAt_id v).sub (((radial_contDiff 1).differentiable_one v).hasDerivAt.const_mul ε)).sub_const _)
    rw [show deriv (fun u => u-ε*radial u-ε*μ)=fun v => 1-ε*deriv radial v from
      funext fun v => (h₁ v).deriv]
    have h₂ := (radial_contDiff 2).differentiable_deriv_two z
    exact (((h₂.hasDerivAt).const_mul ε).const_sub 1).deriv
  rw [physicalCenterHeight_second_vertical hT,← sub_neg_eq_add,← hRef₂,
    physicalCenterHeight_second_vertical hRc]
  exact hErr

#print axioms radial_second_at_zero
#print axioms radial_uniform_second_near_zero
#print axioms physicalCenterHeight_parameter_reference_error
#print axioms physicalCenterHeight_vertical_reference_error
#print axioms physicalCenterHeight_curvature_reference_error

end
end BasinCrisis
