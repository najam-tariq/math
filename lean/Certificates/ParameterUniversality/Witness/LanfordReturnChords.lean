import Witness.LanfordWorkingTube

namespace FeigenbaumTangency
open Set
noncomputable section

/-- Transport a two-point direction estimate through the actual
coefficient return. Only differentiability of that return is used,
not differentiability of the curve containing the two points. -/
theorem lanford_return_chord_step
    {c u w v v' : WienerCoeffs} {r L η E t : ℝ}
    (hDom : ∀ q∈Metric.closedBall c r, LanfordForwardDomain (lanfordUnweight q))
    (hL : ∀ q∈Metric.closedBall c r, ‖fderiv ℝ lanfordWeightedReturn q‖≤L)
    (hDir : ∀ q∈Metric.closedBall c r, ‖fderiv ℝ lanfordWeightedReturn q v-v'‖≤η)
    (hu : u∈Metric.closedBall c r) (hw : w∈Metric.closedBall c r)
    (he : ‖w-u-t • v‖≤E*|t|) :
    ‖lanfordWeightedReturn w-lanfordWeightedReturn u-t • v'‖≤(L*E+η)*|t| := by
  let P := fun s : ℝ => u+s • (w-u)
  let F := fun s : ℝ => lanfordWeightedReturn (P s)-s • (t • v')
  have hP (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : P s∈Metric.closedBall c r := by
    have hEq : P s=(1-s) • u+s • w := by
      dsimp only [P]
      rw [smul_sub,sub_smul,one_smul]
      abel
    rw [hEq]
    exact convex_closedBall c r hu hw (sub_nonneg.mpr hs.2) hs.1 (by ring)
  have hDer (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
      HasDerivAt F ((fderiv ℝ lanfordWeightedReturn (P s)) (w-u)-t • v') s := by
    have h1 : HasDerivAt P (w-u) s := by
      simpa only [P,one_smul] using (((hasDerivAt_id s).smul_const (w-u)).const_add u)
    have h2 : HasDerivAt (fun z : ℝ => z • (t • v')) (t • v') s := by
      simpa only [one_smul] using (hasDerivAt_id s).smul_const (t • v')
    exact ((lanfordWeightedReturn_hasStrictFDerivAt_forward (hDom _ (hP s hs))).hasFDerivAt.comp_hasDerivAt s h1).sub h2
  have hL0 : 0≤L := (norm_nonneg _).trans (hL u hu)
  have hB (s : ℝ) (hs : s∈Icc (0:ℝ) 1) : ‖deriv F s‖≤(L*E+η)*|t| := by
    rw [(hDer s hs).deriv]
    let D := fderiv ℝ lanfordWeightedReturn (P s)
    have hEq : D (w-u)-t • v'=D (w-u-t • v)+t • (D v-v') := by
      simp only [map_sub,map_smul,smul_sub]
      abel
    change ‖D (w-u)-t • v'‖≤_
    rw [hEq]
    have h₁ := norm_add_le (D (w-u-t • v)) (t • (D v-v'))
    rw [norm_smul,Real.norm_eq_abs] at h₁
    have h₂ := ((D.le_opNorm _).trans (mul_le_mul_of_nonneg_right (hL _ (hP s hs)) (norm_nonneg _))).trans
      (mul_le_mul_of_nonneg_left he hL0)
    have h₃ := mul_le_mul_of_nonneg_left (hDir _ (hP s hs)) (abs_nonneg t)
    exact h₁.trans (by nlinarith only [h₂,h₃])
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (fun z hz => (hDer z hz).differentiableAt)
    hB (convex_Icc (0:ℝ) 1) (by norm_num : (0:ℝ)∈Icc 0 1) (by norm_num : (1:ℝ)∈Icc 0 1)
  have hF : F 1-F 0=lanfordWeightedReturn w-lanfordWeightedReturn u-t • v' := by
    simp only [F,P,one_smul,zero_smul,add_zero,sub_zero,add_sub_cancel]
    abel
  rw [hF] at h
  simpa only [sub_zero,norm_one,mul_one] using h

/-- A terminal direction with head strictly below the negative error
budget gives a strictly increasing endpoint profile. -/
theorem strictMonoOn_endpoint_of_chord {I : Set ℝ} {U : ℝ→WienerCoeffs} {v : WienerCoeffs} {E : ℝ}
    (hHead : v 0+E<0)
    (h : ∀ x∈I, ∀ y∈I, x<y → ‖U y-U x-(y-x) • v‖≤E*(y-x)) :
    StrictMonoOn (fun x => lanfordRealCoeffMap (U x) 1) I := by
  intro x hx y hy hxy
  have hD := (abs_le.mp ((wiener_abs_coeff_le (U y-U x-(y-x) • v) 0).trans (h x hx y hy hxy))).2
  change U y 0-U x 0-(y-x)*v 0≤E*(y-x) at hD
  have hN := mul_neg_of_neg_of_pos hHead (sub_pos.mpr hxy)
  change lanfordRealCoeffMap (U x) 1<lanfordRealCoeffMap (U y) 1
  rw [lanfordRealCoeffMap_endpoint,lanfordRealCoeffMap_endpoint]
  linarith only [hD,hN]

#print axioms lanford_return_chord_step
#print axioms strictMonoOn_endpoint_of_chord

end
end FeigenbaumTangency
