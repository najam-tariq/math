import NT.DynamicalSystems.BasinCrisis.MovingBarrierUniformCurvature
import NT.DynamicalSystems.BasinCrisis.ReferenceHorizontalDefect

namespace BasinCrisis

open Set Function Real
noncomputable section

/-- Exact reference height on the real lift at critical parameter
zero. No chart choice affects the comparison function. -/
def criticalReferenceLiftHeight (ε η x z : ℝ) : ℝ :=
  z-ε*radial z+ε*(η*(1-Real.cos ((2*Real.pi)*x)))

theorem criticalReferenceLiftHeight_eq (k : ℕ) (δ ν ε η : ℝ) (p : BarrierRealState) :
    (referenceRealLift k δ ν ε η 0 p).2.2 = criticalReferenceLiftHeight ε η p.1 p.2.2 := by
  unfold referenceRealLift referenceCenterLift criticalReferenceLiftHeight
  simp only [sub_zero]

theorem criticalReferenceLiftHeight_bottom (ε η x : ℝ) :
    criticalReferenceLiftHeight ε η x 0=ε*η*(1-Real.cos ((2*Real.pi)*x)) := by
  rw [criticalReferenceLiftHeight,radial_zero,mul_zero,sub_zero,zero_add]
  ring

theorem criticalReferenceLiftHeight_top {ε η ρ : ℝ} (P : GoodParameters ε η ρ) (x : ℝ) :
    criticalReferenceLiftHeight ε η x highTop ≤ highTop-ε*(radial highTop-2*η) := by
  have h := mul_le_mul_of_nonneg_left (show 1-Real.cos ((2*Real.pi)*x)≤2 by
    linarith [Real.neg_one_le_cos ((2*Real.pi)*x)]) P.positive_forcing.le
  have h' := mul_le_mul_of_nonneg_left h P.positive_step.le
  unfold criticalReferenceLiftHeight
  linarith

theorem criticalReferenceLiftHeight_top_margin_pos {ε η ρ : ℝ} (P : GoodParameters ε η ρ) :
    0 < ε*(radial highTop-2*η) :=
  mul_pos P.positive_step (by linarith [P.high_inward,P.positive_window])

/-- On a fundamental half-period the forcing has its smallest
off-axis value at the inner boundary, independently of phase. -/
theorem criticalReferenceLiftHeight_far_margin {ε η r : ℝ}
    (hε : 0 < ε) (hη : 0 < η) (hr : 0 < r) (hr₁ : r ≤ 1/2) :
    let m := ε*η*(1-Real.cos ((2*Real.pi)*r))
    0 < m ∧ ∀ x : ℝ, r ≤ |x| → |x|≤1/2 → m ≤ criticalReferenceLiftHeight ε η x 0 := by
  dsimp only
  have hC : 0 < 2*Real.pi := by positivity
  have hX (x : ℝ) (hx : |x|≤1/2) : (2*Real.pi)*|x|≤Real.pi := by
    exact (mul_le_mul_of_nonneg_left hx hC.le).trans_eq (by ring)
  have hθ : 0 < (2*Real.pi)*r := mul_pos hC hr
  have hstrict : Real.cos ((2*Real.pi)*r)<1 := by
    have hh := Real.strictAntiOn_cos
      (show (0:ℝ)∈Icc 0 Real.pi from ⟨le_rfl,Real.pi_pos.le⟩)
      (show (2*Real.pi)*r∈Icc 0 Real.pi from
        ⟨hθ.le,(mul_le_mul_of_nonneg_left hr₁ hC.le).trans_eq (by ring)⟩) hθ
    simpa only [Real.cos_zero] using hh
  refine ⟨mul_pos (mul_pos hε hη) (sub_pos.mpr hstrict),fun x hxr hx => ?_⟩
  have hh := Real.cos_le_cos_of_nonneg_of_le_pi hθ.le (hX x hx)
    (mul_le_mul_of_nonneg_left hxr hC.le)
  have e : Real.cos ((2*Real.pi)*|x|)=Real.cos ((2*Real.pi)*x) := by
    calc
      _ = Real.cos |(2*Real.pi)*x| := by rw [abs_mul,abs_of_pos hC]
      _ = _ := Real.cos_abs _
  rw [e] at hh
  rw [criticalReferenceLiftHeight_bottom]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left hh _) (mul_nonneg hε.le hη.le)

theorem criticalReferenceLiftHeight_vertical_hasDerivAt (ε η x z : ℝ) :
    HasDerivAt (criticalReferenceLiftHeight ε η x) (1-ε*deriv radial z) z := by
  have hdiff := (radial_contDiff 1).differentiable_one
  unfold criticalReferenceLiftHeight
  exact ((hasDerivAt_id z).sub ((hdiff z).hasDerivAt.const_mul ε)).add_const _

/-- Vertical motion in the literal lift affects only the height. -/
theorem referenceRealLift_vertical_column (k : ℕ) (δ ν ε η : ℝ) (p : BarrierRealState) :
    fderiv ℝ (referenceRealLift k δ ν ε η 0) p barrierHeightUnit =
      (0,0,1-ε*deriv radial p.2.2) := by
  let v (z : ℝ) : BarrierRealState := (p.1,p.2.1,z)
  have hq : HasDerivAt v barrierHeightUnit p.2.2 :=
    (hasDerivAt_const p.2.2 p.1).prodMk
      ((hasDerivAt_const p.2.2 p.2.1).prodMk (hasDerivAt_id p.2.2))
  have hF := (referenceRealLift_contDiff k δ ν ε η 0).differentiable (by norm_num)
  have h := ((hF p).hasFDerivAt).comp_hasDerivAt p.2.2 hq
  have h' : HasDerivAt
      (fun z => (((4*(k:ℝ)+1)*p.1),
        (referenceCenterLift δ ν ε η 0 (p.1,p.2.1,0)).1,criticalReferenceLiftHeight ε η p.1 z))
      (0,0,1-ε*deriv radial p.2.2) p.2.2 :=
    (hasDerivAt_const _ _).prodMk ((hasDerivAt_const _ _).prodMk
      (criticalReferenceLiftHeight_vertical_hasDerivAt ε η p.1 p.2.2))
  have he : referenceRealLift k δ ν ε η 0 ∘ v = fun z =>
      (((4*(k:ℝ)+1)*p.1),(referenceCenterLift δ ν ε η 0 (p.1,p.2.1,0)).1,criticalReferenceLiftHeight ε η p.1 z) :=
    funext fun z => by simp only [Function.comp_apply,v,referenceRealLift,referenceCenterLift,
      criticalReferenceLiftHeight,sub_zero]
  rw [he] at h
  exact h.unique h'

theorem criticalReferenceLiftHeight_height_error {ε η D : ℝ} (hε : 0 ≤ ε)
    (hD : ∀ z ∈ Icc (-2:ℝ) 2, |deriv radial z|≤D)
    (x : ℝ) {z w : ℝ} (hz : z∈Icc (-2:ℝ) 2) (hw : w∈Icc (-2:ℝ) 2) :
    |criticalReferenceLiftHeight ε η x z-criticalReferenceLiftHeight ε η x w| ≤
      (1+ε*D)*|z-w| := by
  have h := (convex_Icc (-2:ℝ) 2).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun y _ => (criticalReferenceLiftHeight_vertical_hasDerivAt ε η x y).hasDerivWithinAt)
    (fun y hy => show ‖(1:ℝ)-ε*deriv radial y‖≤1+ε*D from
      (norm_sub_le _ _).trans (by
        rw [norm_one,norm_mul,Real.norm_of_nonneg hε,Real.norm_eq_abs]
        exact add_le_add_right (mul_le_mul_of_nonneg_left (hD y hy) hε) _))
    hw hz
  simpa only [Real.norm_eq_abs] using h

/-- Uniform graph height and first derivative bounds for the
periodic sine-profile barrier. -/
theorem movingBarrierGraph_value_derivative_bounds {l : ℝ→ℝ} {a b : ℝ}
    (hl : Differentiable ℝ l) (ha : ∀ θ, |l θ|≤a) (hb : ∀ θ, |deriv l θ|≤b) (p : ℝ×ℝ) :
    |movingBarrierGraph l p|≤a ∧
      ‖fderiv ℝ (movingBarrierGraph l) p‖≤a+b := by
  have ha₀ : 0 ≤ a := (abs_nonneg _).trans (ha p.2)
  have hb₀ : 0 ≤ b := (abs_nonneg _).trans (hb p.2)
  refine ⟨?_,?_⟩
  · rw [movingBarrierGraph,abs_mul]
    exact (mul_le_mul (movingBarrierProfile_abs_global p.1) (ha p.2) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  · let U := ContinuousLinearMap.fst ℝ ℝ ℝ
    let V := ContinuousLinearMap.snd ℝ ℝ ℝ
    have h₁ := (movingBarrierProfile_hasDerivAt p.1).hasFDerivAt.comp p U.hasFDerivAt
    have h₂ := (hl p.2).hasDerivAt.hasFDerivAt.comp p V.hasFDerivAt
    have hh := (h₁.mul h₂).fderiv
    change fderiv ℝ (movingBarrierGraph l) p = _ at hh
    rw [hh]
    apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg ha₀ hb₀)
    intro u
    change ‖movingBarrierProfile p.1*(u.2*deriv l p.2)+
      l p.2*(u.1*Real.cos ((2*Real.pi)*p.1))‖ ≤ _
    rw [show movingBarrierProfile p.1*(u.2*deriv l p.2)+l p.2*(u.1*Real.cos ((2*Real.pi)*p.1)) =
      Real.cos ((2*Real.pi)*p.1)*u.1*l p.2+movingBarrierProfile p.1*(deriv l p.2*u.2) by ring,Real.norm_eq_abs]
    have hpa : |u.1|≤‖u‖ := by simpa only [Real.norm_eq_abs] using norm_fst_le u
    have hpb : |u.2|≤‖u‖ := by simpa only [Real.norm_eq_abs] using norm_snd_le u
    have hA : |Real.cos ((2*Real.pi)*p.1)*u.1*l p.2| ≤ ‖u‖*a := by
      simp only [abs_mul]
      have h := mul_le_mul (Real.abs_cos_le_one ((2*Real.pi)*p.1)) hpa (abs_nonneg _) zero_le_one
      rw [one_mul] at h
      exact mul_le_mul h (ha _) (abs_nonneg _) (norm_nonneg _)
    have hB : |movingBarrierProfile p.1*(deriv l p.2*u.2)| ≤ b*‖u‖ := by
      simp only [abs_mul]
      exact (mul_le_mul (movingBarrierProfile_abs_global _) (mul_le_mul (hb _) hpb (abs_nonneg _) hb₀)
        (by positivity) zero_le_one).trans_eq (one_mul _)
    exact ((abs_add_le _ _).trans (add_le_add hA hB)).trans_eq (by ring)

#print axioms criticalReferenceLiftHeight_far_margin
#print axioms referenceRealLift_vertical_column
#print axioms movingBarrierGraph_value_derivative_bounds

end
end BasinCrisis
