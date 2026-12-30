import NT.DynamicalSystems.BasinCrisis.AnalyticStripFixedPoint

namespace BasinCrisis

open Function
open scoped NNReal

noncomputable section

theorem stripHolomorphic_add {s : ℝ} {f g : StripFunction s}
    (hf : StripHolomorphic f) (hg : StripHolomorphic g) : StripHolomorphic (f + g) := by
  apply (DifferentiableOn.add hf hg).congr
  intro z hz
  simp only [Pi.add_apply, stripExtend_apply _ hz, BoundedContinuousFunction.add_apply]

theorem stripHolomorphic_mul {s : ℝ} {f g : StripFunction s}
    (hf : StripHolomorphic f) (hg : StripHolomorphic g) : StripHolomorphic (f * g) := by
  apply (DifferentiableOn.mul hf hg).congr
  intro z hz
  simp only [Pi.mul_apply, stripExtend_apply _ hz, BoundedContinuousFunction.mul_apply]

theorem stripHolomorphic_sub {s : ℝ} {f g : StripFunction s}
    (hf : StripHolomorphic f) (hg : StripHolomorphic g) : StripHolomorphic (f - g) := by
  apply (DifferentiableOn.sub hf hg).congr
  intro z hz
  simp only [Pi.sub_apply, stripExtend_apply _ hz, BoundedContinuousFunction.sub_apply]

def stripReciprocal {s D : ℝ} (f : StripFunction s) (hD : 0 < D)
    (h : ∀ z, D ≤ ‖f z‖) : StripFunction s := by
  have hpos z := hD.trans_le (h z)
  have hn z : f z ≠ 0 := norm_pos_iff.mp (hpos z)
  exact BoundedContinuousFunction.ofNormedAddCommGroup _ (f.continuous.inv₀ hn) D⁻¹
    (fun z => by rw [norm_inv]; exact inv_anti₀ hD (h z))

@[simp] theorem stripReciprocal_apply {s D : ℝ} (f : StripFunction s) (hD : 0 < D)
    (h : ∀ z, D ≤ ‖f z‖) (z : fourierStrip s) : stripReciprocal f hD h z = (f z)⁻¹ := rfl

theorem stripReciprocal_norm_le {s D : ℝ} (f : StripFunction s) (hD : 0 < D)
    (h : ∀ z, D ≤ ‖f z‖) : ‖stripReciprocal f hD h‖ ≤ D⁻¹ := by
  apply (BoundedContinuousFunction.norm_le (inv_nonneg.mpr hD.le)).2
  intro z
  rw [stripReciprocal_apply, norm_inv]
  exact inv_anti₀ hD (h z)

theorem stripReciprocal_holomorphic {s D : ℝ} {f : StripFunction s} (hD : 0 < D)
    (h : ∀ z, D ≤ ‖f z‖) (hf : StripHolomorphic f) :
    StripHolomorphic (stripReciprocal f hD h) := by
  have hn (z : ℂ) (hz : z ∈ fourierStrip s) : stripExtend f z ≠ 0 := by
    rw [stripExtend_apply _ hz]
    exact norm_pos_iff.mp (hD.trans_le (h _))
  apply (hf.inv hn).congr
  intro z hz
  simp only [Pi.inv_apply, stripExtend_apply _ hz, stripReciprocal_apply]

private def stripAffine {s : ℝ} (α : ℝ) (a b u : StripFunction s) : StripFunction s :=
  a * (u.compContinuous (stripTranslation s α)) + b

/-- The strip resolvent of a shift with a contracting variable
coefficient. The inverse is bounded, with no loss of width. -/
theorem holomorphic_strip_affine_solve {s : ℝ} (α : ℝ) (a b : StripFunction s)
    {q : ℝ≥0} (hq : q < 1) (ha : ‖a‖ ≤ q) (ha' : StripHolomorphic a) (hb : StripHolomorphic b) :
    ∃! u : StripFunction s, (∀ z, u z = a z * u (stripTranslation s α z) + b z) ∧
      StripHolomorphic u ∧ ‖u‖ ≤ ‖b‖ / (1 - (q : ℝ)) := by
  let F := stripAffine α a b
  have hF : ContractingWith q F := by
    refine ⟨hq, LipschitzWith.of_dist_le_mul ?_⟩
    intro u v
    apply (BoundedContinuousFunction.dist_le (mul_nonneg q.coe_nonneg dist_nonneg)).2
    intro z
    let w := stripTranslation s α z
    change dist (a z * u w + b z) (a z * v w + b z) ≤ (q : ℝ) * dist u v
    rw [dist_add_right, dist_eq_norm, ← mul_sub, norm_mul]
    exact mul_le_mul ((a.norm_coe_le_norm z).trans ha)
      (by simpa only [dist_eq_norm] using
         (BoundedContinuousFunction.dist_coe_le_dist w (f := u) (g := v))) (norm_nonneg _) q.coe_nonneg
  obtain ⟨u, hu, huniq⟩ := strip_holomorphic_fixed_point F hF
    (fun v hv => stripHolomorphic_add (stripHolomorphic_mul ha' (stripHolomorphic_comp_shift hv)) hb)
  have hEq (z : fourierStrip s) : F u z = u z := congrArg (fun v : StripFunction s => v z) hu.1
  have hnorm := hF.dist_le_of_fixedPoint 0 hu.1
  have hF₀ : F 0 = b := by ext z; change a z * (0 : ℂ) + b z = _; simp
  rw [hF₀, dist_zero_left, dist_zero_left] at hnorm
  refine ⟨u, ⟨fun z => (hEq z).symm, hu.2, hnorm⟩, ?_⟩
  intro v hv
  have hEqv : IsFixedPt F v := by ext z; exact (hv.1 z).symm
  exact huniq v ⟨hEqv, hv.2.1⟩

/-- Solve the actual fast equation Λu−u⁺=f on the same strip. -/
theorem holomorphic_fast_strip_solve {s : ℝ} (α : ℝ) (Λ f : StripFunction s)
    (hΛ : ∀ z, (5/2 : ℝ) ≤ ‖Λ z‖) (hΛ' : StripHolomorphic Λ) (hf : StripHolomorphic f) :
    ∃! u : StripFunction s, (∀ z, Λ z * u z - u (stripTranslation s α z) = f z) ∧
      StripHolomorphic u ∧ ‖u‖ ≤ (2/3) * ‖f‖ := by
  let a := stripReciprocal Λ (by norm_num : (0 : ℝ) < 5/2) hΛ
  have ha : ‖a‖ ≤ (2/5 : ℝ≥0) := by
    simpa [a] using stripReciprocal_norm_le Λ (by norm_num : (0 : ℝ) < 5/2) hΛ
  have ha' : StripHolomorphic a := stripReciprocal_holomorphic (by norm_num) hΛ hΛ'
  have hne (z : fourierStrip s) : Λ z ≠ 0 := norm_pos_iff.mp ((by norm_num : (0:ℝ) < 5/2).trans_le (hΛ z))
  obtain ⟨u, hu, huniq⟩ := holomorphic_strip_affine_solve α a (a*f)
    (q := 2/5) (by norm_num) ha ha' (stripHolomorphic_mul ha' hf)
  have heq (v : StripFunction s) : (∀ z, Λ z * v z - v (stripTranslation s α z) = f z) ↔
      (∀ z, v z = a z * v (stripTranslation s α z) + (a * f) z) := by
    constructor
    · intro h z
      have hv := congrArg (fun w : ℂ => (Λ z)⁻¹ * w) (h z)
      simp only [mul_sub, ← mul_assoc, inv_mul_cancel₀ (hne z), one_mul] at hv
      simpa only [BoundedContinuousFunction.mul_apply, a, stripReciprocal_apply] using
        eq_add_of_sub_eq' hv
    · intro h z
      have hv := congrArg (fun w : ℂ => Λ z * w) (h z)
      simp only [a, BoundedContinuousFunction.mul_apply, stripReciprocal_apply, mul_add,
        ← mul_assoc, mul_inv_cancel₀ (hne z), one_mul] at hv
      rw [hv, add_comm, add_sub_cancel_right]
  have hh : ‖a * f‖ ≤ (2/5 : ℝ) * ‖f‖ :=
    (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (by simpa using ha) (norm_nonneg _))
  have hb : ‖a * f‖ / (1 - ((2/5 : ℝ≥0) : ℝ)) ≤ (2/3) * ‖f‖ := by
    calc
      _ ≤ ((2/5 : ℝ) * ‖f‖) / (1 - ((2/5 : ℝ≥0) : ℝ)) := div_le_div_of_nonneg_right hh (by norm_num)
      _ = _ := by norm_num; ring
  refine ⟨u, ⟨heq u |>.2 hu.1, hu.2.1, hu.2.2.trans hb⟩, ?_⟩
  intro v hv
  have hev := (heq v).1 hv.1
  -- Every bounded fixed point of the contraction has its norm bound.
  have hn : ‖v‖ ≤ ‖a * f‖ / (1 - ((2/5 : ℝ≥0) : ℝ)) := by
    have hp : 0 < 1 - ((2/5 : ℝ≥0) : ℝ) := by norm_num
    apply (le_div_iff₀ hp).2
    have hsup : ‖v‖ ≤ ((2/5 : ℝ≥0) : ℝ) * ‖v‖ + ‖a * f‖ := by
      apply (BoundedContinuousFunction.norm_le (by positivity)).2
      intro z
      rw [hev z]
      apply (norm_add_le _ _).trans
      rw [norm_mul]
      exact add_le_add (mul_le_mul ((a.norm_coe_le_norm z).trans ha)
        (v.norm_coe_le_norm _) (norm_nonneg _) (by positivity)) ((a*f).norm_coe_le_norm z)
    linarith
  exact huniq v ⟨hev, hv.2.1, hn⟩

#print axioms holomorphic_strip_affine_solve
#print axioms holomorphic_fast_strip_solve

end
end BasinCrisis
