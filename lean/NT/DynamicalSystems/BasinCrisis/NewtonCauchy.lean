import NT.DynamicalSystems.BasinCrisis.FourierStrip

namespace BasinCrisis

open Metric Set

private theorem newton_strip_cauchy_ball {R s : ℝ} (h : s < R) {z : ℂ} (hz : |z.im| ≤ s) :
    closedBall z ((R-s)/2) ⊆ fourierStrip R := by
  intro w hw
  have hdist : ‖w-z‖ ≤ (R-s)/2 := by simpa only [mem_closedBall, dist_eq_norm] using hw
  have hi := (Complex.abs_im_le_norm (w-z)).trans hdist
  rw [Complex.sub_im] at hi
  have hh := abs_add_le (w.im-z.im) z.im
  rw [sub_add_cancel] at hh
  change |w.im| < R
  linarith

/-- The Cauchy derivative bound used on the actual conjugacy defect.
The codomain may be the three-component frame vector. -/
theorem newton_strip_derivative_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    {R s C : ℝ} (h : s < R) {f : ℂ → E} (hf : DifferentiableOn ℂ f (fourierStrip R))
    (hC : ∀ w ∈ fourierStrip R, ‖f w‖ ≤ C) {z : ℂ} (hz : |z.im| ≤ s) :
    ‖deriv f z‖ ≤ C / ((R-s)/2) := by
  have hB := newton_strip_cauchy_ball h hz
  apply Complex.norm_deriv_le_of_forall_mem_sphere_norm_le (half_pos (sub_pos.mpr h))
  · exact (hf.mono (closure_ball_subset_closedBall.trans hB)).diffContOnCl
  · intro w hw
    exact hC w (hB (sphere_subset_closedBall hw))

/-- A real change in rotation angle costs one Cauchy width. Both
shifted evaluation points stay on the same horizontal line. -/
theorem newton_strip_shift_bound {R s C : ℝ} (h : s < R)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (fourierStrip R))
    (hC : ∀ w ∈ fourierStrip R, ‖f w‖ ≤ C) {z : ℂ} (hz : |z.im| ≤ s) (α β : ℝ) :
    ‖f (z + (α : ℂ)) - f (z + (β : ℂ))‖ ≤ (C / ((R-s)/2)) * |α-β| := by
  let g : ℝ → ℂ := fun x => f (z + (x : ℂ))
  let D : ℝ → ℂ := fun x => deriv f (z + (x : ℂ))
  have hz' (x : ℝ) : |(z + (x : ℂ)).im| ≤ s := by simpa using hz
  have hdx (x : ℝ) : HasDerivAt g (D x) x := by
    have hmem : z+(x:ℂ) ∈ fourierStrip R := (hz' x).trans_lt h
    have hd := (hf.differentiableAt ((isOpen_fourierStrip R).mem_nhds hmem)).hasDerivAt
    have hAdd : HasDerivAt (fun w : ℂ => z+w) 1 (x : ℂ) := by
      simpa only [id_eq] using (hasDerivAt_id (x : ℂ)).const_add z
    have h0 : HasDerivAt (fun w : ℂ => f (z+w)) (D x) (x : ℂ) := by
      simpa only [D, mul_one, Function.comp_def] using hd.comp (x : ℂ) hAdd
    exact h0.comp_ofReal
  have hb (x : ℝ) : ‖D x‖ ≤ C / ((R-s)/2) := newton_strip_derivative_bound h hf hC (hz' x)
  have hh := (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun x _ => (hdx x).hasDerivWithinAt) (fun x _ => hb x) (mem_univ β) (mem_univ α)
  simpa only [g, Real.norm_eq_abs] using hh

#print axioms newton_strip_derivative_bound
#print axioms newton_strip_shift_bound

end BasinCrisis
