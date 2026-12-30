import NT.NetworkScience.CascadeWindows.Exact

namespace Watts

theorem response_differentiableAt (L : Law) (z : ℝ) : DifferentiableAt ℝ (response L) z := by
  have hb : ExpBound (fun n => vulnerability L (n+2)) := by
    apply expBound_of_abs_le _ (C := 1)
    intro n
    have h := vulnerability_bounds L (show 0 < n+2 by omega)
    rw [abs_of_nonneg h.1]
    exact h.2
  have hs := hasDerivAt_expSeries hb z
  unfold response
  exact (((hasDerivAt_id z).mul ((Real.hasDerivAt_exp (-z)).comp z
    (hasDerivAt_neg z))).mul hs).differentiableAt

theorem eq5_residual_simple (L : Law) {z : ℝ} (hz : 0 < z) (hr : eq5LHS L z = z)
    (hs : deriv (response L) z ≠ 0) : deriv (fun t => eq5LHS L t - t) z ≠ 0 := by
  have h := (eq5_transition_iff L hz).mp hr
  have he : (fun t => eq5LHS L t - t) = fun t => t * response L t - t := by
    funext t
    rw [eq5_eq]
  have hd := (((hasDerivAt_id z).mul (response_differentiableAt L z).hasDerivAt).sub
    (hasDerivAt_id z)).deriv
  change deriv (fun t => t * response L t - t) z = _ at hd
  rw [he,hd,h]
  intro heq
  simp only [id_eq] at heq
  exact (mul_ne_zero hz.ne' hs) (by linarith)

end Watts
