import NT.Shared.EndRepresentations.Projective

open Matrix Filter Topology Set
open scoped Topology Matrix.Norms.Elementwise

namespace FGEnds
abbrev Mat := Matrix (Fin 2) (Fin 2) ℂ

theorem trace_center_identity (M : SL) :
    squaredSL M - 4 = -4 * (M.val - (1 : Mat)).det + ((M.val - (1 : Mat)).det)^2 := by
  have h := M.prop
  rw [Matrix.det_fin_two] at h
  have hd : (M.val-(1:Mat)).det = 2-M.val.trace := by
    simp [Matrix.det_fin_two, Matrix.trace_fin_two, Matrix.sub_apply]
    linear_combination h
  rw [hd]
  unfold squaredSL
  ring

noncomputable def matrixSlope (m : ℝ → SL) (t : ℝ) : Mat :=
  (t : ℂ)⁻¹ • ((m t).val - 1)

theorem det_from_slope (m : ℝ → SL) {t : ℝ} (ht : t ≠ 0) :
    ((m t).val - 1).det = (t : ℂ)^2 * (matrixSlope m t).det := by
  have hx : (t : ℂ) ≠ 0 := by exact_mod_cast ht
  have hscale : ((m t).val - 1 : Mat) = (t : ℂ) • matrixSlope m t := by
    simp [matrixSlope,smul_smul,hx]
  conv_lhs => rw [hscale]
  simpa using Matrix.det_smul (matrixSlope m t) (t : ℂ)

/-- The second-order coefficient of the squared trace is determined by
the first derivative of any determinant-one curve through identity. -/
theorem trace_quadratic_limit (m : ℝ → SL) (U : Mat) (h0 : m 0 = 1)
    (h : HasDerivAt (fun t => (m t).val) U 0) :
    Tendsto (fun t : ℝ => (squaredSL (m t) - 4) / (t : ℂ)^2)
      (𝓝[≠] (0 : ℝ)) (𝓝 (-4 * U.det)) := by
  have hsl : slope (fun t => (m t).val) 0 = matrixSlope m := by
    funext t
    ext i j
    simp [matrixSlope,slope_def_module,h0]
    change ((↑(t⁻¹) : ℂ) * _) = _
    rw [Complex.ofReal_inv]
  have hs : Tendsto (matrixSlope m) (𝓝[≠] (0:ℝ)) (𝓝 U) := hsl ▸ h.tendsto_slope
  have hd : Tendsto (fun t => (matrixSlope m t).det) (𝓝[≠] (0:ℝ)) (𝓝 U.det) :=
    ((continuous_id.matrix_det : Continuous (Matrix.det : Mat → ℂ)).tendsto U).comp hs
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[≠] (0:ℝ)) (𝓝 0) := by
    simpa only [Complex.ofReal_zero] using
      (Complex.continuous_ofReal.tendsto (0:ℝ)).mono_left nhdsWithin_le_nhds
  have hsum : Tendsto
      (fun t : ℝ => -4 * (matrixSlope m t).det + (t:ℂ)^2 * (matrixSlope m t).det^2)
      (𝓝[≠] (0:ℝ)) (𝓝 (-4 * U.det)) := by
    simpa only [zero_pow (show 2 ≠ 0 by decide),zero_mul,add_zero] using
      (tendsto_const_nhds.mul hd).add ((ht.pow 2).mul (hd.pow 2))
  apply hsum.congr'
  have hn : ∀ᶠ t in 𝓝[≠] (0:ℝ), t ≠ 0 := self_mem_nhdsWithin
  filter_upwards [hn] with t ht'
  have hc : (t:ℂ) ≠ 0 := by exact_mod_cast ht'
  rw [trace_center_identity,det_from_slope m ht']
  field_simp [hc]

end FGEnds
