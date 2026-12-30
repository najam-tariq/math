import NT.DynamicalSystems.BasinCrisis.FourierContour

namespace BasinCrisis

open Set Function

noncomputable section

private theorem fourierMode_split (k : ℤ) (x y : ℝ) :
    fourierMode k ((x : ℂ) + y * Complex.I) =
      fourierMode k (x : ℂ) * (Real.exp (-(2 * Real.pi * (k : ℝ) * y)) : ℂ) := by
  rw [fourierMode, mul_add, Complex.exp_add, fourierMode, Complex.ofReal_exp]
  congr 2
  push_cast
  linear_combination 2 * (Real.pi : ℂ) * (k : ℂ) * (y : ℂ) * Complex.I_sq

private theorem fourierMode_coe (k : ℤ) (x : ℝ) :
    (fourier k (x : AddCircle (1 : ℝ)) : ℂ) = fourierMode k (x : ℂ) := by
  rw [fourier_coe_apply, fourierMode, Complex.ofReal_mul, Complex.ofReal_mul,
    Complex.ofReal_intCast, Complex.ofReal_ofNat, Complex.ofReal_one, div_one]
  congr 1
  ring

/-- Reconstruction by ordinary circle Fourier convergence on each
horizontal line, with the coefficients transported from the real line
by the periodic contour identity. -/
theorem fourierSeries_recovers_analytic {r s : ℝ} {f : ℂ → ℂ}
    (hsr : s < r) (hf : DifferentiableOn ℂ f (fourierStrip r)) (hper : Periodic f 1)
    (hcoeff : Summable (fun k => ‖stripFourierCoeff f k 0‖ * fourierWeight s k))
    {z : ℂ} (hz : |z.im| ≤ s) :
    fourierSeries (fun k => stripFourierCoeff f k 0) z = f z := by
  letI : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  let y := z.im
  have hy : |y| < r := hz.trans_lt hsr
  let g : ℝ → ℂ := fun x => f ((x : ℂ) + y * Complex.I)
  have hg : Continuous g := by
    let l : ℝ → ℂ := fun x => (x : ℂ) + y * Complex.I
    have hl : Continuous l := by unfold l; fun_prop
    have hm : MapsTo l univ (fourierStrip r) := by
      intro x _
      change |((x : ℂ) + y * Complex.I).im| < r
      simpa [Complex.mul_im] using hy
    exact continuousOn_univ.1 (hf.continuousOn.comp hl.continuousOn hm)
  have hgp : Periodic g 1 := by
    intro x
    unfold g
    rw [Complex.ofReal_add, Complex.ofReal_one]
    convert hper ((x : ℂ) + y * Complex.I) using 2
    ring
  let G : C(AddCircle (1 : ℝ), ℂ) := ⟨hgp.lift, continuous_coinduced_dom.2 hg⟩
  have hG (x : ℝ) : G (x : AddCircle (1 : ℝ)) = g x := rfl
  have he (k : ℤ) : fourierCoeff G k =
      stripFourierCoeff f k 0 * (Real.exp (-(2 * Real.pi * (k : ℝ) * y)) : ℂ) := by
    rw [fourierCoeff_eq_intervalIntegral _ _ 0, zero_add, div_one, one_smul,
      ← stripFourierCoeff_shift hf hper hy k]
    simp only [fourierMode_coe, smul_eq_mul, hG]
    rw [stripFourierCoeff]
    refine Eq.trans ?_ (intervalIntegral.integral_mul_const (a := (0 : ℝ)) (b := 1)
      (μ := MeasureTheory.volume) (Real.exp (-(2 * Real.pi * (k : ℝ) * y)) : ℂ)
      (fun x : ℝ => f ((x : ℂ) + y * Complex.I) * fourierMode (-k) ((x : ℂ) + y * Complex.I)))
    congr 1
    funext x
    rw [fourierMode_split]
    change _ = f ((x : ℂ) + y * Complex.I) *
      (fourierMode (-k) (x : ℂ) * _) * _
    have hcancel : ((Real.exp (-(2 * Real.pi * ((-k : ℤ) : ℝ) * y)) : ℝ) : ℂ) *
        (Real.exp (-(2 * Real.pi * (k : ℝ) * y)) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, ← Complex.ofReal_one]
      congr 1
      rw [← Real.exp_zero]
      congr 1
      rw [Int.cast_neg]
      ring
    change fourierMode (-k) (x : ℂ) * f ((x : ℂ) + y * Complex.I) = _
    rw [mul_comm (fourierMode _ _) (f _)]
    rw [← mul_assoc (f _) (fourierMode _ _) _, mul_assoc (f _ * fourierMode _ _),
      hcancel, mul_one]
  have hGc : Summable (fourierCoeff G) := by
    apply hcoeff.of_norm_bounded
    intro k
    rw [he, norm_mul]
    have hlim := norm_fourierMode_le hz k
    rw [← Complex.re_add_im z, fourierMode_split, norm_mul] at hlim
    have hunit : ‖fourierMode k (z.re : ℂ)‖ = 1 := by
      rw [fourierMode, mul_assoc, ← Complex.ofReal_mul, Complex.norm_exp_I_mul_ofReal]
    rw [hunit, one_mul] at hlim
    exact mul_le_mul_of_nonneg_left hlim (norm_nonneg _)
  have hh := (has_pointwise_sum_fourier_series_of_summable hGc (z.re : AddCircle (1 : ℝ))).tsum_eq
  simp only [he, fourierMode_coe, smul_eq_mul, hG] at hh
  unfold fourierSeries
  calc
    _ = ∑' k : ℤ, (stripFourierCoeff f k 0 * (Real.exp (-(2 * Real.pi * (k : ℝ) * y)) : ℂ)) *
          fourierMode k (z.re : ℂ) := by
      apply tsum_congr
      intro k
      calc
        _ = stripFourierCoeff f k 0 * fourierMode k ((z.re : ℂ) + y * Complex.I) :=
          congrArg (fun w => stripFourierCoeff f k 0 * fourierMode k w) (Complex.re_add_im z).symm
        _ = _ := by rw [fourierMode_split]; ring
    _ = g z.re := hh
    _ = f z := congrArg f (Complex.re_add_im z)

/-- The literal zero-mean cohomological equation on analytic periodic
functions. Width `t` controls the original datum, `r` the recovered
coefficient mass, and `s` the solution. -/
theorem analytic_rotation_solve {R t r s M γ τ α : ℝ}
    (hs : 0 < s) (hsr : s < r) (hrt : r < t) (htR : t < R)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ) {p : ℕ} (hp : τ ≤ p)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (fourierStrip R)) (hper : Periodic f 1)
    (hM : ∀ z, |z.im| ≤ t → ‖f z‖ ≤ M) (hmean : (∫ x : ℝ in 0..1, f (x : ℂ)) = 0) :
    ∃ u : ℂ → ℂ, AnalyticOnNhd ℂ u (fourierStrip s) ∧ Periodic u 1 ∧
      (∀ z, |z.im| ≤ s → u (z + (α : ℂ)) - u z = f z) ∧
      (∀ z, |z.im| ≤ s →
        let q := Real.exp (-(2 * Real.pi * (t - r)))
        ‖u z‖ ≤ ((p.factorial : ℝ) / (2 * Real.pi * (r - s)) ^ p) /
          (4 * γ) * (M * ((1 + q) / (1 - q)))) := by
  have ht : 0 ≤ t := hs.le.trans (hsr.le.trans hrt.le)
  let c := fun k : ℤ => stripFourierCoeff f k 0
  obtain ⟨hc, hMass⟩ := stripFourierCoeff_mass ht htR hrt hf hper hM
  have hc₀ : c 0 = 0 := by
    simpa [c, stripFourierCoeff, fourierMode] using hmean
  obtain ⟨_, _, ha, hperiod, he, hb⟩ := analytic_rotation_equation hsr hγ hα hp hc₀ hc
  refine ⟨fourierSeries (fun k => c k / rotationDivisor α k), ha, hperiod, ?_, ?_⟩
  · intro z hz
    rw [he z hz]
    exact fourierSeries_recovers_analytic (hrt.trans htR) hf hper hc (hz.trans hsr.le)
  · intro z hz
    have hgap := sub_pos.mpr hsr
    exact (hb z hz).trans (mul_le_mul_of_nonneg_left hMass (by positivity))

#print axioms fourierSeries_recovers_analytic
#print axioms analytic_rotation_solve

end
end BasinCrisis
