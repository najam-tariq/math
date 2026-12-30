import NT.DynamicalSystems.BasinCrisis.FourierStrip

namespace BasinCrisis

open Set Function
open scoped Interval

noncomputable section

/-- The coefficient of a period-one function, computed on a horizontal
contour while keeping the weight in the original complex coordinate. -/
def stripFourierCoeff (f : ℂ → ℂ) (k : ℤ) (y : ℝ) : ℂ :=
  ∫ x : ℝ in 0..1, f ((x : ℂ) + y * Complex.I) * fourierMode (-k) ((x : ℂ) + y * Complex.I)

private theorem int_mode_period_one (k : ℤ) : rotationDivisor 1 k + 1 = 1 := by
  rw [rotationDivisor, sub_add_cancel, mul_one]
  convert Complex.exp_int_mul_two_pi_mul_I k using 2
  push_cast
  ring

/-- The two vertical sides cancel because both the function and the
integrand's integer Fourier mode have period one. -/
theorem stripFourierCoeff_shift {r : ℝ} {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (fourierStrip r)) (hper : Periodic f 1)
    {y : ℝ} (hy : |y| < r) :
    ∀ k : ℤ, stripFourierCoeff f k y = stripFourierCoeff f k 0 := by
  intro k
  let g := fun w : ℂ => f w * fourierMode (-k) w
  have hperg : Periodic g 1 := by
    intro w
    change f (w + 1) * fourierMode (-k) (w + 1) = f w * fourierMode (-k) w
    rw [hper w, ← Complex.ofReal_one, fourierMode_add_real, int_mode_period_one, mul_one]
  have hg : DifferentiableOn ℂ g (fourierStrip r) := by
    apply hf.mul
    exact (show Differentiable ℂ (fourierMode (-k)) by unfold fourierMode; fun_prop).differentiableOn
  have hdy : DifferentiableOn ℂ g
      ([[((0 : ℂ)).re, ((1 : ℂ) + y * Complex.I).re]] ×ℂ
      [[((0 : ℂ)).im, ((1 : ℂ) + y * Complex.I).im]]) := by
    apply hg.mono
    intro w hw
    have hv : w.im ∈ uIcc (0 : ℝ) y := by
      simpa [Complex.reProdIm, Complex.mul_im] using hw.2
    change |w.im| < r
    have hh := (abs_lt.1 hy)
    have hr : 0 < r := (abs_nonneg y).trans_lt hy
    rw [mem_uIcc] at hv
    rcases hv with hv | hv
    · exact abs_lt.2 ⟨(neg_neg_of_pos hr).trans_le hv.1, hv.2.trans_lt hh.2⟩
    · exact abs_lt.2 ⟨hh.1.trans_le hv.1, hv.2.trans_lt hr⟩
  have hh := Complex.integral_boundary_rect_eq_zero_of_differentiableOn g
    (0 : ℂ) ((1 : ℂ) + y * Complex.I) hdy
  have side : ∀ t : ℝ, g (1 + (t : ℂ) * Complex.I) = g ((t : ℂ) * Complex.I) := by
    intro t
    rw [add_comm, hperg]
  have hh' : (∫ x : ℝ in 0..1, g ((x : ℂ))) -
      (∫ x : ℝ in 0..1, g ((x : ℂ) + y * Complex.I)) = 0 := by
    simpa [Complex.mul_re, Complex.mul_im, side] using hh
  simpa [stripFourierCoeff, g] using (sub_eq_zero.mp hh').symm

private theorem norm_negative_mode_on_line (k : ℤ) (x y : ℝ) :
    ‖fourierMode (-k) ((x : ℂ) + y * Complex.I)‖ = Real.exp (2 * Real.pi * (k : ℝ) * y) := by
  rw [fourierMode, Complex.norm_exp]
  congr 1
  simp [Complex.mul_re, Complex.mul_im]

/-- A holomorphic periodic function bounded on a wider strip has
exponentially decaying Fourier coefficients. -/
theorem stripFourierCoeff_exponential_decay {r t M : ℝ} (ht : 0 ≤ t) (htr : t < r)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (fourierStrip r)) (hper : Periodic f 1)
    (hM : ∀ z, |z.im| ≤ t → ‖f z‖ ≤ M) (k : ℤ) :
    ‖stripFourierCoeff f k 0‖ ≤ M * Real.exp (-(2 * Real.pi * t * (k.natAbs : ℝ))) := by
  let y : ℝ := if 0 ≤ k then -t else t
  have hy : |y| = t := by
    dsimp [y]
    split <;> simp [abs_of_nonneg ht]
  have he : (k : ℝ) * y = -(t * (k.natAbs : ℝ)) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
    dsimp [y]
    split
    · rename_i hk
      rw [abs_of_nonneg (by exact_mod_cast hk : 0 ≤ (k : ℝ))]
      ring
    · rename_i hk
      rw [abs_of_neg (by exact_mod_cast lt_of_not_ge hk : (k : ℝ) < 0)]
      ring
  rw [← stripFourierCoeff_shift hf hper (hy ▸ htr) k]
  unfold stripFourierCoeff
  have hh : ∀ x ∈ Ι (0 : ℝ) 1,
      ‖f ((x : ℂ) + y * Complex.I) * fourierMode (-k) ((x : ℂ) + y * Complex.I)‖ ≤
      M * Real.exp (-(2 * Real.pi * t * (k.natAbs : ℝ))) := by
    intro x _
    have hx : |(((x : ℂ) + y * Complex.I) : ℂ).im| ≤ t := by
      simp [Complex.mul_im, hy]
    rw [norm_mul, norm_negative_mode_on_line, mul_assoc, he]
    have hring : 2 * Real.pi * -(t * (k.natAbs : ℝ)) = -(2 * Real.pi * t * (k.natAbs : ℝ)) := by ring
    rw [hring]
    exact mul_le_mul_of_nonneg_right (hM _ hx) (Real.exp_pos _).le
  simpa using intervalIntegral.norm_integral_le_of_norm_le_const hh

/-- The sum of the two geometric tails at a fixed exponential gap. -/
private theorem two_sided_geometric {q : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q < 1) :
    Summable (fun k : ℤ => q ^ k.natAbs) ∧
      (∑' k : ℤ, q ^ k.natAbs) = (1 + q) / (1 - q) := by
  have hg : Summable (fun n : ℕ => q ^ n) := summable_geometric_of_lt_one hq₀ hq₁
  have hgs : Summable (fun k : ℤ => q ^ k.natAbs) := by
    apply summable_int_iff_summable_nat_and_neg.2
    simpa using And.intro hg hg
  refine ⟨hgs, ?_⟩
  rw [← tsum_nat_add_neg_add_one hgs]
  have he (n : ℕ) : q ^ (n : ℤ).natAbs + q ^ (-(↑n + 1 : ℤ)).natAbs =
      (1 + q) * q ^ n := by
    have hn : (-(↑n + 1 : ℤ)).natAbs = n + 1 := by
      simp only [Int.natAbs_neg, ← Int.natCast_one, ← Int.natCast_add, Int.natAbs_natCast]
    rw [Int.natAbs_natCast, hn, pow_succ]
    ring
  simp_rw [he]
  rw [hg.tsum_mul_left, tsum_geometric_of_lt_one hq₀ hq₁, div_eq_mul_inv]

/-- A bounded analytic datum on width `t` supplies the absolute
Fourier coefficient norm at every smaller width. The two geometric
tails give an explicit bound in terms of the original supremum. -/
theorem stripFourierCoeff_mass {r t s M : ℝ} (ht : 0 ≤ t) (htr : t < r) (hst : s < t)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (fourierStrip r)) (hper : Periodic f 1)
    (hM : ∀ z, |z.im| ≤ t → ‖f z‖ ≤ M) :
    let q := Real.exp (-(2 * Real.pi * (t - s)))
    Summable (fun k : ℤ => ‖stripFourierCoeff f k 0‖ * fourierWeight s k) ∧
      fourierMass s (fun k => stripFourierCoeff f k 0) ≤ M * ((1 + q) / (1 - q)) := by
  dsimp only
  let q := Real.exp (-(2 * Real.pi * (t - s)))
  have hpos := sub_pos.mpr hst
  have hq : q < 1 := Real.exp_lt_one_iff.2 (by
    exact neg_neg_of_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) hpos))
  obtain ⟨hgs, htotal⟩ := two_sided_geometric (Real.exp_pos (-(2 * Real.pi * (t - s)))).le hq
  have hb (k : ℤ) : ‖stripFourierCoeff f k 0‖ * fourierWeight s k ≤ M * q ^ k.natAbs := by
    calc
      _ ≤ (M * Real.exp (-(2 * Real.pi * t * (k.natAbs : ℝ)))) * fourierWeight s k :=
        mul_le_mul_of_nonneg_right (stripFourierCoeff_exponential_decay ht htr hf hper hM k)
          (Real.exp_pos _).le
      _ = _ := by
        rw [fourierWeight, mul_assoc, ← Real.exp_add]
        dsimp [q]
        rw [← Real.exp_nat_mul]
        congr 2
        ring
  have hc : Summable (fun k : ℤ => ‖stripFourierCoeff f k 0‖ * fourierWeight s k) := by
    apply (hgs.mul_left M).of_norm_bounded
    intro k
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _)
      (show 0 ≤ fourierWeight s k from (Real.exp_pos _).le))]
    exact hb k
  refine ⟨hc, ?_⟩
  change fourierMass s _ ≤ M * ((1 + q) / (1 - q))
  rw [← htotal, ← hgs.tsum_mul_left]
  exact hc.tsum_le_tsum hb (hgs.mul_left M)

theorem stripFourierCoeff_summable {r t s M : ℝ} (ht : 0 ≤ t) (htr : t < r) (hst : s < t)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (fourierStrip r)) (hper : Periodic f 1)
    (hM : ∀ z, |z.im| ≤ t → ‖f z‖ ≤ M) :
    Summable (fun k : ℤ => ‖stripFourierCoeff f k 0‖ * fourierWeight s k) :=
  (stripFourierCoeff_mass ht htr hst hf hper hM).1

/-- The geometric Fourier mass costs at most one additional power of
the strip gap in the supremum norm. -/
theorem fourier_geometric_gap_bound {σ : ℝ} (hσ : 0 < σ) :
    let q := Real.exp (-(2 * Real.pi * σ))
    (1 + q) / (1 - q) ≤ 1 + 2 / (2 * Real.pi * σ) := by
  dsimp only
  let d := 2 * Real.pi * σ
  have hd : 0 < d := by dsimp [d]; positivity
  have he : d ≤ Real.exp d - 1 := by linarith [Real.add_one_le_exp d]
  have he₀ := hd.trans_le he
  have hx := (Real.exp_pos d).ne'
  change (1 + Real.exp (-d)) / (1 - Real.exp (-d)) ≤ _
  rw [Real.exp_neg]
  have hfactor : (1 + (Real.exp d)⁻¹) / (1 - (Real.exp d)⁻¹) =
      1 + 2 / (Real.exp d - 1) := by
    have hi : 1 - (Real.exp d)⁻¹ ≠ 0 := by
      have hp : 1 < Real.exp d := by linarith
      exact (sub_pos.mpr (inv_lt_one_of_one_lt₀ hp)).ne'
    field_simp [hx, he₀.ne', hi]
    <;> ring
  rw [hfactor]
  exact add_le_add le_rfl (div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hd he)

#print axioms stripFourierCoeff_shift
#print axioms stripFourierCoeff_exponential_decay
#print axioms stripFourierCoeff_mass
#print axioms fourier_geometric_gap_bound
#print axioms stripFourierCoeff_summable

end
end BasinCrisis
