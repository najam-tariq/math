import NT.DynamicalSystems.BasinCrisis.DiophantineAngles

namespace BasinCrisis

open Set Function

noncomputable section

/-- The strip in the period-one coordinate. -/
def fourierStrip (s : ℝ) : Set ℂ := {z | |z.im| < s}

theorem isOpen_fourierStrip (s : ℝ) : IsOpen (fourierStrip s) :=
  isOpen_lt Complex.continuous_im.abs continuous_const

/-- The weight in the absolute Fourier coefficient norm on width `s`. -/
def fourierWeight (s : ℝ) (k : ℤ) : ℝ :=
  Real.exp (2 * Real.pi * s * (k.natAbs : ℝ))

def fourierMode (k : ℤ) (z : ℂ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * z)

def fourierSeries (f : ℤ → ℂ) (z : ℂ) : ℂ :=
  ∑' k : ℤ, f k * fourierMode k z

def fourierMass (s : ℝ) (f : ℤ → ℂ) : ℝ :=
  ∑' k : ℤ, ‖f k‖ * fourierWeight s k

theorem norm_fourierMode_le {s : ℝ} {z : ℂ} (hz : |z.im| ≤ s) (k : ℤ) :
    ‖fourierMode k z‖ ≤ fourierWeight s k := by
  rw [fourierMode, fourierWeight, Complex.norm_exp]
  apply Real.exp_le_exp.mpr
  rw [Complex.mul_re]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, one_mul, zero_add, sub_zero, zero_sub]
  calc
    _ ≤ |-(2 * Real.pi * (k : ℝ) * z.im)| := le_abs_self _
    _ = 2 * Real.pi * |z.im| * (k.natAbs : ℝ) := by
      simp only [abs_neg, abs_mul, Nat.cast_natAbs, Int.cast_abs,
        abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num), abs_of_pos Real.pi_pos]
      ring
    _ ≤ 2 * Real.pi * s * (k.natAbs : ℝ) := by gcongr

theorem fourierSeries_summable {s : ℝ} {f : ℤ → ℂ}
    (h : Summable (fun k => ‖f k‖ * fourierWeight s k)) {z : ℂ} (hz : |z.im| ≤ s) :
    Summable (fun k => f k * fourierMode k z) := by
  apply h.of_norm_bounded
  intro k
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_fourierMode_le hz k) (norm_nonneg _)

theorem fourierSeries_analytic {s : ℝ} {f : ℤ → ℂ}
    (h : Summable (fun k => ‖f k‖ * fourierWeight s k)) :
    AnalyticOnNhd ℂ (fourierSeries f) (fourierStrip s) := by
  apply DifferentiableOn.analyticOnNhd _ (isOpen_fourierStrip s)
  apply Complex.differentiableOn_tsum_of_summable_norm h _ (isOpen_fourierStrip s)
  · intro k z hz
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (norm_fourierMode_le (le_of_lt hz) k) (norm_nonneg _)
  · intro k
    exact (show Differentiable ℂ (fun z => f k * fourierMode k z) by
      unfold fourierMode
      fun_prop).differentiableOn

theorem norm_fourierSeries_le {s : ℝ} {f : ℤ → ℂ}
    (h : Summable (fun k => ‖f k‖ * fourierWeight s k)) {z : ℂ} (hz : |z.im| ≤ s) :
    ‖fourierSeries f z‖ ≤ fourierMass s f := by
  apply tsum_of_norm_bounded h.hasSum
  intro k
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (norm_fourierMode_le hz k) (norm_nonneg _)

theorem fourierMode_add_real (k : ℤ) (z : ℂ) (α : ℝ) :
    fourierMode k (z + (α : ℂ)) = fourierMode k z * (rotationDivisor α k + 1) := by
  rw [fourierMode, fourierMode, rotationDivisor, sub_add_cancel, mul_add, Complex.exp_add]
  congr 2
  push_cast
  ring

theorem fourierSeries_periodic (f : ℤ → ℂ) : Periodic (fourierSeries f) 1 := by
  intro z
  unfold fourierSeries
  apply tsum_congr
  intro k
  have h : rotationDivisor 1 k + 1 = 1 := by
    rw [rotationDivisor, sub_add_cancel, mul_one]
    convert Complex.exp_int_mul_two_pi_mul_I k using 2
    push_cast
    ring
  simpa only [Complex.ofReal_one, h, mul_one] using
    congrArg (fun w => f k * w) (fourierMode_add_real k z 1)

/-- Even after a power of the frequency is lost, an explicit exponential
buffer controls that power everywhere, including at frequency zero. -/
theorem fourier_polynomial_buffer {r s : ℝ} (hrs : s < r) (p : ℕ) (k : ℤ) :
    (k.natAbs : ℝ) ^ p * fourierWeight s k ≤
      ((p.factorial : ℝ) / (2 * Real.pi * (r - s)) ^ p) * fourierWeight r k := by
  let d := 2 * Real.pi * (r - s)
  let n : ℝ := k.natAbs
  have hgap := sub_pos.mpr hrs
  have hd : 0 < d := by dsimp [d]; positivity
  have hdₚ : 0 < d ^ p := pow_pos hd p
  have hp : (0 : ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
  have hdN : 0 ≤ d * n := mul_nonneg hd.le (Nat.cast_nonneg _)
  have hb := (div_le_iff₀ hp).mp (Real.pow_div_factorial_le_exp _ hdN p)
  rw [mul_pow] at hb
  have hpow : n ^ p ≤ ((p.factorial : ℝ) / d ^ p) * Real.exp (d * n) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hdₚ]
    simpa only [mul_comm] using hb
  have hWeight : Real.exp (d * n) * fourierWeight s k = fourierWeight r k := by
    unfold fourierWeight
    rw [← Real.exp_add]
    congr 1
    dsimp [d, n]
    ring
  calc
    _ ≤ (((p.factorial : ℝ) / d ^ p) * Real.exp (d * n)) * fourierWeight s k :=
      mul_le_mul_of_nonneg_right hpow (Real.exp_pos _).le
    _ = _ := by rw [mul_assoc, hWeight]

theorem rotation_coefficient_loss {γ τ α : ℝ} (hγ : 0 < γ)
    (hα : α ∈ diophantineAngles γ τ) {p : ℕ} (hp : τ ≤ p) (f : ℤ → ℂ) {k : ℤ} (hk : k ≠ 0) :
    ‖f k / rotationDivisor α k‖ ≤
      (4 * γ)⁻¹ * (k.natAbs : ℝ) ^ p * ‖f k‖ := by
  have hn : 0 < k.natAbs := by omega
  have hn' : (1 : ℝ) ≤ k.natAbs := by exact_mod_cast hn
  have hnτ : 0 < (k.natAbs : ℝ) ^ τ := Real.rpow_pos_of_pos (zero_lt_one.trans_le hn') _
  have hb : 0 < 4 * (γ / (k.natAbs : ℝ) ^ τ) := by positivity
  have hpow := Real.rpow_le_rpow_of_exponent_le hn' hp
  rw [Real.rpow_natCast] at hpow
  rw [norm_div]
  calc
    _ ≤ ‖f k‖ / (4 * (γ / (k.natAbs : ℝ) ^ τ)) :=
      div_le_div_of_nonneg_left (norm_nonneg _) hb (diophantine_signed_divisor hα hk)
    _ = (4 * γ)⁻¹ * (k.natAbs : ℝ) ^ τ * ‖f k‖ := by field_simp
    _ ≤ _ := by gcongr

theorem analytic_rotation_equation {s r γ τ α : ℝ} (hrs : s < r)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ) {p : ℕ} (hp : τ ≤ p)
    {f : ℤ → ℂ} (hzero : f 0 = 0) (hf : Summable (fun k => ‖f k‖ * fourierWeight r k)) :
    let u := fun k : ℤ => f k / rotationDivisor α k
    u 0 = 0 ∧ Summable (fun k => ‖u k‖ * fourierWeight s k) ∧
      AnalyticOnNhd ℂ (fourierSeries u) (fourierStrip s) ∧ Periodic (fourierSeries u) 1 ∧
      (∀ z, |z.im| ≤ s → fourierSeries u (z + (α : ℂ)) - fourierSeries u z = fourierSeries f z) ∧
      (∀ z, |z.im| ≤ s → ‖fourierSeries u z‖ ≤
        ((p.factorial : ℝ) / (2 * Real.pi * (r - s)) ^ p) / (4 * γ) * fourierMass r f) := by
  dsimp only
  let u := fun k : ℤ => f k / rotationDivisor α k
  let C := ((p.factorial : ℝ) / (2 * Real.pi * (r - s)) ^ p) / (4 * γ)
  have hgap := sub_pos.mpr hrs
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hb (k : ℤ) : ‖u k‖ * fourierWeight s k ≤ C * (‖f k‖ * fourierWeight r k) := by
    by_cases hk : k = 0
    · simp only [hk, u, hzero, zero_div, norm_zero, zero_mul, mul_zero, le_refl]
    calc
      _ ≤ ((4 * γ)⁻¹ * (k.natAbs : ℝ) ^ p * ‖f k‖) * fourierWeight s k :=
        mul_le_mul_of_nonneg_right (rotation_coefficient_loss hγ hα hp f hk) (Real.exp_pos _).le
      _ = ((4 * γ)⁻¹ * ‖f k‖) * ((k.natAbs : ℝ) ^ p * fourierWeight s k) := by ring
      _ ≤ ((4 * γ)⁻¹ * ‖f k‖) *
          (((p.factorial : ℝ) / (2 * Real.pi * (r - s)) ^ p) * fourierWeight r k) :=
        mul_le_mul_of_nonneg_left (fourier_polynomial_buffer hrs p k) (by positivity)
      _ = _ := by dsimp [C]; rw [div_eq_mul_inv]; ring
  have hM := hf.mul_left C
  have hu : Summable (fun k => ‖u k‖ * fourierWeight s k) := by
    apply hM.of_norm_bounded
    intro k
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (show 0 ≤ fourierWeight s k from (Real.exp_pos _).le))]
    exact hb k
  have hsolve (k : ℤ) : u k * rotationDivisor α k = f k := by
    by_cases hk : k = 0
    · simp [hk, u, hzero]
    have hn : 0 < k.natAbs := by omega
    have hh : 0 < 4 * (γ / (k.natAbs : ℝ) ^ τ) := by positivity
    have hne := norm_pos_iff.mp (hh.trans_le (diophantine_signed_divisor hα hk))
    exact div_mul_cancel₀ _ hne
  refine ⟨by simp [hzero], hu, fourierSeries_analytic hu, fourierSeries_periodic u, ?_, ?_⟩
  · intro z hz
    have hza : |(z + (α : ℂ)).im| ≤ s := by simpa using hz
    unfold fourierSeries
    rw [← (fourierSeries_summable hu hza).tsum_sub (fourierSeries_summable hu hz)]
    apply tsum_congr
    intro k
    change u k * fourierMode k (z + (α : ℂ)) - u k * fourierMode k z = _
    rw [fourierMode_add_real, ← hsolve k]
    ring
  · intro z hz
    change ‖fourierSeries u z‖ ≤ C * fourierMass r f
    apply (norm_fourierSeries_le hu hz).trans
    unfold fourierMass
    rw [← hf.tsum_mul_left]
    exact hu.tsum_le_tsum hb hM

#print axioms fourierSeries_analytic
#print axioms fourierSeries_periodic
#print axioms fourier_polynomial_buffer
#print axioms analytic_rotation_equation

end
end BasinCrisis
