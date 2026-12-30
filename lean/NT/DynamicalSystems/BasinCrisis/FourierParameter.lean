import NT.DynamicalSystems.BasinCrisis.FourierStrip
import NT.DynamicalSystems.BasinCrisis.RotationDivisorVariation

namespace BasinCrisis

noncomputable section

/-- Explicit loss for a natural power of a frequency across a strip gap. -/
def fourierPowerLoss (p : ℕ) (σ : ℝ) : ℝ :=
  (p.factorial : ℝ) / (2 * Real.pi * σ) ^ p

/-- Difference of two scalar Fourier corrections, allowing the right-hand
side as well as the rotation parameter to change. -/
theorem rotation_coefficient_variation {γ τ α β : ℝ} (hγ : 0 < γ)
    (hα : α ∈ diophantineAngles γ τ) (hβ : β ∈ diophantineAngles γ τ)
    {p : ℕ} (hp : τ ≤ p) (f g : ℤ → ℂ) {k : ℤ} (hk : k ≠ 0) :
    ‖f k / rotationDivisor α k - g k / rotationDivisor β k‖ ≤
      (4 * γ)⁻¹ * (k.natAbs : ℝ) ^ p * ‖f k - g k‖ +
      (2 * Real.pi / (4 * γ) ^ 2) * (k.natAbs : ℝ) ^ (2 * p + 1) * ‖g k‖ * |α - β| := by
  let n : ℝ := k.natAbs
  have hkn : 0 < k.natAbs := by omega
  have hn : 1 ≤ n := by dsimp [n]; exact_mod_cast hkn
  have hnτ : 0 < n ^ τ := Real.rpow_pos_of_pos (zero_lt_one.trans_le hn) τ
  have hpow : n ^ τ ≤ n ^ p := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hn hp
  have hsq : (n ^ τ) ^ 2 ≤ (n ^ p) ^ 2 := by gcongr
  set a := rotationDivisor α k
  set b := rotationDivisor β k
  have hid : f k / a - g k / b = (f k - g k) / a + g k * (a⁻¹ - b⁻¹) := by
    simp only [div_eq_mul_inv]
    ring
  have hleft : ‖(f k - g k) / a‖ ≤ (4 * γ)⁻¹ * n ^ p * ‖f k - g k‖ :=
    rotation_coefficient_loss hγ hα hp (fun j => f j - g j) hk
  have hright : ‖g k * (a⁻¹ - b⁻¹)‖ ≤
      (2 * Real.pi / (4 * γ) ^ 2) * n ^ (2 * p + 1) * ‖g k‖ * |α - β| := by
    rw [norm_mul]
    calc
      _ ≤ ‖g k‖ * ((2 * Real.pi * n * |α - β|) / (4 * (γ / n ^ τ)) ^ 2) :=
        mul_le_mul_of_nonneg_left (inverse_rotation_divisor_variation hγ hα hβ hk) (norm_nonneg _)
      _ = ((2 * Real.pi / (4 * γ) ^ 2) * n * ‖g k‖ * |α - β|) * (n ^ τ) ^ 2 := by
        field_simp
      _ ≤ ((2 * Real.pi / (4 * γ) ^ 2) * n * ‖g k‖ * |α - β|) * (n ^ p) ^ 2 :=
        mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = _ := by rw [pow_add, pow_one, Nat.mul_comm 2 p, pow_mul]; ring
  rw [hid]
  exact (norm_add_le _ _).trans (add_le_add hleft hright)

/-- The actual Fourier series correction on the smaller strip satisfies a
uniform parameter difference estimate. The coefficient data may also vary
with the angle; their change is measured on the original strip. -/
theorem analytic_rotation_equation_variation {r s γ τ α β : ℝ} (hrs : s < r)
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ) (hβ : β ∈ diophantineAngles γ τ)
    {p : ℕ} (hp : τ ≤ p) {f g : ℤ → ℂ} (hf₀ : f 0 = 0) (hg₀ : g 0 = 0)
    (hf : Summable (fun k => ‖f k‖ * fourierWeight r k))
    (hg : Summable (fun k => ‖g k‖ * fourierWeight r k))
    (hd : Summable (fun k => ‖f k - g k‖ * fourierWeight r k))
    {z : ℂ} (hz : |z.im| ≤ s) :
    ‖fourierSeries (fun k => f k / rotationDivisor α k) z -
       fourierSeries (fun k => g k / rotationDivisor β k) z‖ ≤
      (fourierPowerLoss p (r - s) / (4 * γ)) * fourierMass r (fun k => f k - g k) +
      ((2 * Real.pi / (4 * γ) ^ 2) * fourierPowerLoss (2 * p + 1) (r - s) * |α - β|) *
        fourierMass r g := by
  let u := fun k => f k / rotationDivisor α k
  let v := fun k => g k / rotationDivisor β k
  let A := fourierPowerLoss p (r - s) / (4 * γ)
  let B := (2 * Real.pi / (4 * γ) ^ 2) * fourierPowerLoss (2 * p + 1) (r - s) * |α - β|
  change ‖fourierSeries u z - fourierSeries v z‖ ≤ _
  have hu := (analytic_rotation_equation hrs hγ hα hp hf₀ hf).2.1
  have hv := (analytic_rotation_equation hrs hγ hβ hp hg₀ hg).2.1
  have hb (k : ℤ) : ‖u k - v k‖ * fourierWeight s k ≤
      A * (‖f k - g k‖ * fourierWeight r k) + B * (‖g k‖ * fourierWeight r k) := by
    by_cases hk : k = 0
    · simp [hk, u, v, hf₀, hg₀]
    let n : ℝ := k.natAbs
    let a := (4 * γ)⁻¹ * ‖f k - g k‖
    let b := (2 * Real.pi / (4 * γ) ^ 2) * ‖g k‖ * |α - β|
    have ha : 0 ≤ a := by dsimp [a]; positivity
    have hb₀ : 0 ≤ b := by dsimp [b]; positivity
    have hW : 0 ≤ fourierWeight s k := (Real.exp_pos _).le
    calc
      _ ≤ ((4 * γ)⁻¹ * n ^ p * ‖f k - g k‖ +
          (2 * Real.pi / (4 * γ) ^ 2) * n ^ (2 * p + 1) * ‖g k‖ * |α - β|) * fourierWeight s k :=
        mul_le_mul_of_nonneg_right (rotation_coefficient_variation hγ hα hβ hp f g hk) hW
      _ = a * (n ^ p * fourierWeight s k) + b * (n ^ (2 * p + 1) * fourierWeight s k) := by
        dsimp [a, b]
        ring
      _ ≤ a * (fourierPowerLoss p (r - s) * fourierWeight r k) +
          b * (fourierPowerLoss (2 * p + 1) (r - s) * fourierWeight r k) :=
        add_le_add (mul_le_mul_of_nonneg_left (fourier_polynomial_buffer hrs p k) ha)
          (mul_le_mul_of_nonneg_left (fourier_polynomial_buffer hrs (2 * p + 1) k) hb₀)
      _ = _ := by dsimp [a, b, A, B]; rw [div_eq_mul_inv (fourierPowerLoss _ _)]; ring
  have hTerms := (hd.mul_left A).add (hg.mul_left B)
  have hsum k : ‖(u k - v k) * fourierMode k z‖ ≤
      A * (‖f k - g k‖ * fourierWeight r k) + B * (‖g k‖ * fourierWeight r k) := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left (norm_fourierMode_le hz k) (norm_nonneg _)).trans (hb k)
  have hts := tsum_of_norm_bounded hTerms.hasSum hsum
  rw [(hd.mul_left A).tsum_add (hg.mul_left B)] at hts
  rw [(hd.tsum_mul_left A), (hg.tsum_mul_left B)] at hts
  unfold fourierSeries
  rw [← (fourierSeries_summable hu hz).tsum_sub (fourierSeries_summable hv hz)]
  simp only [sub_mul] at hts
  exact hts

#print axioms rotation_coefficient_variation
#print axioms analytic_rotation_equation_variation

end
end BasinCrisis
