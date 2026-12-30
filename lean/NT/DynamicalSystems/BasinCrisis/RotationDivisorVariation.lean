import NT.DynamicalSystems.BasinCrisis.DiophantineAngles

namespace BasinCrisis

noncomputable section

/-- Variation of the actual circle Fourier divisor with the rotation angle. -/
theorem rotation_divisor_variation (α β : ℝ) (k : ℤ) :
    ‖rotationDivisor α k - rotationDivisor β k‖ ≤
      2 * Real.pi * (k.natAbs : ℝ) * |α - β| := by
  let t : ℝ := 2 * Real.pi * (k : ℝ)
  have he : Complex.I * ((t * α : ℝ) : ℂ) =
      Complex.I * ((t * (α - β) : ℝ) : ℂ) + Complex.I * ((t * β : ℝ) : ℂ) := by
    push_cast
    ring
  change ‖(Complex.exp (Complex.I * ((t * α : ℝ) : ℂ)) - 1) -
    (Complex.exp (Complex.I * ((t * β : ℝ) : ℂ)) - 1)‖ ≤ _
  rw [sub_sub_sub_cancel_right, he, Complex.exp_add, ← sub_one_mul, norm_mul,
    Complex.norm_exp_I_mul_ofReal, mul_one]
  calc
    _ ≤ ‖t * (α - β)‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
    _ = _ := by
      rw [Real.norm_eq_abs, abs_mul]
      congr 1
      simp only [t, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num),
        abs_of_pos Real.pi_pos, Nat.cast_natAbs, Int.cast_abs]

/-- In the common Diophantine set, the reciprocal loses two divisors
and one factor of the frequency when the rotation parameter varies. -/
theorem inverse_rotation_divisor_variation {γ τ α β : ℝ}
    (hγ : 0 < γ) (hα : α ∈ diophantineAngles γ τ) (hβ : β ∈ diophantineAngles γ τ)
    {k : ℤ} (hk : k ≠ 0) :
    ‖(rotationDivisor α k)⁻¹ - (rotationDivisor β k)⁻¹‖ ≤
      (2 * Real.pi * (k.natAbs : ℝ) * |α - β|) / (4 * (γ / (k.natAbs : ℝ) ^ τ)) ^ 2 := by
  let d := 4 * (γ / (k.natAbs : ℝ) ^ τ)
  have hkn : 0 < k.natAbs := by omega
  have hd : 0 < d := by dsimp [d]; positivity
  have da : d ≤ ‖rotationDivisor α k‖ := diophantine_signed_divisor hα hk
  have db : d ≤ ‖rotationDivisor β k‖ := diophantine_signed_divisor hβ hk
  have ha := norm_pos_iff.mp (hd.trans_le da)
  have hb := norm_pos_iff.mp (hd.trans_le db)
  have he : (rotationDivisor α k)⁻¹ - (rotationDivisor β k)⁻¹ =
      (rotationDivisor β k - rotationDivisor α k) /
        (rotationDivisor α k * rotationDivisor β k) := by
    field_simp [ha, hb]
  rw [he, norm_div, norm_mul, norm_sub_rev]
  change _ ≤ _ / d ^ 2
  have hd₂ : d ^ 2 ≤ ‖rotationDivisor α k‖ * ‖rotationDivisor β k‖ := by
    rw [pow_two]
    exact mul_le_mul da db hd.le (norm_nonneg _)
  exact (div_le_div_of_nonneg_left (norm_nonneg _) (sq_pos_of_pos hd) hd₂).trans
    (div_le_div_of_nonneg_right (rotation_divisor_variation α β k) (sq_nonneg _))

#print axioms rotation_divisor_variation
#print axioms inverse_rotation_divisor_variation

end
end BasinCrisis
