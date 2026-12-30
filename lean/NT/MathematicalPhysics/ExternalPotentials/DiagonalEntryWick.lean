import NT.MathematicalPhysics.ExternalPotentials.EntryWick

namespace KontsevichExternal

noncomputable section

open MvPolynomial KontsevichPotential
open scoped NNReal
variable {n : ℕ}

private theorem wick_C_X_mul (w : Coord n → ℝ≥0) (c : ℂ) (z : Coord n) (p : Poly (Coord n)) :
    wick w (C c*X z*p)=(c*((w z:ℝ):ℂ))*wick w (pderiv z p) := by
  rw [mul_assoc,← smul_eq_C_mul,map_smul,wick_X_mul,smul_eq_mul]
  ring

private theorem wick_C_mul (w : Coord n → ℝ≥0) (c : ℂ) (p : Poly (Coord n)) :
    wick w (C c*p)=c*wick w p := by
  rw [← smul_eq_C_mul,map_smul,smul_eq_mul]


/-- Entry covariance in the diagonal-precision Hermitian Gaussian law. -/
def entryCovariance (lam : Fin n → ℝ≥0) (i j : Fin n) : ℂ :=
  2/(((lam i:ℝ):ℂ)+((lam j:ℝ):ℂ))

theorem wick_transposed_entry_at (lam : Fin n → ℝ≥0) (i j : Fin n) (p : Poly (Coord n)) :
    wick (coordinateVariance lam) (hermitianEntry j i*p) =
      entryCovariance lam i j * wick (coordinateVariance lam) (entryDiff i j p) := by
  rcases lt_trichotomy i j with h | h | h
  · rw [hermitianEntry_lower h,entryDiff_upper h,sub_mul,map_sub,map_sub]
    simp only [realVar,imagVar,reCoord,imCoord]
    rw [wick_X_mul,wick_C_X_mul,wick_C_mul,wick_C_mul]
    simp [entryCovariance,coordinateVariance,coordinatePrecision,div_eq_mul_inv]
    ring
  · subst j
    rw [hermitianEntry_diag,entryDiff_diag,diagVar,wick_X_mul]
    simp [entryCovariance,coordinateVariance,coordinatePrecision,← two_mul,div_eq_mul_inv,mul_inv_rev,
      mul_assoc]
    ring
  · rw [hermitianEntry_upper h,entryDiff_lower h,add_mul,map_add,map_add]
    simp only [realVar,imagVar,reCoord,imCoord]
    rw [wick_X_mul,wick_C_X_mul,wick_C_mul,wick_C_mul]
    simp [entryCovariance,coordinateVariance,coordinatePrecision,div_eq_mul_inv]
    rw [add_comm ((lam j : ℝ) : ℂ) ((lam i : ℝ) : ℂ)]
    ring

theorem wick_entry_pair (lam : Fin n → ℝ≥0) (i j : Fin n) :
    wick (coordinateVariance lam) (hermitianEntry i j * hermitianEntry j i) =
      entryCovariance lam i j := by
  rw [mul_comm,wick_transposed_entry_at,entryDiff_entry]
  simp

#print axioms wick_transposed_entry_at
#print axioms wick_entry_pair

end
end KontsevichExternal
