import NT.MathematicalPhysics.ExternalPotentials.DiagonalEntryWick

namespace KontsevichExternal

noncomputable section

open scoped NNReal BigOperators
variable {n : ℕ}

def inversePrecision (lam : Fin n → ℝ≥0) (i : Fin n) : ℂ :=
  (((lam i:ℝ):ℂ))⁻¹

theorem weighted_entry_covariance (lam : Fin n → ℝ≥0) (hl : ∀ i, 0 < lam i)
    (i j : Fin n) :
    (inversePrecision lam i ^ 3+inversePrecision lam i ^ 2*inversePrecision lam j) *
        entryCovariance lam i j =
      2*inversePrecision lam i ^ 3*inversePrecision lam j := by
  have hp (i : Fin n) : (0:ℝ)<(lam i:ℝ) := by exact_mod_cast hl i
  have hi : ((lam i:ℝ):ℂ) ≠ 0 := by exact_mod_cast (hp i).ne'
  have hj : ((lam j:ℝ):ℂ) ≠ 0 := by exact_mod_cast (hp j).ne'
  have hij : ((lam i:ℝ):ℂ)+((lam j:ℝ):ℂ) ≠ 0 := by
    exact_mod_cast (add_pos (hp i) (hp j)).ne'
  unfold inversePrecision entryCovariance
  field_simp
  ring

theorem weighted_entry_covariance_sum (lam : Fin n → ℝ≥0) (hl : ∀ i, 0 < lam i) :
    (∑ i, ∑ j, (inversePrecision lam i ^ 3+inversePrecision lam i ^ 2*inversePrecision lam j) *
        entryCovariance lam i j) =
      2*(∑ i, inversePrecision lam i ^ 3)*(∑ j, inversePrecision lam j) := by
  simp_rw [weighted_entry_covariance lam hl]
  calc
    _ = ∑ i, (2*inversePrecision lam i ^ 3)*(∑ j, inversePrecision lam j) := by
      simp only [Finset.mul_sum]
    _ = (∑ i, 2*inversePrecision lam i ^ 3)*(∑ j, inversePrecision lam j) := by
      rw [Finset.sum_mul]
    _ = _ := congrArg (fun z : ℂ => z*(∑ j, inversePrecision lam j))
      (Finset.mul_sum Finset.univ (fun i => inversePrecision lam i ^ 3) 2).symm

#print axioms weighted_entry_covariance_sum

end
end KontsevichExternal
