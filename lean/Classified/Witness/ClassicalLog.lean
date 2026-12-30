module

public import Witness.ClassicalParameters

@[expose] public section

open Real
namespace HS.AlmostSimple

theorem quotientMass_nonneg (t : ℕ) : 0 ≤ quotientMassBound t := by
  by_cases h : t = 0
  · simp [quotientMassBound,h]
  · rw [quotientMassBound,dif_neg h]
    refine (show 0 ≤ divisorRating t 1 by
      unfold divisorRating divisorSum
      exact div_nonneg (Nat.cast_nonneg _) (by norm_num)).trans ?_
    exact Finset.le_sup' _ (Nat.one_mem_divisors.mpr h)

namespace ClassicalCase

/-- The integer logarithm test uses the real estimate cited in the
manuscript, and the mass comparison is exact. -/
theorem mass_lt_one_of_test (c : ClassicalCase) (h : c.Valid) {b m : ℕ}
    (hTest : c.logTest b) (hm : 0 < m)
    (hNum : ((3*c.ell*b : ℕ) : ℚ) * quotientMassBound c.outer < m)
    {s : ℕ} (hs : 1 < s) (hSize : s ≤ c.field^c.dimension^2) {j : ℝ}
    (hj : j ≤ 3*c.ell*log (log (s:ℝ))/(m:ℝ)) :
    j * (quotientMassBound c.outer : ℝ) < 1 := by
  have hb : log (log (s:ℝ)) ≤ (b:ℝ) := log_log_le_of_order_screen (by exact_mod_cast hs)
    (by have := c.field_two_le h; omega : 1 < c.field) (by exact_mod_cast hSize) hTest
  have hM : (0:ℝ) ≤ (quotientMassBound c.outer:ℝ) := by exact_mod_cast quotientMass_nonneg c.outer
  have ht : (3*(c.ell:ℝ)*(b:ℝ)) * (quotientMassBound c.outer:ℝ) < (m:ℝ) := by
    exact_mod_cast hNum
  apply (mul_le_mul_of_nonneg_right hj hM).trans_lt
  rw [div_mul_eq_mul_div]
  apply (div_lt_one (by positivity : (0:ℝ) < (m:ℝ))).mpr
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 3*c.ell)) hM).trans_lt ht

end ClassicalCase
end HS.AlmostSimple
