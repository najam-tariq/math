module

public import Witness.WeightedExtension
public import Witness.ClassicalLog

@[expose] public section

/-! Above degree fifteen a single estimate covers all ten families. -/
open Real Finset
namespace HS.AlmostSimple.Weighted
noncomputable section
open BinaryMass


theorem degree_growth {f : ℕ} (hf : 16 ≤ f) :
    (17 * (6*f))^24 < (2^f)^18 := by
  induction f, hf using Nat.le_induction with
  | base => decide +kernel
  | succ f hf ih =>
    have h : 16 * (17 * (6*(f+1))) ≤ 17 * (17 * (6*f)) := by omega
    have h1 := Nat.pow_le_pow_left h 24
    rw [mul_pow,mul_pow 17 (17 * (6*f))] at h1
    apply Nat.lt_of_mul_lt_mul_left (a:=16^24)
    refine h1.trans_lt ?_
    rw [pow_succ (2:ℕ) f,mul_pow (2^f:ℕ) 2]
    calc
      _ < 17^24 * (2^f)^18 := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ ≤ (16^24 * 2^18) * (2^f)^18 := Nat.mul_le_mul_right _ (by decide +kernel)
      _ = _ := by rw [mul_assoc,mul_comm (2^18:ℕ)]

theorem outer_crude (t : ℕ) : quotientMassBound t ≤ (t:ℚ) :=
  (quotientMassBound_le_card t).trans (by exact_mod_cast Nat.card_divisors_le_self t)

#print axioms degree_growth
theorem high_degree {t f q z : ℕ} (hf : 16 ≤ f) (ht : t ≤ 6*f)
    (hq : 2^f ≤ q) (hz : 18 ≤ z) : (17*quotientMassBound t)^24 < (q:ℚ)^z := by
  have hl : (1:ℕ) ≤ q := (Nat.one_le_pow f 2 (by decide)).trans hq
  have h1 := (degree_growth hf).trans_le ((Nat.pow_le_pow_left hq 18).trans
    (Nat.pow_le_pow_right hl hz))
  have he : quotientMassBound t ≤ (6:ℚ) * f := (outer_crude t).trans (by exact_mod_cast ht)
  exact (pow_le_pow_left₀ (mul_nonneg (by norm_num) (quotientMass_nonneg t))
    (mul_le_mul_of_nonneg_left he (by norm_num)) 24).trans_lt (by exact_mod_cast h1)

#print axioms high_degree

end
end HS.AlmostSimple.Weighted
