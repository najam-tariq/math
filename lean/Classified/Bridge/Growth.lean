module
public import Bridge.EFields
public section
namespace HS.Classified
open HS.AlmostSimple HS.AlmostSimple.Weighted
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem eventual {C b e f : ℕ} (hf : 16 ≤ f)
    (h16 : (C*16:ℕ)^24 < (b^16)^e) (hge : 5 ≤ b^e) :
    (C*f)^24 < (b^f)^e := by
  induction f, hf using Nat.le_induction with
  | base => exact h16
  | succ j hj ih =>
    have h : 16 * (C*(j+1)) ≤ 17 * (C*j) := by
      rw [mul_left_comm 16,mul_left_comm 17]
      exact Nat.mul_le_mul_left _ (by omega)
    apply Nat.lt_of_mul_lt_mul_left (a:=16^24)
    rw [← mul_pow]
    refine (Nat.pow_le_pow_left h 24).trans_lt ?_
    rw [mul_pow,pow_succ b j,mul_pow (b^j) b]
    have hz : (17:ℕ)^24 ≤ 16^24 * b^e :=
      (by decide : (17:ℕ)^24 ≤ 16^24*5).trans (Nat.mul_le_mul_left _ hge)
    exact (Nat.mul_lt_mul_of_pos_left ih (by decide : 0 < 17^24)).trans_le
      ((Nat.mul_le_mul_right _ hz).trans_eq (by ring))

theorem g2_three_growth {f : ℕ} (hf : 8 ≤ f) :
    (17 * quotientMassBound (2*f))^24 < ((3^f:ℕ):ℚ)^10 := by
  by_cases h : 16 ≤ f
  · have ht := eventual (C:=34) (b:=3) (e:=10) h (by decide +kernel) (by decide)
    have he : 17 * quotientMassBound (2*f) ≤ ((34*f:ℕ):ℚ) := by
      have := outer_crude (2*f)
      push_cast at *
      linarith
    exact (pow_le_pow_left₀ (mul_nonneg (by norm_num) (quotientMass_nonneg _)) he 24).trans_lt
      (by exact_mod_cast ht)
  · interval_cases f <;> decide +kernel

#print axioms eventual
#print axioms g2_three_growth

end HS.Classified
