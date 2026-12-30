module

public import Witness.FamilyBounds

@[expose] public section

open Real
namespace HS.AlmostSimple

theorem log_nat_le_clog_two {q : ℕ} (hq : 0<q) :
    log (q:ℝ) ≤ (Nat.clog 2 q : ℝ) := by
  have hle : (q:ℝ)≤(2:ℝ)^(Nat.clog 2 q) := by
    exact_mod_cast Nat.le_pow_clog one_lt_two q
  have h := Real.log_le_log (by exact_mod_cast hq) hle
  rw [Real.log_pow] at h
  exact h.trans (by linarith only
    [mul_le_mul_of_nonneg_left real_log_two_upper.le (show (0:ℝ)≤Nat.clog 2 q by positivity)])

/-- The exact integer test used in the manuscript's logarithmic screen:
an upper bound by N followed by 3^b N ≤ 8^b gives log x ≤ b. -/
theorem log_le_of_integer_screen {x : ℝ} (hx : 0<x) {N b : ℕ}
    (hN : x ≤ N) (hb : 3^b*N ≤ 8^b) : log x ≤ b := by
  have hpow : (N:ℝ) ≤ ((8:ℝ)/3)^b := by
    rw [div_pow]
    apply (le_div_iff₀ (by positivity)).mpr
    exact_mod_cast (mul_comm (3^b) N ▸ hb)
  have he : ((8:ℝ)/3)^b ≤ exp (b:ℝ) := by
    have h1 : (8:ℝ)/3 ≤ exp 1 := by linarith only [Real.exp_one_gt_d9]
    rw [show exp (b:ℝ)= (exp 1)^b by rw [← Real.exp_nat_mul,mul_one]]
    exact pow_le_pow_left₀ (by norm_num) h1 _
  have hl := Real.log_le_log hx (hN.trans (hpow.trans he))
  rwa [Real.log_exp] at hl

theorem log_log_le_of_order_screen {s : ℝ} (hs : 1<s) {q r b : ℕ} (hq : 1<q)
    (hSize : s ≤ (q:ℝ)^r) (hb : 3^b*(r*Nat.clog 2 q) ≤ 8^b) :
    log (log s) ≤ b := by
  apply log_le_of_integer_screen (Real.log_pos hs) _ hb
  have h := Real.log_le_log (by linarith only [hs]) hSize
  rw [Real.log_pow]
    at h
  rw [Nat.cast_mul]
  exact h.trans (mul_le_mul_of_nonneg_left (log_nat_le_clog_two (by omega : 0<q)) (by positivity))

#print axioms log_le_of_integer_screen
#print axioms log_log_le_of_order_screen

end HS.AlmostSimple
