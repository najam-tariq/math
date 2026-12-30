module

public import Witness.MiddleFamily
public import Witness.LogScreen

@[expose] public section

open Real
namespace HS.AlmostSimple

theorem middle_A_nonneg (n : ℕ) (unitary two : Bool) {q : ℚ} (hq : 0 ≤ q) :
    0 ≤ middleA n unitary two q := by unfold middleA middleK middleL; positivity

theorem middle_log_at_two_le (n : ℕ) (hn : 13 ≤ n) (hn' : n ≤ 31) :
    log ((n:ℝ)^2*log 2) ≤ middleB n := by
  have hn'': (0:ℝ)<n := by exact_mod_cast (show 0<n by omega)
  apply log_le_of_integer_screen (mul_pos (sq_pos_of_pos hn'') (log_pos (by norm_num : (1:ℝ)<2))) _
    (middle_log_certificate n hn hn')
  rw [Nat.cast_pow]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left real_log_two_upper.le (sq_nonneg (n:ℝ))

private theorem middle_log_at_large_field (n q : ℕ) (hn : 13 ≤ n) (hq : 3 ≤ q) :
    log ((n:ℝ)^2*log (q:ℝ)) ≤ 2*√(q:ℝ)*log (n:ℝ) := by
  have hq1 : (1:ℝ)<q := by exact_mod_cast (show 1<q by omega)
  have hq0 : (0:ℝ)<q := zero_lt_one.trans hq1
  have hn1 : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
  have hn0 : (0:ℝ)<n := zero_lt_one.trans hn1
  have hS : 1 ≤ √(q:ℝ) := by simpa using Real.sqrt_le_sqrt hq1.le
  have hN : 1 ≤ log (n:ℝ) := by
    have h := Real.log_le_log (exp_pos (1:ℝ)) (by
      have h13 : (13:ℝ) ≤ n := by exact_mod_cast hn
      linarith only [Real.exp_one_lt_three, h13])
    rwa [log_exp] at h
  have hQl : log (q:ℝ)  ≤  2*(√(q:ℝ)-1) := by
    have he := log_le_sub_one_of_pos (Real.sqrt_pos.mpr hq0)
    -- use log q = 2 log √q without unfolding logarithms at the target
    have hsq : log (q:ℝ) = 2*log (√(q:ℝ)) := by
      have hh := Real.log_pow (√(q:ℝ)) 2
      rw [Real.sq_sqrt hq0.le] at hh
      simpa only [Nat.cast_ofNat] using hh
    linarith only [he, hsq]
  have hll := log_le_sub_one_of_pos (log_pos hq1)
  have hM := mul_le_mul_of_nonneg_left hN (show 0 ≤ 2*(√(q:ℝ)-1) by linarith only [hS])
  rw [Real.log_mul (sq_pos_of_pos hn0).ne' (log_pos hq1).ne',Real.log_pow]
  simp only [Nat.cast_ofNat]
  nlinarith only [hQl,hll,hM]

/-- The entire dimension 13–31 screen, with q=2 separated from q≥3.
Only the cited bound on j and bounds on the outer multiple are inputs.
The type-specific group estimates are not inferred from group axioms. -/
theorem middle_family_screen (n q : ℕ) (hn : 13 ≤ n) (hn' : n ≤ 31) (hq : 2 ≤ q)
    (unitary : Bool) {j : ℝ} {t : ℕ}
    (hOuter : (t:ℝ) ≤ 2*n*logb 2 (q:ℝ))
    (hTwo : q=2 → quotientMassBound t ≤ 2)
    (hJ : j ≤ 3*log ((n:ℝ)^2*log (q:ℝ))*
      (middleA n unitary (decide (q=2)) (q:ℚ) : ℝ)) :
    j*(quotientMassBound t:ℝ)<1 := by
  have hQ : 0  ≤  quotientMassBound t := by
    by_cases ht : t=0
    · simp [ht,quotientMassBound]
    · have h := divisorSum_le_mul_bound ht (u := 1) Nat.one_pos
      exact (show 0 ≤ divisorSum t 1 from Nat.cast_nonneg _).trans (by simpa using h)
  have hQR : 0  ≤  (quotientMassBound t:ℝ) := by exact_mod_cast hQ
  by_cases hq2 : q=2
  · subst q
    simp only [decide_true, Nat.cast_ofNat] at hJ
    have hA : 0  ≤  (middleA n unitary true 2 : ℝ) := by
      exact_mod_cast middle_A_nonneg n unitary true (q := 2) (by norm_num)
    have hL := middle_log_at_two_le n hn hn'
    have h1 : j ≤ 3*(middleB n:ℝ)*(middleA n unitary true 2:ℝ) :=
      hJ.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by norm_num)) hA)
    have h2 : (quotientMassBound t:ℝ) ≤ 2 := by exact_mod_cast hTwo rfl
    have hUpper := (mul_le_mul_of_nonneg_right h1 hQR).trans
      (mul_le_mul_of_nonneg_left h2 (by positivity))
    have hT : 3*(middleB n:ℝ)*(middleA n unitary true 2:ℝ)*2 =
        (middleEnvelope n unitary true : ℝ) := by
      simp only [middleEnvelope, ↓reduceIte, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
      ring
    rw [hT] at hUpper
    exact hUpper.trans_lt (by exact_mod_cast
      (middle_endpoint_certificate n hn hn' unitary true).trans_lt (by norm_num))
  · have hq3 : 3 ≤ q := by omega
    simp only [hq2, decide_false] at hJ
    let A : ℝ := (middleA n unitary false (q:ℚ):ℝ)
    have hA : 0 ≤ A := by dsimp [A]; exact_mod_cast middle_A_nonneg n unitary false (q := q) (by positivity)
    have hL := middle_log_at_large_field n q hn hq3
    have h1 : j ≤ (6*√(q:ℝ)*log (n:ℝ))*A := by
      have h' := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hL (by norm_num : (0:ℝ) ≤ 3)) hA
      have he : (3*(2*√(q:ℝ)*log (n:ℝ)))*A = (6*√(q:ℝ)*log (n:ℝ))*A := by ring
      exact hJ.trans (h'.trans_eq he)
    have hQ' : (quotientMassBound t:ℝ) ≤ 2*√(2*n:ℝ)*√(q:ℝ) := by
      have ht' := hOuter.trans (mul_le_mul_of_nonneg_left (logb_two_nat_le q (by omega)) (by positivity))
      have h := (rat_quotientMassBound_le_real_sqrt t).trans
        (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht') (by norm_num))
      rwa [Real.sqrt_mul (by positivity : 0 ≤ (2*(n:ℝ))), ← mul_assoc] at h
    have hn1 : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
    have hLog := Real.log_nonneg hn1.le
    have hUpper := (mul_le_mul_of_nonneg_right h1 hQR).trans (mul_le_mul_of_nonneg_left hQ' (by positivity))
    have he : ((6*√(q:ℝ)*log (n:ℝ))*A)*(2*√(2*n:ℝ)*√(q:ℝ)) =
        (12*√(2*n:ℝ)*log (n:ℝ))*((q:ℝ)*A) := by
      calc
        _ = (12*√(2*n:ℝ)*log (n:ℝ))*((√(q:ℝ))^2*A) := by ring
        _ = _ := by rw [Real.sq_sqrt (by positivity)]
    rw [he] at hUpper
    have hS : √(2*n:ℝ)  ≤  ((2*n).sqrt:ℝ)+1 := by
      apply (Real.sqrt_le_left (by positivity)).mpr
      exact_mod_cast (Nat.lt_succ_sqrt' (2*n)).le
    have hln := log_nat_le_clog_two (show 0<n by omega)
    have hc : 12*√(2*n:ℝ)*log (n:ℝ)  ≤
        (12:ℝ)*(((2*n).sqrt:ℝ)+1)*(Nat.clog 2 n : ℝ) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hS (by norm_num)) hln hLog (by positivity)
    have hc' : (q:ℝ)*A  ≤  3*(middleA n unitary false 3 : ℝ) := by
      have hh := middle_scaled_A_antitone n hn hn' unitary q (by exact_mod_cast hq3)
      dsimp [A]
      rw [mul_comm (q:ℝ),mul_comm (3:ℝ)]
      exact_mod_cast hh
    have hm := mul_le_mul hc hc' (by positivity : 0 ≤ (q:ℝ)*A) (by positivity)
    have hE : ((12:ℝ)*(((2*n).sqrt:ℝ)+1)*(Nat.clog 2 n : ℝ))*(3*(middleA n unitary false 3:ℝ)) =
        (middleEnvelope n unitary false : ℝ) := by
      simp only [middleEnvelope, Bool.false_eq_true, if_false, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast,
        Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
      push_cast
      ring
    exact (hUpper.trans (hm.trans_eq hE)).trans_lt (by
      exact_mod_cast (middle_endpoint_certificate n hn hn' unitary false).trans_lt (by norm_num))

#print axioms middle_family_screen

end HS.AlmostSimple
