module

public import Witness.DivisorBound
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

open Real
namespace HS.AlmostSimple

theorem rat_quotientMassBound_le_real_sqrt (t : ℕ) :
    (quotientMassBound t : ℝ) ≤ 2*√(t : ℝ) := by
  have h : (quotientMassBound t : ℝ) ≤ 2*(t.sqrt : ℝ) := by
    exact_mod_cast quotientMassBound_le_twice_natSqrt t
  have h' : (t.sqrt : ℝ) ≤ √(t : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast Nat.sqrt_le' t
  exact h.trans (mul_le_mul_of_nonneg_left h' (by norm_num))

theorem real_log_two_lower : (1:ℝ)/2 < log 2 := by
  linarith only [Real.log_two_gt_d9]

theorem real_log_two_upper : log 2 < 1 := by
  linarith only [Real.log_two_lt_d9]

theorem logb_two_nat_le (q : ℕ) (hq : 0<q) :
    logb 2 (q : ℝ) ≤ q := by
  apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (by exact_mod_cast hq)).mpr
  rw [Real.rpow_natCast]
  have h : q ≤ (2:ℕ)^q := by
    clear hq
    induction q with
    | zero => simp
    | succ q ih =>
      rw [pow_succ]
      have hp : 0 < (2:ℕ)^q := by positivity
      omega
  exact_mod_cast h

theorem quotientMassBound_le_field (n q t : ℕ) (hn : 1≤n) (hq : 0<q)
    (ht : (t:ℝ) ≤ 2*n*logb 2 (q : ℝ)) :
    (quotientMassBound t : ℝ) ≤ 4*n*√(q:ℝ) := by
  have hnp : (1:ℝ)≤n := by exact_mod_cast hn
  have hn0 : (0:ℝ)≤n := by positivity
  have hq0 : (0:ℝ)≤q := by positivity
  have h1 := ht.trans (mul_le_mul_of_nonneg_left (logb_two_nat_le q hq) (by positivity))
  have h2 : (n:ℝ) ≤ n^2 := by nlinarith only [mul_nonneg hn0 (sub_nonneg.mpr hnp)]
  have h3 : 2*(n:ℝ)*(q:ℝ) ≤ 4*n^2*q := by
    have h := mul_le_mul_of_nonneg_right h2 hq0
    nlinarith only [h, mul_nonneg (sq_nonneg (n:ℝ)) hq0]
  have h4 : √(t:ℝ) ≤ 2*n*√(q:ℝ) := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    rw [mul_pow, Real.sq_sqrt hq0]
    nlinarith only [h1.trans h3]
  have h5 := mul_le_mul_of_nonneg_left h4 (by norm_num : (0:ℝ)≤2)
  exact (rat_quotientMassBound_le_real_sqrt t).trans (h5.trans_eq (by ring))

/-- The high-dimensional endpoint and its consecutive ratio, using
integer arithmetic. -/
theorem high_dimension_power (n : ℕ) (hn : 32≤n) :
    144*n^3 < 2^(n-4) := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have h0 : (0:ℝ)≤(n:ℝ)+1 := by positivity
    have h32 : (32:ℝ)≤n := by exact_mod_cast hn
    have h1 : (n:ℝ)+1 ≤ (5/4)*(n:ℝ) := by linarith only [h32]
    have h2 := pow_le_pow_left₀ h0 h1 3
    have h3 : ((n+1)^3 : ℕ) ≤ 2*n^3 := by
      have h : ((n:ℝ)+1)^3 ≤ 2*n^3 := by
        nlinarith only [h2, pow_nonneg (show (0:ℝ)≤n by positivity) 3]
      exact_mod_cast h
    have he : n+1-4 = n-4+1 := by omega
    rw [he, pow_succ]
    calc
      144*(n+1)^3 ≤ 144*(2*n^3) := Nat.mul_le_mul_left _ h3
      _ = (144*n^3)*2 := by ring
      _ < 2^(n-4)*2 := Nat.mul_lt_mul_of_pos_right ih (by decide)

/-- The numerical n ≥ 32 estimate, with the manuscript's
j(S) bound written using a square root and a natural power. -/
theorem high_dimension_screen (n q t : ℕ) (hn : 32≤n) (hq : 2≤q)
    (ht : (t:ℝ) ≤ 2*n*logb 2 (q : ℝ)) {j : ℝ}
    (hj : j ≤ 36*n^2*√(q:ℝ)/(q:ℝ)^(n-3)) :
    j * (quotientMassBound t : ℝ) < 1 := by
  have hq1 : (0:ℝ)<q := by exact_mod_cast (show 0<q by omega)
  have hq2 : (2:ℝ)≤q := by exact_mod_cast hq
  have hM : 0 ≤ quotientMassBound t := by
    by_cases ht : t=0
    · simp [ht, quotientMassBound]
    · have hh := divisorSum_le_mul_bound ht (u := 1) Nat.one_pos
      simpa using (show 0 ≤ divisorSum t 1 from Nat.cast_nonneg _).trans (by simpa using hh)
  have hM' : (0:ℝ) ≤ (quotientMassBound t:ℝ) := by exact_mod_cast hM
  have hT := quotientMassBound_le_field n q t (by omega) (by omega) ht
  have hp : (0:ℝ) ≤ 36*n^2*√(q:ℝ)/(q:ℝ)^(n-3) := by positivity
  have he : n-3 = n-4+1 := by omega
  have hDen : (0:ℝ)<(q:ℝ)^(n-4) := pow_pos hq1 _
  have hPow : (2:ℝ)^(n-4) ≤ (q:ℝ)^(n-4) := pow_le_pow_left₀ (by norm_num) hq2 _
  have hL : (144:ℝ)*n^3 < (2:ℝ)^(n-4) := by exact_mod_cast high_dimension_power n hn
  calc
    _ ≤ (36*n^2*√(q:ℝ)/(q:ℝ)^(n-3))*(quotientMassBound t:ℝ) :=
      mul_le_mul_of_nonneg_right hj hM'
    _ ≤ (36*n^2*√(q:ℝ)/(q:ℝ)^(n-3))*(4*n*√(q:ℝ)) :=
      mul_le_mul_of_nonneg_left hT hp
    _ = 144*n^3/(q:ℝ)^(n-4) := by
      calc
        _ = (144*n^3*(√(q:ℝ))^2)/(q:ℝ)^(n-3) := by ring
        _ = _ := by
          rw [Real.sq_sqrt hq1.le, he, pow_succ]
          exact mul_div_mul_right _ _ hq1.ne'
    _ < 1 := (div_lt_one hDen).mpr (hL.trans_le hPow)

#print axioms high_dimension_power
#print axioms high_dimension_screen

end HS.AlmostSimple
