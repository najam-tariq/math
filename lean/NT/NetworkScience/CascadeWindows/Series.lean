import Mathlib

open Finset Filter Set
open scoped BigOperators Topology Nat

namespace Watts

/-- Coefficients of at most exponential growth. The factorial in the series
then gives convergence and termwise differentiation on the entire real line. -/
def ExpBound (b : ℕ → ℝ) : Prop :=
  ∃ C q : ℝ, 0 ≤ C ∧ 1 ≤ q ∧ ∀ n, |b n| ≤ C * q^n

noncomputable def expSeries (b : ℕ → ℝ) (x : ℝ) : ℝ :=
  ∑' n : ℕ, b n * (x^n / (n ! : ℝ))

theorem expBound_of_abs_le (b : ℕ → ℝ) {C : ℝ} (h : ∀ n, |b n| ≤ C) : ExpBound b :=
  ⟨C,1,(abs_nonneg (b 0)).trans (h 0),le_rfl,fun n => by simpa using h n⟩

theorem expBound_shift {b : ℕ → ℝ} (h : ExpBound b) : ExpBound (fun n => b (n+1)) := by
  obtain ⟨C,q,hC,hq,h⟩ := h
  refine ⟨C*q,q,by positivity,hq,fun n => ?_⟩
  simpa only [pow_succ,mul_comm q,mul_assoc, mul_left_comm] using h (n+1)

theorem expBound_add {b c : ℕ → ℝ} (hb : ExpBound b) (hc : ExpBound c) :
    ExpBound (fun n => b n + c n) := by
  obtain ⟨B,q,hB,hq,hb⟩ := hb
  obtain ⟨C,r,hC,hr,hc⟩ := hc
  refine ⟨B+C,max q r,by positivity,hq.trans (le_max_left _ _),fun n => ?_⟩
  calc
    _ ≤ |b n| + |c n| := abs_add_le _ _
    _ ≤ B*q^n + C*r^n := add_le_add (hb n) (hc n)
    _ ≤ B*(max q r)^n + C*(max q r)^n := by
      exact add_le_add
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (le_max_left _ _) _) hB)
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (le_max_right _ _) _) hC)
    _ = _ := by ring

theorem expBound_const (a : ℝ) : ExpBound (fun _ => a) :=
  expBound_of_abs_le _ (fun _ => le_rfl)

theorem expBound_mul_const {b : ℕ → ℝ} (h : ExpBound b) (a : ℝ) :
    ExpBound (fun n => a*b n) := by
  obtain ⟨C,q,hC,hq,h⟩ := h
  refine ⟨|a| * C,q,by positivity,hq,?_⟩
  intro n
  rw [abs_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_left (h n) (abs_nonneg _)

theorem expBound_mul {b c : ℕ → ℝ} (hb : ExpBound b) (hc : ExpBound c) :
    ExpBound (fun n => b n * c n) := by
  obtain ⟨B,q,hB,hq,hb⟩ := hb
  obtain ⟨C,r,hC,hr,hc⟩ := hc
  refine ⟨B*C,q*r,by positivity,one_le_mul_of_one_le_of_one_le hq hr,?_⟩
  intro n
  rw [abs_mul,mul_pow]
  calc
    _ ≤ (B*q^n)*(C*r^n) := mul_le_mul (hb n) (hc n) (abs_nonneg _) (by positivity)
    _ = _ := by ring

theorem expBound_nat : ExpBound (fun n => (n : ℝ)) := by
  refine ⟨1,2,by norm_num,by norm_num,?_⟩
  intro n
  rw [one_mul,abs_of_nonneg (Nat.cast_nonneg n)]
  change (n : ℝ) ≤ (2 : ℝ)^n
  exact_mod_cast (Nat.lt_two_pow_self (n := n)).le

theorem expBound_mul_nat {b : ℕ → ℝ} (hb : ExpBound b) :
    ExpBound (fun n => (n : ℝ)*b n) := expBound_mul expBound_nat hb

theorem expBound_sub {b c : ℕ → ℝ} (hb : ExpBound b) (hc : ExpBound c) :
    ExpBound (fun n => b n - c n) := by
  simpa only [neg_one_mul,sub_eq_add_neg] using expBound_add hb (expBound_mul_const hc (-1))

theorem summable_expSeries {b : ℕ → ℝ} (h : ExpBound b) (x : ℝ) :
    Summable (fun n : ℕ => b n * (x^n/(n ! : ℝ))) := by
  obtain ⟨C,q,hC,hq,h⟩ := h
  refine Summable.of_norm_bounded ((Real.summable_pow_div_factorial (q*|x|)).mul_left C) ?_
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_div,abs_pow,abs_of_nonneg (show (0 : ℝ) ≤ (n ! : ℝ) from Nat.cast_nonneg _),mul_pow]
  calc
    _ ≤ (C*q^n)*(|x|^n/(n ! : ℝ)) :=
      mul_le_mul_of_nonneg_right (h n) (by positivity)
    _ = _ := by ring

theorem expSeries_add {b c : ℕ → ℝ} (hb : ExpBound b) (hc : ExpBound c) (x : ℝ) :
    expSeries (fun n => b n+c n) x = expSeries b x + expSeries c x := by
  unfold expSeries
  simp_rw [add_mul]
  exact (summable_expSeries hb x).tsum_add (summable_expSeries hc x)

theorem expSeries_sub {b c : ℕ → ℝ} (hb : ExpBound b) (hc : ExpBound c) (x : ℝ) :
    expSeries (fun n => b n-c n) x = expSeries b x - expSeries c x := by
  unfold expSeries
  simp_rw [sub_mul]
  exact (summable_expSeries hb x).tsum_sub (summable_expSeries hc x)

theorem expSeries_const_mul (b : ℕ → ℝ) (a x : ℝ) :
    expSeries (fun n => a*b n) x = a*expSeries b x := by
  unfold expSeries
  simp_rw [mul_assoc]
  exact tsum_mul_left

theorem expSeries_one (x : ℝ) : expSeries (fun _ => 1) x = Real.exp x := by
  unfold expSeries
  simp only [one_mul]
  rw [Real.exp_eq_exp_ℝ]
  exact (congrFun (NormedSpace.exp_eq_tsum_div (𝔸 := ℝ)) x).symm

theorem expSeries_mul_nat {b : ℕ → ℝ} (hb : ExpBound b) (x : ℝ) :
    expSeries (fun n => (n : ℝ)*b n) x = x * expSeries (fun n => b (n+1)) x := by
  unfold expSeries
  have hs := (summable_expSeries (expBound_mul_nat hb) x).sum_add_tsum_nat_add 1
  rw [sum_range_one] at hs
  simp only [Nat.cast_zero,zero_mul,zero_add] at hs
  rw [← hs, ← tsum_mul_left]
  apply tsum_congr
  intro n
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ]
  have hn : (0 : ℝ) < (n ! : ℝ) := by exact_mod_cast Nat.factorial_pos n
  field_simp [hn.ne', show (n : ℝ)+1 ≠ 0 by positivity]

private theorem term_derivative (b : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (fun y => b n * (y^n/(n ! : ℝ)))
      (if n=0 then 0 else b n * (x^(n-1)/((n-1)! : ℝ))) x := by
  cases n with
  | zero => simpa using hasDerivAt_const x (b 0)
  | succ n =>
    have h := ((hasDerivAt_pow (n+1) x).div_const (↑((n+1)!) : ℝ)).const_mul (b (n+1))
    simp only [Nat.succ_ne_zero,if_false,Nat.succ_sub_one,Nat.factorial_succ,Nat.cast_mul] at h ⊢
    convert h using 1
    have hn : (0 : ℝ) < (n ! : ℝ) := by exact_mod_cast Nat.factorial_pos n
    have hnn : (0 : ℝ) < ((n : ℝ)+1) := by positivity
    field_simp [hn.ne',hnn.ne']

theorem hasDerivAt_expSeries {b : ℕ → ℝ} (hb : ExpBound b) (x : ℝ) :
    HasDerivAt (expSeries b) (expSeries (fun n => b (n+1)) x) x := by
  let g' (n : ℕ) (y : ℝ) := if n=0 then 0 else b n * (y^(n-1)/((n-1)! : ℝ))
  obtain ⟨C,q,hC,hq,h⟩ := hb
  let R := |x|+1
  have hR : 0 < R := by dsimp [R]; positivity
  let bound (n : ℕ) := C*q*((q*R)^(n-1)/(↑((n-1)!) : ℝ))
  have hbnd : Summable bound := by
    refine (summable_nat_add_iff 1).mp ?_
    simpa [bound] using (Real.summable_pow_div_factorial (q*R)).mul_left (C*q)
  have hd : ∀ n y, y ∈ Ioo (-R) R → ‖g' n y‖ ≤ bound n := by
    intro n y hy
    have hyR : |y| ≤ R := (abs_lt.mpr hy).le
    cases n with
    | zero => simp [g',bound]; positivity
    | succ n =>
      simp only [g',bound,Nat.succ_ne_zero,if_false,Nat.succ_sub_one,Real.norm_eq_abs,abs_mul,
        abs_div,abs_pow,abs_of_nonneg (show (0 : ℝ) ≤ (n ! : ℝ) from Nat.cast_nonneg _),mul_pow]
      calc
        _ ≤ (C*(q^n*q))*(R^n/(n ! : ℝ)) := by
          apply mul_le_mul _ _ (by positivity) (by positivity)
          · simpa only [pow_succ] using h (n+1)
          · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hyR _) (by positivity)
        _ = _ := by ring
  have hx : x ∈ Ioo (-R) R := abs_lt.mp (by dsimp [R]; linarith)
  have hi : (0 : ℝ) ∈ Ioo (-R) R := ⟨by linarith,hR⟩
  have hs : Summable (fun n : ℕ => b n*(0^n/(n ! : ℝ))) :=
    summable_expSeries ⟨C,q,hC,hq,h⟩ 0
  have hD := hasDerivAt_tsum_of_isPreconnected hbnd isOpen_Ioo (convex_Ioo (-R) R).isPreconnected
    (fun n y _ => term_derivative b n y) hd hi hs hx
  have he : (∑' n : ℕ, g' n x) = expSeries (fun n => b (n+1)) x := by
    have hsum : Summable (fun n => g' n x) := Summable.of_norm_bounded hbnd (fun n => hd n x hx)
    rw [← hsum.sum_add_tsum_nat_add 1]
    simp [g',expSeries]
  change HasDerivAt (expSeries b) (∑' n, g' n x) x at hD
  rw [he] at hD
  exact hD

theorem continuous_expSeries {b : ℕ → ℝ} (hb : ExpBound b) : Continuous (expSeries b) :=
  continuous_iff_continuousAt.mpr fun x => (hasDerivAt_expSeries hb x).continuousAt

#print axioms hasDerivAt_expSeries

end Watts
