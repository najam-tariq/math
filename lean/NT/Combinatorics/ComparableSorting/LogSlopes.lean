import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic

namespace ComparableSorting

open Finset
open scoped BigOperators

noncomputable section

def logFactorialMean (m : ℕ) : ℝ := Real.log (m.factorial:ℝ)/(m:ℝ)
def factorialSlope (m : ℕ) : ℝ := logFactorialMean (m+1)-logFactorialMean m

private def logStep (m : ℕ) : ℝ :=
  Real.log ((m:ℝ)+2)-Real.log ((m:ℝ)+1)

private def weightedGap (m : ℕ) : ℝ :=
  (m:ℝ)*Real.log ((m:ℝ)+1)-Real.log (m.factorial:ℝ)

private theorem log_factorial_succ (m : ℕ) :
    Real.log ((m+1).factorial:ℝ)=Real.log ((m:ℝ)+1)+Real.log (m.factorial:ℝ) := by
  rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Real.log_mul (by positivity) (by positivity)]

private theorem weightedGap_slope {m : ℕ} (hm : 0<m) :
    ((m:ℝ)*((m:ℝ)+1))*factorialSlope m=weightedGap m := by
  have hp : (m:ℝ)≠0 := by exact_mod_cast hm.ne'
  unfold factorialSlope logFactorialMean weightedGap
  rw [log_factorial_succ,Nat.cast_succ]
  field_simp
  ring

private theorem weightedGap_succ (m : ℕ) :
    weightedGap (m+1)=weightedGap m+((m:ℝ)+1)*logStep m := by
  unfold weightedGap logStep
  rw [log_factorial_succ,Nat.cast_succ]
  rw [show ((m:ℝ)+1)+1=(m:ℝ)+2 by ring]
  ring

private theorem weightedGap_sum (m : ℕ) :
    weightedGap m = ∑ i ∈ range m, ((i:ℝ)+1)*logStep i := by
  induction m with
  | zero => simp [weightedGap]
  | succ m ih => rw [weightedGap_succ,Finset.sum_range_succ,ih]

private theorem logStep_nonneg (m : ℕ) : 0≤logStep m := by
  unfold logStep
  exact sub_nonneg.mpr (Real.log_le_log (by positivity) (by linarith))

private theorem logStep_antitone : Antitone logStep := by
  intro n m hnm
  have hn : 0<(n:ℝ)+1 := by positivity
  have hm : 0<(m:ℝ)+1 := by positivity
  have hnm' : (n:ℝ)≤m := by exact_mod_cast hnm
  unfold logStep
  rw [← Real.log_div (by positivity) hn.ne',← Real.log_div (by positivity) hm.ne']
  apply Real.log_le_log (by positivity)
  apply (div_le_div_iff₀ hm hn).mpr
  nlinarith only [hnm']

private theorem sum_weight (n : ℕ) :
    (∑ j ∈ range n, ((j:ℝ)+1))=(n:ℝ)*((n:ℝ)+1)/2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih,Nat.cast_succ]
    ring

private theorem weightedGap_lower (n : ℕ) :
    (n:ℝ)*((n:ℝ)+1)/2*logStep n ≤ weightedGap n := by
  rw [← sum_weight,Finset.sum_mul,weightedGap_sum]
  apply Finset.sum_le_sum
  intro i hi
  exact mul_le_mul_of_nonneg_left (logStep_antitone (Finset.mem_range.mp hi).le) (by positivity)

theorem factorialSlope_nonneg {n : ℕ} (hn : 0<n) : 0≤factorialSlope n := by
  have hw : 0≤weightedGap n := (mul_nonneg (by positivity) (logStep_nonneg n)).trans
    (weightedGap_lower n)
  rw [← weightedGap_slope hn] at hw
  exact (mul_nonneg_iff_of_pos_left (by positivity : 0 < (n:ℝ)*((n:ℝ)+1))).mp hw

theorem factorialSlope_succ_le {n : ℕ} (hn : 0<n) :
    factorialSlope (n+1)≤factorialSlope n := by
  have hp : 0 < (n:ℝ)*((n:ℝ)+1) := by positivity
  have h₁ := weightedGap_lower n
  rw [← weightedGap_slope hn] at h₁
  have h₂ : logStep n≤2*factorialSlope n := by
    refine le_of_mul_le_mul_left ?_ hp
    linarith only [h₁]
  have h₃ := weightedGap_succ n
  rw [← weightedGap_slope hn,← weightedGap_slope (Nat.succ_pos n),Nat.cast_succ] at h₃
  have h₄ : ((n:ℝ)+2)*factorialSlope (n+1)=(n:ℝ)*factorialSlope n+logStep n := by
    apply mul_left_cancel₀ (show ((n:ℝ)+1)≠0 by positivity)
    linarith only [h₃]
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < (n:ℝ)+2)
  linarith only [h₂,h₄]

theorem factorialSlope_antitone_on {m n : ℕ} (hm : 0<m) (hmn : m≤n) :
    factorialSlope n≤factorialSlope m := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ k hmk ih => exact (factorialSlope_succ_le (hm.trans_le hmk)).trans ih

/-- The integer supporting-line estimate is exactly the discrete
concavity needed in both extremal comparisons. -/
theorem logFactorialMean_support_line {m q : ℕ} (hm : 0<m) (hq : 0<q) :
    logFactorialMean m≤logFactorialMean q+((m:ℝ)-(q:ℝ))*factorialSlope q := by
  by_cases h : q≤m
  · induction m, h using Nat.le_induction with
    | base => simp
    | succ k hqk ih =>
      have he := factorialSlope_antitone_on hq hqk
      change logFactorialMean (k+1)-logFactorialMean k≤factorialSlope q at he
      have hprev := ih (hq.trans_le hqk)
      push_cast
      linarith only [he,hprev]
  · have hm' : m≤q := (lt_of_not_ge h).le
    have hbelow (r : ℕ) (hr : m≤r) (hrq : r≤q) :
        logFactorialMean m+((r:ℝ)-(m:ℝ))*factorialSlope q≤logFactorialMean r := by
      induction r, hr using Nat.le_induction with
      | base => simp
      | succ k hmk ih =>
        have hkq : k≤q := (Nat.le_succ k).trans hrq
        have he := factorialSlope_antitone_on (hm.trans_le hmk) hkq
        have hh := ih hkq
        change factorialSlope q≤logFactorialMean (k+1)-logFactorialMean k at he
        push_cast
        linarith only [he,hh]
    linarith only [hbelow q hm' le_rfl]

private theorem logStep_strictAntitone : StrictAnti logStep := by
  intro n m hnm
  have hn : 0<(n:ℝ)+1 := by positivity
  have hm : 0<(m:ℝ)+1 := by positivity
  have hnm' : (n:ℝ)<m := by exact_mod_cast hnm
  unfold logStep
  rw [← Real.log_div (by positivity) hn.ne',← Real.log_div (by positivity) hm.ne']
  apply Real.log_lt_log (by positivity)
  apply (div_lt_div_iff₀ hm hn).mpr
  linarith only [hnm']

private theorem logStep_pos (m : ℕ) : 0<logStep m := by
  unfold logStep
  exact sub_pos.mpr (Real.log_lt_log (by positivity) (by linarith))

private theorem weightedGap_lower_strict {n : ℕ} (hn : 0<n) :
    (n:ℝ)*((n:ℝ)+1)/2*logStep n < weightedGap n := by
  rw [← sum_weight,Finset.sum_mul,weightedGap_sum]
  apply Finset.sum_lt_sum
  · intro i hi
    exact mul_le_mul_of_nonneg_left (logStep_antitone (Finset.mem_range.mp hi).le) (by positivity)
  · refine ⟨0,Finset.mem_range.mpr hn,?_⟩
    exact mul_lt_mul_of_pos_left (logStep_strictAntitone hn) (by positivity)

theorem factorialSlope_pos {n : ℕ} (hn : 0<n) : 0<factorialSlope n := by
  have h := weightedGap_lower_strict hn
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have hw : 0 < weightedGap n := (mul_pos (by positivity) (logStep_pos n)).trans h
  rw [← weightedGap_slope hn] at hw
  exact (mul_pos_iff_of_pos_left (by positivity : 0 < (n:ℝ)*((n:ℝ)+1))).mp hw

theorem factorialSlope_succ_lt {n : ℕ} (hn : 0<n) :
    factorialSlope (n+1)<factorialSlope n := by
  have hp : 0 < (n:ℝ)*((n:ℝ)+1) := by positivity
  have h₁ := weightedGap_lower_strict hn
  rw [← weightedGap_slope hn] at h₁
  have h₂ : logStep n<2*factorialSlope n := by
    refine lt_of_mul_lt_mul_left ?_ hp.le
    linarith only [h₁]
  have h₃ := weightedGap_succ n
  rw [← weightedGap_slope hn,← weightedGap_slope (Nat.succ_pos n),Nat.cast_succ] at h₃
  have h₄ : ((n:ℝ)+2)*factorialSlope (n+1)=(n:ℝ)*factorialSlope n+logStep n := by
    apply mul_left_cancel₀ (show ((n:ℝ)+1)≠0 by positivity)
    linarith only [h₃]
  refine lt_of_mul_lt_mul_left ?_ (by positivity : 0 ≤ (n:ℝ)+2)
  linarith only [h₂,h₄]

theorem factorialSlope_strictAnti_on {m n : ℕ} (hm : 0<m) (hmn : m<n) :
    factorialSlope n<factorialSlope m :=
  (factorialSlope_antitone_on (Nat.succ_pos m) hmn).trans_lt (factorialSlope_succ_lt hm)

theorem logFactorialMean_support_line_strict {m q : ℕ} (hm : 0<m) (hq : 0<q)
    (hne : m≠q) (hne' : m≠q+1) :
    logFactorialMean m<logFactorialMean q+((m:ℝ)-(q:ℝ))*factorialSlope q := by
  by_cases h : m<q
  · have hl := logFactorialMean_support_line (m:=m+1) (q:=q) (Nat.succ_pos m) hq
    have hs := factorialSlope_strictAnti_on hm h
    change factorialSlope q < logFactorialMean (m+1)-logFactorialMean m at hs
    rw [Nat.cast_succ] at hl
    linarith only [hl,hs]
  · have hq' : q<m-1 := by omega
    have hm' : 0<m-1 := hq.trans hq'
    have hl := logFactorialMean_support_line (m:=m-1) (q:=q) hm' hq
    have hs := factorialSlope_strictAnti_on hq hq'
    change logFactorialMean (m-1+1)-logFactorialMean (m-1)<factorialSlope q at hs
    rw [Nat.sub_add_cancel (by omega : 1≤m)] at hs
    rw [Nat.cast_sub (by omega : 1≤m),Nat.cast_one] at hl
    linarith only [hl,hs]

#print axioms factorialSlope_pos
#print axioms logFactorialMean_support_line_strict

#print axioms factorialSlope_succ_le
#print axioms logFactorialMean_support_line

end
end ComparableSorting
