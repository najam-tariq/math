import Mathlib

open Filter Real
open scoped Topology BigOperators Classical

namespace Newman
noncomputable section
namespace TableEntropy

def factorialMain (n : ℕ) : ℝ := (n:ℝ)*Real.log n-(n:ℝ)
def factorialError (n : ℕ) : ℝ := Real.log (n.factorial:ℝ)-factorialMain n

lemma factorialError_formula {n : ℕ} (hn : n ≠ 0) :
    factorialError n=Real.log (Stirling.stirlingSeq n)+Real.log (2*(n:ℝ))/2 := by
  have h := Stirling.log_stirlingSeq_formula n
  rw [Real.log_div (Nat.cast_ne_zero.mpr hn) (Real.exp_pos _).ne',Real.log_exp] at h
  unfold factorialError factorialMain
  linarith only [h]

/-- A uniform logarithmic Stirling remainder over all cell sizes from
zero to N. In particular, zero incidence cells do not require a
separate positive-density hypothesis. -/
theorem factorialError_uniform :
    ∃ C ≥ 0, ∀ n N : ℕ, n ≤ N →
      |factorialError n| ≤ C+Real.log (2*((N:ℝ)+1))/2 := by
  obtain ⟨a,ha,hbound⟩ := Stirling.stirlingSeq'_bounded_by_pos_constant
  let b := Stirling.stirlingSeq 1
  have hb : 0<b := Stirling.stirlingSeq'_pos 0
  let C := |Real.log a|+|Real.log b|
  have hC : 0 ≤ C := add_nonneg (abs_nonneg _) (abs_nonneg _)
  refine ⟨C,hC,fun n N hn =>?_⟩
  by_cases hz : n=0
  · have hh : 0 ≤ Real.log (2*((N:ℝ)+1)) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) N])
    simp only [hz,factorialError,factorialMain,Nat.factorial_zero,Nat.cast_one,Real.log_one,
      Nat.cast_zero,zero_mul,sub_zero,abs_zero]
    linarith only [hC,hh]
  · obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hz
    have hlow := Real.log_le_log ha (hbound n)
    have hup := Real.log_le_log (Stirling.stirlingSeq'_pos n)
      (show Stirling.stirlingSeq (n+1) ≤ b from Stirling.stirlingSeq'_antitone (Nat.zero_le n))
    have hlog : |Real.log (Stirling.stirlingSeq (n+1))| ≤ C := by
      apply abs_le.mpr
      dsimp [C,b] at *
      constructor
      · linarith only [hlow,neg_le_abs (Real.log a),abs_nonneg (Real.log (Stirling.stirlingSeq 1))]
      · linarith only [hup,le_abs_self (Real.log (Stirling.stirlingSeq 1)),abs_nonneg (Real.log a)]
    have hnl : (1:ℝ) ≤ 2*((n+1:ℕ):ℝ) := by
      have hn₀ : (0:ℝ) ≤ (n:ℝ) := Nat.cast_nonneg _
      push_cast
      linarith only [hn₀]
    have hlog_le : Real.log (2*((n+1:ℕ):ℝ)) ≤ Real.log (2*((N:ℝ)+1)) := by
      apply Real.log_le_log (zero_lt_one.trans_le hnl)
      have hh : ((n+1:ℕ):ℝ) ≤ (N:ℝ) := Nat.cast_le.mpr hn
      linarith only [hh]
    rw [factorialError_formula (Nat.succ_ne_zero n)]
    calc
      _ ≤ |Real.log (Stirling.stirlingSeq (n+1))|+|Real.log (2*((n+1:ℕ):ℝ))/2| := abs_add_le _ _
      _ ≤ _ := by
        rw [abs_of_nonneg (div_nonneg (Real.log_nonneg hnl) (by norm_num))]
        linarith only [hlog,hlog_le]

#print axioms factorialError_uniform

end TableEntropy
end
end Newman
