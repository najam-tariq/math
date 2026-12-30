/- Shared locally checked subadditive argument from the 1984 autonomous dossier. -/
import Mathlib.Dynamics.BirkhoffSum.Basic
import Mathlib.Tactic

namespace BasinSubadditive

open Function Finset
open scoped BigOperators

/-- A finite-horizon estimate for a nonnegative subadditive orbit cost.
At each starting point take a block of length at most M with the stated
cost bound. The last incomplete block costs at most K times M. -/
theorem subadditive_short_block_bound {X : Type*} (T : X→X)
    (A : ℕ→X→ℝ) (g : X→ℝ) {K a : ℝ} {M : ℕ}
    (hK : 0≤K) (ha : 0≤a) (hg : ∀ x, 0≤g x)
    (hBound : ∀ n : ℕ, ∀ x, A n x≤K*(n:ℝ))
    (hSub : ∀ n m : ℕ, ∀ x, A (n+m) x≤A n x+A m ((T^[n]) x))
    (hBlock : ∀ x, ∃ k : ℕ, 0<k ∧ k≤M ∧ A k x≤a*(k:ℝ)+K*g x)
    (n : ℕ) (x : X) :
    A n x≤a*(n:ℝ)+K*birkhoffSum T g n x+K*(M:ℝ) := by
  have hSum (j : ℕ) (y : X) : 0≤birkhoffSum T g j y :=
    sum_nonneg fun _ _ => hg _
  induction n using Nat.strong_induction_on generalizing x with
  | h n ih =>
    by_cases hn : n<M
    · have hnm : (n:ℝ)≤(M:ℝ) := by exact_mod_cast hn.le
      have hBasic := (hBound n x).trans (mul_le_mul_of_nonneg_left hnm hK)
      exact hBasic.trans (by
        have h₁ := mul_nonneg ha (Nat.cast_nonneg n)
        have h₂ := mul_nonneg hK (hSum n x)
        linarith only [h₁,h₂])
    · obtain ⟨k,hk,hkM,hcost⟩ := hBlock x
      have hkN : k≤n := hkM.trans (Nat.le_of_not_gt hn)
      have hLess : n-k<n := by omega
      have hEq : k+(n-k)=n := by omega
      have hPrefix : g x≤birkhoffSum T g k x := by
        unfold birkhoffSum
        have he := single_le_sum (f := fun j : ℕ => g ((T^[j]) x))
          (fun j _ => hg ((T^[j]) x)) (mem_range.mpr hk)
        simpa only [iterate_zero_apply] using he
      have hR := ih (n-k) hLess ((T^[k]) x)
      have hSplit := hSub k (n-k) x
      rw [hEq] at hSplit
      have hSumEq := birkhoffSum_add T g k (n-k) x
      rw [hEq] at hSumEq
      have hCast : (k:ℝ)+((n-k:ℕ):ℝ)=n := by exact_mod_cast hEq
      calc
        A n x ≤ (a*(k:ℝ)+K*g x) +
            (a*((n-k:ℕ):ℝ)+K*birkhoffSum T g (n-k) ((T^[k]) x)+K*(M:ℝ)) :=
          hSplit.trans (add_le_add hcost hR)
        _ ≤ (a*(k:ℝ)+K*birkhoffSum T g k x) +
            (a*((n-k:ℕ):ℝ)+K*birkhoffSum T g (n-k) ((T^[k]) x)+K*(M:ℝ)) :=
          add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hPrefix hK)) le_rfl
        _ = _ := by rw [hSumEq,← hCast]; ring

#print axioms subadditive_short_block_bound

end BasinSubadditive
