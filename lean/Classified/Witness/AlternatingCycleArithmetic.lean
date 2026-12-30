module

public import Mathlib

@[expose] public section

namespace HS.AlmostSimple

private theorem factorial_add_three (n : ℕ) :
    (n+3).factorial = n.factorial*((n+1)*(n+2)*(n+3)) := by
  rw [show n+3 = (n+2)+1 by omega, Nat.factorial_succ,
    show n+2 = (n+1)+1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  ring

private theorem three_cycle_factorial_tail (k : ℕ) :
    2*3^(k+2)*(k+3).factorial < (3*k+6).factorial := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h₁ : 3 ≤ (3*k+6+1)*(3*k+6+2) := by
      exact Nat.mul_le_mul (show 3 ≤ 3*k+6+1 by omega) (show 1 ≤ 3*k+6+2 by omega)
    have h₂ : 3*(k+4) ≤ (3*k+6+1)*(3*k+6+2)*(3*k+6+3) :=
      Nat.mul_le_mul h₁ (by omega)
    calc
      _ = (2*3^(k+2)*(k+3).factorial)*(3*(k+4)) := by
        rw [show k+1+2 = (k+2)+1 by omega, pow_succ,
          show k+1+3 = (k+3)+1 by omega, Nat.factorial_succ]
        ring
      _ < (3*k+6).factorial*(3*(k+4)) := Nat.mul_lt_mul_of_pos_right ih (by positivity)
      _ ≤ (3*k+6).factorial*((3*k+6+1)*(3*k+6+2)*(3*k+6+3)) :=
        Nat.mul_le_mul_left _ h₂
      _ = _ := by
        rw [show 3*(k+1)+6 = (3*k+6)+3 by omega]
        exact (factorial_add_three (3*k+6)).symm

/-- Even the full symmetric centralizer of several disjoint
three-cycles is smaller than half the centralizer of a single
three-cycle in degrees at least seven. -/
theorem alternating_three_cycle_centralizer_inequality {n r : ℕ}
    (hn : 7 ≤ n) (hr : 2 ≤ r) (hs : 3*r ≤ n) :
    2*((n-3*r).factorial * 3^r * r.factorial) < 3*(n-3).factorial := by
  by_cases hr₃ : 3 ≤ r
  · let k := r-3
    have he : r = k+3 := by dsimp [k]; omega
    have hc := three_cycle_factorial_tail k
    have hp : 2*3^(r-1)*r.factorial < (3*r-3).factorial := by
      rw [he, show k+3-1 = k+2 by omega, show 3*(k+3)-3 = 3*k+6 by omega]
      exact hc
    have hd := Nat.factorial_mul_factorial_dvd_factorial_add (n-3*r) (3*r-3)
    rw [show n-3*r+(3*r-3) = n-3 by omega] at hd
    have hle := Nat.le_of_dvd (Nat.factorial_pos (n-3)) hd
    have hePow : (3:ℕ)^r = 3^(r-1)*3 := by
      conv_lhs => rw [show r = (r-1)+1 by omega]
      rw [pow_succ]
    calc
      _ = 3*((n-3*r).factorial*(2*3^(r-1)*r.factorial)) := by
        rw [hePow]
        ring
      _ < 3*((n-3*r).factorial*(3*r-3).factorial) :=
        Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left hp (Nat.factorial_pos _)) (by decide)
      _ ≤ _ := Nat.mul_le_mul_left _ hle
  · have hr₂ : r = 2 := by omega
    subst r
    let k := n-6
    have h₁ : 2 ≤ k+1 := by dsimp [k]; omega
    have h₂ : 3 ≤ k+2 := by omega
    have h₃ : 4 ≤ k+3 := by omega
    have he : 24 ≤ (k+1)*(k+2)*(k+3) :=
      Nat.mul_le_mul (Nat.mul_le_mul h₁ h₂) h₃
    have hlt : 36 < 3*((k+1)*(k+2)*(k+3)) := by
      have hm := Nat.mul_le_mul_left 3 he
      omega
    change 2*(k.factorial*3^2*(2:ℕ).factorial) < 3*(n-3).factorial
    rw [show n-3 = k+3 by dsimp [k]; omega, factorial_add_three]
    calc
      _ = k.factorial*36 := by rw [show (2:ℕ).factorial = 2 by decide]; ring
      _ < k.factorial*(3*((k+1)*(k+2)*(k+3))) :=
        Nat.mul_lt_mul_of_pos_left hlt (Nat.factorial_pos _)
      _ = _ := by ring

#print axioms alternating_three_cycle_centralizer_inequality

end HS.AlmostSimple
