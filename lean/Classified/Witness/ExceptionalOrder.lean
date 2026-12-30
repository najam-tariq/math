module

public import Witness.ExceptionalGrowth

@[expose] public section

/-! Numerical formulas: Garonzi and Margolis, arXiv:2509.25118v2, Table 5.
These are arithmetic expressions, not declarations classifying groups. -/
open Real Finset
namespace HS.AlmostSimple.Weighted
noncomputable section
open BinaryMass

open ExceptionalFamily

def groupOrder (q : ℕ) : ExceptionalFamily → ℕ
  | suzuki => q^2 * (q^2+1) * (q-1)
  | ree => q^3 * (q^3+1) * (q-1)
  | g2 => q^6 * (q^6-1) * (q^2-1)
  | d4Twisted => q^12 * (q^8 + q^4 + 1) * (q^6-1) * (q^2-1)
  | f4Twisted => q^12 * (q^6+1) * (q^4-1) * (q^3+1) * (q-1)
  | f4 => q^24 * (q^2-1) * (q^6-1) * (q^8-1) * (q^12-1)
  | e6 => (q^36 * (q^2-1) * (q^5-1) * (q^6-1) * (q^8-1) * (q^9-1) * (q^12-1)) / Nat.gcd 3 (q-1)
  | e6Twisted => (q^36 * (q^2-1) * (q^5+1) * (q^6-1) * (q^8-1) * (q^9+1) * (q^12-1)) / Nat.gcd 3 (q+1)
  | e7 => (q^63 * (q^2-1) * (q^6-1) * (q^8-1) * (q^10-1) * (q^12-1) * (q^14-1) * (q^18-1)) / Nat.gcd 2 (q-1)
  | e8 => q^120 * (q^2-1) * (q^8-1) * (q^12-1) * (q^14-1) * (q^18-1) * (q^20-1) * (q^24-1) * (q^30-1)

private theorem plus_le {q : ℕ} (hq : 2 ≤ q) (n : ℕ) : q^n + 1 ≤ q^(n+1) := by
  have h : 1 ≤ q^n := Nat.one_le_pow _ _ (by omega)
  rw [pow_succ]
  exact (show q^n + 1 ≤ q^n * 2 by omega).trans (Nat.mul_le_mul_left _ hq)

private theorem tri_le {q : ℕ} (hq : 2 ≤ q) : q^8 + q^4 + 1 ≤ q^9 := by
  have h1 := (plus_le hq 4).trans (Nat.pow_le_pow_right (by omega : 0 < q) (by decide : 5 ≤ 8))
  rw [show (9:ℕ)=8+1 by decide,pow_succ]
  exact (show q^8 + q^4 + 1 ≤ q^8 * 2 by omega).trans (Nat.mul_le_mul_left _ hq)

set_option maxHeartbeats 2000000 in
theorem order_bound (e : ExceptionalFamily) {q : ℕ} (hq : 2 ≤ q) :
    groupOrder q e ≤ q^e.r := by
  cases e with
  | suzuki =>
    simp only [groupOrder,ExceptionalFamily.r]
    calc
      _ ≤ q^2 * q^3 * q := by
        gcongr <;> first | exact Nat.sub_le _ _ | exact plus_le hq _
      _ = q^6 := by ring
  | ree =>
    simp only [groupOrder,ExceptionalFamily.r]
    calc
      _ ≤ q^3 * q^4 * q := by
        gcongr <;> first | exact Nat.sub_le _ _ | exact plus_le hq _
      _ = q^8 := by ring
  | g2 =>
    simp only [groupOrder,ExceptionalFamily.r]
    calc
      _ ≤ q^6 * q^6 * q^2 := by
        gcongr <;> exact Nat.sub_le _ _
      _ = q^14 := by ring
  | d4Twisted =>
    simp only [groupOrder,ExceptionalFamily.r]
    calc
      _ ≤ q^12 * (q^9) * q^6 * q^2 := by
        gcongr <;> first | exact Nat.sub_le _ _ | exact tri_le hq
      _ = q^29 := by ring
  | f4Twisted =>
    simp only [groupOrder,ExceptionalFamily.r]
    calc
      _ ≤ q^12 * q^7 * q^4 * q^4 * q := by
        gcongr <;> first | exact Nat.sub_le _ _ | exact plus_le hq _
      _ = q^28 := by ring
  | f4 =>
    simp only [groupOrder,ExceptionalFamily.r]
    calc
      _ ≤ q^24 * q^2 * q^6 * q^8 * q^12 := by
        gcongr <;> exact Nat.sub_le _ _
      _ = q^52 := by ring
  | e6 =>
    simp only [groupOrder,ExceptionalFamily.r]
    refine (Nat.div_le_self _ _).trans ?_
    calc
      _ ≤ q^36 * q^2 * q^5 * q^6 * q^8 * q^9 * q^12 := by
        gcongr <;> exact Nat.sub_le _ _
      _ = q^78 := by ring
  | e6Twisted =>
    simp only [groupOrder,ExceptionalFamily.r]
    refine (Nat.div_le_self _ _).trans ?_
    calc
      _ ≤ q^36 * q^2 * q^6 * q^6 * q^8 * q^10 * q^12 := by
        gcongr <;> first | exact Nat.sub_le _ _ | exact plus_le hq _
      _ = q^80 := by ring
      _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)
  | e7 =>
    simp only [groupOrder,ExceptionalFamily.r]
    refine (Nat.div_le_self _ _).trans ?_
    calc
      _ ≤ q^63 * q^2 * q^6 * q^8 * q^10 * q^12 * q^14 * q^18 := by
        gcongr <;> exact Nat.sub_le _ _
      _ = q^133 := by ring
  | e8 =>
    simp only [groupOrder,ExceptionalFamily.r]
    calc
      _ ≤ q^120 * q^2 * q^8 * q^12 * q^14 * q^18 * q^20 * q^24 * q^30 := by
        gcongr <;> exact Nat.sub_le _ _
      _ = q^248 := by ring

#print axioms order_bound
end
end HS.AlmostSimple.Weighted
