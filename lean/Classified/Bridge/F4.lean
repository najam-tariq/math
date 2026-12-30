module
public import Bridge.F4Fields

public section
namespace HS.Classified
open HS.AlmostSimple HS.AlmostSimple.Weighted
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

variable {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] [IsSimpleGroup N]
    (hn : ∃ a b : N, ¬ Commute a b)
    (hc : ∀ g : G, (∀ a : N, Commute g (a:G)) → g = 1)
variable {p f : ℕ}

def f4odd (q : ℕ) := (q^2-1)*(q^6-1)*(q^8-1)*(q^12-1)

theorem f4odd_le (q : ℕ) : f4odd q ≤ q^28 := by
  calc
    _ ≤ q^2 * q^6 * q^8 * q^12 :=
      Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _))
        (Nat.sub_le _ _)) (Nat.sub_le _ _)
    _ = _ := by ring

include hn hc

theorem f4_even (h : Actual N .f4 2 f) : CosetIndexRepetition G := by
  have hf := (parameters h).1.2.1
  have hi := f4_basic h
  by_cases hl : 6 ≤ f
  · refine from_trimmed N hn hc h (a:=5) (r:=28) (t:=f4odd (2^f)) (n:=f*24)
      ?_ (f4odd_le _) (by decide) hi ?_
    · rw [pow_mul,groupOrder,f4odd]; ring
    · have ht : outer .f4 (2^f) f = 2*f := by simp [outer,automorphismFactor]
      rw [ht]
      exact f4_growth hl
  interval_cases f
  · exact f4_two N hc h
  · exact certified N hn hc h certF4at4 (fun H hh =>
      (show 163 ≤ ((2:ℕ)^2)^5 by decide).trans (hi H hh))
  · exact certified N hn hc h certF4at8 (fun H hh =>
      (show 460 ≤ ((2:ℕ)^3)^5 by decide).trans (hi H hh))
  · exact certified N hn hc h certF4at16 (fun H hh =>
      (show 222 ≤ ((2:ℕ)^4)^5 by decide).trans (hi H hh))
  · exact certified N hn hc h certF4at32 (fun H hh =>
      (show 589 ≤ ((2:ℕ)^5)^5 by decide).trans (hi H hh))

theorem f4_repetition (h : Actual N .f4 p f) : CosetIndexRepetition G := by
  by_cases hp : p = 2
  · subst p; exact f4_even N hn hc h
  have hi := f4_large h hp
  by_cases hl : 7 ≤ p^f
  · exact uniform_field N hn hc h (a:=8) (by decide) (fun _ => 7) f4_check
      ((show firstField .f4 ≤ 7 by decide).trans hl) hl hi
  obtain ⟨hpr,hf,_⟩ := (parameters h).1
  have h3 : 3 ≤ p := by have := hpr.two_le; omega
  have hf1 : f = 1 := by
    by_contra he
    have := (Nat.pow_le_pow_left h3 2).trans (Nat.pow_le_pow_right hpr.pos (show 2≤f by omega))
    omega
  subst f
  rw [pow_one] at hl
  have ht : p=3 ∨ p=5 := by interval_cases p <;> revert hpr <;> decide
  rcases ht with rfl|rfl
  · exact certified N hn hc h certF4at3 (fun H hh =>
      (show 97 ≤ ((3:ℕ)^1)^8 by decide).trans (hi H hh))
  · exact certified N hn hc h certF4at5 (fun H hh =>
      (show 101 ≤ ((5:ℕ)^1)^8 by decide).trans (hi H hh))

#print axioms f4_repetition
end HS.Classified
