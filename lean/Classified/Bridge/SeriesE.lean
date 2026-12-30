module
public import Bridge.EFields

public section
namespace HS.Classified
open HS.AlmostSimple HS.AlmostSimple.Weighted Layers

variable {G : Type} [Group G] [Finite G]
variable (N : Subgroup G) [N.Normal] [IsSimpleGroup N]
  (hn : ∃ x y : N, ¬ Commute x y)
  (hc : ∀ g : G, (∀ b : N, Commute g (b:G)) → g = 1)
variable {p f : ℕ}
include hn hc

theorem e8_repetition (h : Actual N .e8 p f) : CosetIndexRepetition G := by
  have ha := (parameters h).1
  have hq : 2 ≤ p^f := ha.1.two_le.trans (Nat.le_self_pow ha.2.1.ne' _)
  refine uniform_field N hn hc h (a:=29) (by decide) (fun _ => 2) checkEight hq hq ?_
  exact frameE8.untwisted (show CFSG.Blueprint.ChevalleyExceptionalModel N .E8 p f from h).2 (by decide)

#print axioms e8_repetition

omit hn hc in
theorem tiny (hp : p.Prime) (hf : 0 < f) (hq : p^f < 5) :
    (p=2 ∧ f=1) ∨ (p=3 ∧ f=1) ∨ (p=2 ∧ f=2) := by
  have hpp := hp.two_le
  have hl := Nat.le_self_pow hf.ne' p
  have hb : f < 3 := by
    by_contra! he
    have ht := (Nat.pow_le_pow_left hpp 3).trans (Nat.pow_le_pow_right hp.pos he)
    exact (by decide : ¬ (2^3:ℕ)<5) (ht.trans_lt hq)
  have hp' : p < 5 := hl.trans_lt hq
  interval_cases p <;> interval_cases f <;> revert hp hq <;> decide +kernel

theorem e7_repetition (h : Actual N .e7 p f) : CosetIndexRepetition G := by
  have ha := (parameters h).1
  have hi : ∀ H : Subgroup N, H ≠ ⊤ → (p^f)^17 ≤ H.index :=
    frameE7.untwisted (show CFSG.Blueprint.ChevalleyExceptionalModel N .E7 p f from h).2 (by decide)
  by_cases hl : 3 ≤ p^f
  · exact uniform_field N hn hc h (a:=17) (by decide) (fun _ => 3) checkSeven
      ((show firstField .e7 ≤ 3 by decide).trans hl) hl hi
  obtain ⟨rfl,rfl⟩ : p=2 ∧ f=1 := by
    rcases tiny ha.1 ha.2.1 (by omega) with ht|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ht
    · norm_num at hl
    · norm_num at hl
  exact certified N hn hc h certE7two (fun H hh =>
    (show 443 ≤ ((2:ℕ)^1)^17 by decide).trans (hi H hh))

theorem e6_repetition (h : Actual N .e6 p f) : CosetIndexRepetition G := by
  have ha := (parameters h).1
  have hi : ∀ H : Subgroup N, H ≠ ⊤ → (p^f)^11 ≤ H.index :=
    frameE6.untwisted (show CFSG.Blueprint.ChevalleyExceptionalModel N .E6 p f from h).2 (by decide)
  by_cases hl : 5 ≤ p^f
  · refine uniform_field N hn hc h (a:=11) (by decide) (fun l => if l=2 then 9 else 5)
      checkSix ((show firstField .e6 ≤ 5 by decide).trans hl) ?_ hi
    split
    · subst f
      have hp3 : 3 ≤ p := by
        have := ha.1.two_le
        by_contra! he
        obtain rfl : p=2 := by omega
        norm_num at hl
      exact Nat.pow_le_pow_left hp3 2
    · exact hl
  rcases tiny ha.1 ha.2.1 (by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact small_exceptional N hn hc h (by decide)
  · exact certified N hn hc h certE6three (fun H hh =>
      (show 295 ≤ ((3:ℕ)^1)^11 by decide).trans (hi H hh))
  · exact certified N hn hc h certE6four (fun H hh =>
      (show 1401 ≤ ((2:ℕ)^2)^11 by decide).trans (hi H hh))

#print axioms e7_repetition
#print axioms e6_repetition

end HS.Classified
