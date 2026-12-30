module
public import Bridge.Power
public import Bridge.SuzukiIndex

public section
namespace HS.Classified
open HS.AlmostSimple HS.AlmostSimple.Weighted

theorem suzuki_repetition {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] [IsSimpleGroup N]
    (hn : ∃ a b : N, ¬ Commute a b)
    (hc : ∀ g : G, (∀ a : N, Commute g (a : G)) → g = 1)
    {p f : ℕ} (h : Actual N .suzuki p f) : CosetIndexRepetition G := by
  have hp : p = 2 := (show CFSG.Blueprint.SuzukiModel N p f from h).1
  subst p
  by_cases he : f < 7
  · exact small_exceptional N hn hc h (Nat.pow_lt_pow_right (by decide) he)
  refine via_power N hn hc h (a:=2) (r:=5) (d:=4) (by decide) (by decide)
    (Suzuki.order_le _) (Suzuki.index h) ?_
  have ht : outer .suzuki (2^f) f = f := by simp [outer,automorphismFactor]
  rw [ht, show (17 * quotientMassBound f)^24 * ((4:ℕ):ℚ)^12 =
      (34 * quotientMassBound f)^24 by norm_num; ring]
  exact Suzuki.growth (by omega)

#print axioms suzuki_repetition
end HS.Classified
