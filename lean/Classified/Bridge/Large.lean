module
public import Bridge.LargeModel
public import Bridge.LargeSmall
public import Bridge.LargeGrowth

public section
namespace HS.Classified
open HS.AlmostSimple HS.AlmostSimple.Weighted
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

theorem large_repetition {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [IsSimpleGroup N]
    (hn : ∃ a b : N, ¬ Commute a b)
    (hc : ∀ g : G, (∀ a : N, Commute g (a:G)) → g = 1)
    {p f : ℕ} (h : Actual N .f4Twisted p f) : CosetIndexRepetition G := by
  obtain ⟨hp,hf,ho⟩ : p=2 ∧ 3 ≤ f ∧ f%2=1 := (parameters h).1.2.2.2 (by decide)
  subst p
  have hi := large_index h
  by_cases hl : 9 ≤ f
  · refine from_trimmed N hn hc h (a:=3) (r:=16) (t:=large_cofactor (2^f)) (n:=f*12)
      ?_ (large_cofactor_le (Nat.le_self_pow (by omega) _)) (by decide) hi ?_
    · rw [pow_mul,groupOrder,large_cofactor]; ring
    · have ht : outer .f4Twisted (2^f) f = f := by simp [outer,automorphismFactor]
      rw [ht]
      exact large_growth hl
  have he : f=3 ∨ f=5 ∨ f=7 := by omega
  rcases he with rfl|rfl|rfl
  · exact certified N hn hc h certLarge8 (fun H hh =>
      (show 106 ≤ ((2:ℕ)^3)^3 by decide).trans (hi H hh))
  · exact certified N hn hc h certLarge32 (fun H hh =>
      (show 65 ≤ ((2:ℕ)^5)^3 by decide).trans (hi H hh))
  · exact certified N hn hc h certLarge128 (fun H hh =>
      (show 31 ≤ ((2:ℕ)^7)^3 by decide).trans (hi H hh))

#print axioms large_repetition
end HS.Classified
