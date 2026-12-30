module

public import Bridge.NamedCover
public import Bridge.ListedOuter
public import Bridge.SporadicOrdersOnly

/-! No order, outer automorphism, subgroup index or classification
hypothesis remains inside the sporadic branch. -/
public section
namespace HS.Classified
open TauCeti HS.AlmostSimple
set_option maxHeartbeats 1200000

theorem all_sporadic_repetition {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [IsSimpleGroup N]
    (hn : ∃ a b : N, ¬ Commute a b)
    (hc : ∀ g : G, (∀ a : N, Commute g (a:G)) → g = 1)
    (s : SporadicName) (e : N ≃* s.Group) : CosetIndexRepetition G := by
  have hs := (Nat.card_congr e.toEquiv).trans (catalog_order s)
  have he : Nat.card (OuterAut N) ∣ (atlas s).outerBound := by
    by_cases ho : s = .ONan
    · subst s; exact outCard_four e
    have ha : atlas s ≠ .ON := by revert ho; cases s <;> decide
    rw [AtlasRow.outerBound,if_neg ha]
    exact outCard_two hn e ho
  apply AtlasRow.orders_and_largest N (atlas s) hs ((quotient_card_dvd_outer N hc).trans he)
  intro hbig
  have h : s = .B ∨ s = .M := by revert hbig; cases s <;> decide
  rcases h with rfl|rfl
  · exact fun H hh => le_trans (by decide : AtlasRow.B.floorIndex ≤ 4096) ((b_bound e).2 H hh)
  · exact fun H hh => le_trans (by decide : AtlasRow.M.floorIndex ≤ 8192) ((m_bound e).2 H hh)

#print axioms all_sporadic_repetition

end HS.Classified
