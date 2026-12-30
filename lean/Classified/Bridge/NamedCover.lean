module

public import Witness.SporadicCoverage
public import Witness.SocleOuter
public import Bridge.NamedOrders

@[expose] public section

namespace HS.Classified
open TauCeti HS.AlmostSimple
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def atlas : SporadicName → AtlasRow
  | .M11 => .M11
  | .M12 => .M12
  | .M22 => .M22
  | .M23 => .M23
  | .M24 => .M24
  | .J1 => .J1
  | .J2 => .J2
  | .HS => .HS
  | .J3 => .J3
  | .McL => .McL
  | .He => .He
  | .Ru => .Ru
  | .Suz => .Suz
  | .ONan => .ON
  | .Co3 => .Co3
  | .Co2 => .Co2
  | .Fi22 => .Fi22
  | .HN => .HN
  | .Ly => .Ly
  | .Th => .Th
  | .Fi23 => .Fi23
  | .Co1 => .Co1
  | .J4 => .J4
  | .Fi24Prime => .Fi24
  | .B => .B
  | .M => .M

theorem catalog_order (s : SporadicName) : Nat.card s.Group = (atlas s).size := by
  apply (listed_sizes s).trans
  cases s <;> rfl

variable {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] [IsSimpleGroup N]
    (hc : ∀ g : G, (∀ a : N, Commute g (a:G)) → g = 1)
include hc

theorem baby_by_order (e : N ≃* SporadicName.B.Group) : CosetIndexRepetition G := by
  obtain ⟨ho,hi⟩ := b_bound e
  have hs := (Nat.card_congr e.toEquiv).trans (catalog_order .B)
  have hd : Nat.card (OuterAut N) = 1 := ho
  apply AtlasRow.checked_extension N .B hs ((quotient_card_dvd_outer N hc).trans
    (by rw [hd]; exact one_dvd _))
  exact fun H hn => le_trans (by decide : AtlasRow.B.floorIndex ≤ 4096) (hi H hn)

theorem monster_by_order (e : N ≃* SporadicName.M.Group) : CosetIndexRepetition G := by
  obtain ⟨ho,hi⟩ := m_bound e
  have hs := (Nat.card_congr e.toEquiv).trans (catalog_order .M)
  have hd : Nat.card (OuterAut N) = 1 := ho
  apply AtlasRow.checked_extension N .M hs ((quotient_card_dvd_outer N hc).trans
    (by rw [hd]; exact one_dvd _))
  exact fun H hn => le_trans (by decide : AtlasRow.M.floorIndex ≤ 8192) (hi H hn)

#print axioms catalog_order
#print axioms baby_by_order
#print axioms monster_by_order

end HS.Classified
