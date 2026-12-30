module

public import Bridge.Census
import CFSG.RankThree.PartTwo.Sec4.Item47Native
import CFSG.LocalAnalysis.SeitzReduction.F4PilotCatEvenExcOrders

public section
namespace HS.Classified
open HS.AlmostSimple CFSG.Blueprint

theorem tits_repetition {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] [IsSimpleGroup N]
    (hc : ∀ g : G, (∀ a : N, Commute g (a:G)) → g=1)
    {p f : ℕ} (hm : ReeTitsModel N .Tits p f) : CosetIndexRepetition G := by
  have hp : p = 2 := hm.1.2.2.2.1
  subst p
  have hs : Nat.card N = AtlasRow.Tits.size :=
    CFSG.SeitzReduction.F4Pilot.EvenExc.card_of_reeTitsModel_tits hm
  have ho : Nat.card (OuterAut N) = 2 :=
    CFSG.RankThree.PartTwo.Sec4.card_outer_tits N f hm
  exact AtlasRow.extension_by_order N .Tits (by decide) hs
    ((quotient_card_dvd_outer N hc).trans ho.dvd)

#print axioms tits_repetition
end HS.Classified
