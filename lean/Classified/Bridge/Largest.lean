module

public import Bridge.Baby
public import Bridge.Monster
public import CFSG.Sporadic.Bridge.Catalogue
public import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphisms
import CFSG.Monster.SteinbergMCatalogInner
import CFSG.LocalAnalysis.ComponentClassification.BMCaseBabySchreier
import CFSG.HardMathSupport.Solomon.Coordinator.SporOrders

public section
namespace HS.Classified
open CFSG CFSG.Blueprint TauCeti CFSG.ComponentClassification.OuterAutomorphisms
open CFSG.HardMathSupport.Solomon.Coordinator
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
variable {S : Type} [Group S] [Finite S] [IsSimpleGroup S]

theorem native_equivalence {s : SporadicName} (e : S ≃* s.Group) :
    Nonempty (S ≃* NativeSporadic.Carrier s) :=
  ⟨e.trans (CFSG.Sporadic.Bridge.nonempty_carrier_mulEquiv_group s).some.symm⟩

theorem baby_data (e : S ≃* SporadicName.B.Group) :
    Nat.card S = 4154781481226426191177580544000000 ∧ Nat.card (Outer S) = 1 ∧
    ∀ H : Subgroup S, H ≠ ⊤ → 4096 ≤ H.index := by
  obtain ⟨u⟩ := native_equivalence e
  have ue : S ≃* NativeSporadic.B := u
  refine ⟨(Nat.card_congr e.toEquiv).trans (sporadicOrdersTable_holds .B), ?_, baby_index ue⟩
  change (inner S).index = 1
  rw [Subgroup.index_eq_one]
  exact top_unique fun a _ => CFSG.ComponentClassification.BMCase.inner_of_mulEquiv_pinnedB S ⟨ue⟩ a

theorem monster_data (e : S ≃* SporadicName.M.Group) :
    Nat.card S = 808017424794512875886459904961710757005754368000000000 ∧
    Nat.card (Outer S) = 1 ∧ ∀ H : Subgroup S, H ≠ ⊤ → 8192 ≤ H.index := by
  obtain ⟨u⟩ := native_equivalence e
  have ue : S ≃* NativeSporadic.M := u
  refine ⟨(Nat.card_congr e.toEquiv).trans (sporadicOrdersTable_holds .M), ?_, monster_index ue⟩
  change (inner S).index = 1
  rw [Subgroup.index_eq_one]
  exact top_unique fun a _ =>
    CFSG.ComponentClassification.BMCase.catalogM_mulAut_mem_inner S inferInstance ⟨ue⟩ a

#print axioms baby_data
#print axioms monster_data
end HS.Classified
