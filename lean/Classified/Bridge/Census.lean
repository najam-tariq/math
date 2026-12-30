module
public import Bridge.Classification
public import Bridge.Identify
public import Bridge.AllSporadic
public import CFSG.Blueprint.Catalog
import CFSG.Sporadic.Bridge.Catalogue
import CFSG.RankThree.PartOne.TCB.SchreierFinal

public section
namespace HS.Classified
open TauCeti HS.AlmostSimple
open CFSG.RankThree.PartOne.TCB
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

variable {S : Type} [Group S] [Finite S] [IsSimpleGroup S]

theorem listed (S : Type) [Group S] [Finite S] [IsSimpleGroup S] :
    CFSG.Assembly.InCatalog S :=
  TauCeti.classificationStatement_iff.mp classification S

theorem catalog (S : Type) [Group S] [Finite S] [IsSimpleGroup S] : CFSG.Blueprint.Catalog S := by
  obtain ⟨i,hi⟩ := listed S
  exact catalogBridgeFor_all i S hi

theorem schreier (hn : ∃ a b : S, ¬ Commute a b) :
    Group.IsSolvable (OuterAut S) :=
  schreierFor_inCatalog_holds S hn (listed S)

theorem alternatives (hn : ∃ a b : S, ¬ Commute a b) :
    (∃ n : ℕ, 5 ≤ n ∧ Nonempty (S ≃* alternatingGroup (Fin n))) ∨
    ClassicalModel S ∨ CFSG.Blueprint.ExceptionalRep S ∨
    (∃ s : SporadicName, Nonempty (S ≃* s.Group)) := by
  rcases catalog S with ⟨p,_,⟨e⟩⟩|ha|hcl|he|⟨s,⟨e⟩⟩
  · obtain ⟨x,y,h⟩ := hn
    exact (h (e.injective (by rw [map_mul,map_mul,mul_comm]))).elim
  · exact .inl ha
  · exact .inr (.inl (identify_classical hn hcl))
  · exact .inr (.inr (.inl he))
  · obtain ⟨u⟩ := CFSG.Sporadic.Bridge.nonempty_carrier_mulEquiv_group s
    exact .inr (.inr (.inr ⟨s,⟨e.trans u⟩⟩))

#print axioms catalog
#print axioms alternatives
#print axioms schreier
end HS.Classified
