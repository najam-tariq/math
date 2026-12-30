module

public import Bridge.Census
import CFSG.Sporadic.Bridge.Catalogue
public import Witness.AlternatingAllDegrees
public import Witness.ProjectiveAll
public import Witness.EvenAll
public import Witness.UnitComplete
public import Witness.QuadSplitOddFinal

/-! Reduction of precisely the manuscript theorem. An unresolved case
must be a group of one of the exceptional types (including Tits). -/
public section
namespace HS.Classified
open HS.AlmostSimple
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

variable {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] [IsSimpleGroup N]
  (hn : ∃ a b : N, ¬ Commute a b)
  (hc : ∀ g : G, (∀ a : N, Commute g (a : G)) → g = 1)

include hc in
theorem classical_repetition (h : CFSG.Milestones.ClassicalRep N)
    (hna : ∃ a b : N, ¬ Commute a b) : CosetIndexRepetition G := by
  cases identify_classical hna h with
  | linear K n hl e => exact FieldGeometry.all_projective_socle N e hl hc
  | symplectic K d hd hx e => exact Polar.symplectic_socle N e hd hx hc
  | unitary K q n h hu e => exact Hermitian.all_unitary_socles N h e hu hc
  | orthogonal K E Q h hs ho d hd e =>
    exact Quadratic.quadratic_extension_complete N Q h rfl hs ho hd e hc

include hn hc in
theorem nonexceptional (h : ¬ CFSG.Blueprint.ExceptionalRep N) : CosetIndexRepetition G := by
  rcases catalog N with ⟨p,_,⟨e⟩⟩|⟨n,h5,⟨e⟩⟩|hcl|he|⟨s,⟨e⟩⟩
  · obtain ⟨a,b,hne⟩ := hn
    exact (hne (e.injective (by rw [map_mul,map_mul,mul_comm]))).elim
  · exact alternating_extension_of_socle_all h5 N e hc
  · exact classical_repetition N hc hcl hn
  · exact (h he).elim
  · obtain ⟨u⟩ := CFSG.Sporadic.Bridge.nonempty_carrier_mulEquiv_group s
    exact all_sporadic_repetition N hn hc s (e.trans u)

#print axioms classical_repetition
#print axioms nonexceptional

include hn hc in
theorem every_socle :
    CosetIndexRepetition G ∨
      (CFSG.Blueprint.ExceptionalRep N ∧ Group.IsSolvable (G ⧸ N)) := by
  by_cases he : CFSG.Blueprint.ExceptionalRep N
  · letI := schreier hn
    exact .inr ⟨he,quotient_solvable_of_outer N hc⟩
  · exact .inl (nonexceptional N hn hc he)
#print axioms every_socle

end HS.Classified
