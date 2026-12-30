import NT.KnotTheory.PlanarShadow.OriginalConjecture
import Mathlib.Data.Int.Basic
import Mathlib.Data.List.Basic

namespace Kauffman

def arrows : List (Nat × Nat) :=
  [(12,1), (7,2), (8,13), (3,14), (9,4), (15,10), (5,16), (6,11)]

def between (tail head position : Nat) : Bool :=
  if tail < head then decide (tail < position ∧ position < head)
  else decide (tail < position ∨ position < head)

def interlace (a b : Nat × Nat) : Int :=
  (if between a.1 a.2 b.1 then 1 else 0) -
  (if between a.1 a.2 b.2 then 1 else 0)

def index (a : Nat × Nat) : Int := (arrows.map (interlace a)).sum
def coefficient (k : Nat) : Int :=
  ((arrows.map index).filter (fun n => n.natAbs == k)).map (fun n => if 0 < n then 1 else -1)
  |>.sum

theorem interlacement_indices : arrows.map index = [-2, -2, 0, 2, -4, 2, 2, 2] := by decide

theorem nonzero_u_polynomial :
    coefficient 2 = 2 ∧ coefficient 4 = -1 := by decide

#print axioms interlacement_indices
#print axioms nonzero_u_polynomial

theorem planar_shadow_certificate : PlanarShadowCertificate := by
  exact ⟨braid_closure_cycles.2, by decide,
    ⟨classical, by decide, braid_closure_cycles.1, shadow_word.2.symm⟩,
    ⟨wirtinger_infinite_cyclic⟩, Bracket.witness_jones, Flat.witness_nontrivial_flat⟩

#print axioms planar_shadow_certificate

/-- The verified witness data and its obstruction under the signed
virtual knot relation, even when reversing the knot orientation is
allowed. Planarity is represented by the classical braid certificate. -/
theorem signed_planar_shadow_certificate : PlanarShadowCertificate ∧
    ¬ Virtual.UnorientedIsotopic Virtual.witnessDiagram Virtual.unknot :=
  ⟨planar_shadow_certificate,Virtual.witness_not_unoriented_isotopic_unknot⟩

#print axioms signed_planar_shadow_certificate

end Kauffman
