/- Frozen reference for family 040. Keep separate from the candidate import graph. -/
import NT.KnotTheory.PlanarShadow.UnorientedKnot
import NT.KnotTheory.PlanarShadow.PlanarBraid

namespace Kauffman

/-- An enumerated Gauss word has exactly one overpass and one underpass
of each crossing, with the same writhe on both visits. -/
def ValidGaussWord (n : ℕ) (word : List Visit) : Prop :=
  (∀ v∈word, v.label<n) ∧
  ∀ j : Fin n,
    (word.filter (fun v => v.label==j.val && v.isOver)).length=1 ∧
    (word.filter (fun v => v.label==j.val && !v.isOver)).length=1 ∧
    (∀ v∈word, v.label=j.val → v.positive=Virtual.writhe word j.val)
  deriving Decidable

/-- A based, one-component oriented virtual diagram. The list traces
its parameter circle. The Wirtinger base cut can be chosen separately
from the beginning of the Gauss word. -/
structure GaussDiagram where
  crossings : ℕ
  word : List Visit
  baseCut : ℕ
  valid : ValidGaussWord crossings word
  uniqueEnds : (Flat.ends (Virtual.forget (Virtual.signedCode word (List.range crossings)))).Nodup

namespace GaussDiagram

def diagram (D : GaussDiagram) : Virtual.Diagram :=
  ⟨Virtual.signedCode D.word (List.range D.crossings),D.uniqueEnds⟩

def HasPlanarShadow (D : GaussDiagram) : Prop :=
  Plane.IsPlanarUnsignedCode (D.word.map Visit.label)

abbrev WirtingerGroup (D : GaussDiagram) :=
  WirtingerGroupFor D.crossings (D.word.drop D.baseCut++D.word.take D.baseCut)

def bracket (D : GaussDiagram) : Bracket.Poly :=
  if D.crossings=0 then [(0,1)] else
    Bracket.normalizedStateSum D.word.length (Bracket.smoothingData D.word D.crossings)

def UnitJones (D : GaussDiagram) : Prop :=
  ∀ d, Bracket.coeff D.bracket d=if d=0 then 1 else 0

def IsVirtualUnknot (D : GaussDiagram) : Prop :=
  Virtual.UnorientedIsotopic D.diagram Virtual.unknot

end GaussDiagram

/-- Kauffman (1999), printed pp. 684–685. An almost classical virtual
knot, in the unsigned planar-code sense of that paper, with cyclic
Wirtinger group and unit Jones polynomial is conjectured trivial. -/
def PlanarShadowConjecture : Prop :=
  ∀ D : GaussDiagram, D.HasPlanarShadow →
    Nonempty (D.WirtingerGroup ≃* Multiplicative ℤ) →
    D.UnitJones → D.IsVirtualUnknot

def counterexampleDiagram : GaussDiagram :=
  ⟨8,diagramVisits,3,by decide,by decide⟩

theorem counterexample_planar : counterexampleDiagram.HasPlanarShadow :=
  Plane.witness_unsigned_shadow_planar

theorem counterexample_cyclic_group :
    Nonempty (counterexampleDiagram.WirtingerGroup ≃* Multiplicative ℤ) :=
  ⟨wirtinger_infinite_cyclic⟩

theorem counterexample_unit_jones : counterexampleDiagram.UnitJones := by
  intro d
  change Bracket.coeff (if (8:ℕ)=0 then [(0,1)] else Bracket.witnessBracket) d=_
  simpa using Bracket.witness_jones d

theorem counterexample_not_virtual_unknot : ¬ counterexampleDiagram.IsVirtualUnknot :=
  Virtual.witness_not_unoriented_isotopic_unknot

theorem planar_shadow_conjecture_false : ¬ PlanarShadowConjecture := by
  intro h
  exact counterexample_not_virtual_unknot
    (h counterexampleDiagram counterexample_planar counterexample_cyclic_group counterexample_unit_jones)

#print axioms planar_shadow_conjecture_false

end Kauffman
