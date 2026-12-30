import NT.KnotTheory.PlanarShadow.Wirtinger
import NT.KnotTheory.PlanarShadow.Components
import NT.KnotTheory.PlanarShadow.Flat

namespace Kauffman

def Level.isClassical : Level → Bool
  | .real _ _ _ => true
  | .virtual _ => false

/-- The braid witness has a single cycle in its strand closure. -/
def IsKnotClosure (word : List Level) : Prop :=
  (List.range 3).map (fun p => (trace word p).1) = [2,0,1]

/-- The exact witness has a classical closed-braid realization of the
unsigned encounter order. This certificate deliberately states
planarity by exhibiting the classical braid rather than axiomatizing it. -/
def HasClassicalBraidShadow (word : List Level) : Prop :=
  ∃ classicalWord : List Level, classicalWord.all Level.isClassical ∧ IsKnotClosure classicalWord ∧
    (visitOrbit classicalWord 3 0).map Visit.label = (visitOrbit word 3 0).map Visit.label

/-- Scope of the formal diagram certificate. Nontriviality is stated in
the Turaev string model; no ambient equivalence predicate is added here. -/
structure PlanarShadowCertificate : Prop where
  oneComponent : IsKnotClosure witness
  crossingCount : (Bracket.smoothingData diagramVisits 8).length = 8
  shadow : HasClassicalBraidShadow witness
  group : Nonempty (KnotGroup ≃* Multiplicative ℤ)
  jones : ∀ d, Bracket.coeff Bracket.witnessBracket d = if d = 0 then 1 else 0
  flatNontrivial : ¬ Flat.Homotopic (flatArrowCode diagramVisits (List.range 8)) []

end Kauffman
