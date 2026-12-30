/- Frozen reference for family 053. Keep separate from the candidate import graph. -/
import NT.RepresentationTheory.PermutationPolytopes.SmallStatement
import NT.RepresentationTheory.PermutationPolytopes.LargeStatement
import NT.RepresentationTheory.PermutationPolytopes.Faithfulness
import Mathlib.Analysis.Convex.Combination

namespace PermutationPolytope

noncomputable section

variable {G Y : Type*} [AddCommGroup G] [Fintype G] [AddAction G Y]

/-- The representation polytope is the convex hull of the actual real
permutation matrices, represented by their ordered pairs of indices. -/
def permutationPolytope : Set (Y×Y → ℝ) :=
  convexHull ℝ (Set.range (fun g : G => fun xy : Y×Y => entry ℝ g xy.1 xy.2))

theorem representationPolytopeDim_eq_polytope :
    representationPolytopeDim (G:=G) (Y:=Y) =
      Module.finrank ℝ (affineSpan ℝ (permutationPolytope (G:=G) (Y:=Y))).direction := by
  rw [permutationPolytope,affineSpan_convexHull,direction_affineSpan]
  rfl

/-- Both recorded instances of Baumeister–Haase–Nill–Paffenholz
Conjecture 5.2 are false, with the same group and the original stable
equivalence, rather than a change of group or combinatorial model. -/
theorem permutation_polytope_conjecture_5_2_false :
    ¬ SmallInstanceOfConjecture52 ∧ ¬ LargeInstanceOfConjecture52 :=
  ⟨smallInstanceOfConjecture52_false,largeInstanceOfConjecture52_false⟩

#print axioms representationPolytopeDim_eq_polytope
#print axioms permutation_polytope_conjecture_5_2_false

end
end PermutationPolytope
