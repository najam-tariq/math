import NT.DiscreteGeometry.MixedPackings.Euclidean
import NT.DiscreteGeometry.MixedPackings.FiniteTrapping

open Set Real

namespace TSStack
noncomputable section

/-- The verified geometric and finite-motion portion of the supported
construction, for an arbitrary bi-infinite sequence of O and T gaps.
This statement concerns local isolation when only a fixed finite set
of centers may move. -/
theorem Stacking.verified_geometry_and_finite_trapping (S : Stacking) :
    S.euclideanCenters.Pairwise (fun p q => sqrt 2 ≤ dist p q) ∧
    (∀ p : EuclideanSpace ℝ (Fin 4), ∃ q∈S.euclideanCenters, dist p q ≤ sqrt 21/4) ∧
    sqrt 21/4 < sqrt 2 ∧
    ∀ U : Finset Index, ∃ δ : ℝ, 0 < δ ∧
      ∀ v : Displacements U, ‖v‖ < δ → S.FeasibleDisplacement v → v=0 :=
  ⟨S.minimum_distance,S.covering_radius,Stacking.covering_radius_strict,S.finite_set_isolated⟩

#print axioms Stacking.verified_geometry_and_finite_trapping

end
end TSStack
