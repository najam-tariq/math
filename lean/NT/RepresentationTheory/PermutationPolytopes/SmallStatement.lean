import NT.RepresentationTheory.PermutationPolytopes.CharacterRank
import NT.RepresentationTheory.PermutationPolytopes.SmallAction

namespace PermutationPolytope

noncomputable section

theorem smallAction_dimension :
    representationPolytopeDim (G:=SmallDual) (Y:=SmallAction)=29 := by
  classical
  let e : {v : SmallDual // smallAllowed v} ≃
      {χ : Dual SmallDual // actionSupports χ SmallAction} :=
    smallSelfDual.toEquiv.subtypeEquiv fun v => (smallAction_support v).symm
  have hs := representationPolytopeDim_add_one_eq_support_card (G:=SmallDual) (Y:=SmallAction)
  rw [← Fintype.card_congr e,smallAllowed_card] at hs
  omega

/-- Conjecture 5.2 at the specific 29-dimensional permutation polytope
requires an action of the very same group on at most twice its dimension,
with stable equivalence as in Definition 2.1 of the original paper. -/
def SmallInstanceOfConjecture52 : Prop :=
  ∃ (k : ℕ) (A : AddAction SmallDual (Fin k)),
    letI := A
    k≤2*representationPolytopeDim (G:=SmallDual) (Y:=SmallAction) ∧
      StablyEquivalent (actionRepresentation (G:=SmallDual) (Y:=SmallAction) ℝ)
        (actionRepresentation (G:=SmallDual) (Y:=Fin k) ℝ)

theorem smallInstanceOfConjecture52_false : ¬ SmallInstanceOfConjecture52 := by
  rintro ⟨k,A,hk,hA⟩
  letI := A
  have hl := smallStable_degree_lower hA
  rw [smallAction_dimension] at hk
  rw [Fintype.card_fin] at hl
  omega

#print axioms smallAction_dimension
#print axioms smallInstanceOfConjecture52_false

end
end PermutationPolytope
