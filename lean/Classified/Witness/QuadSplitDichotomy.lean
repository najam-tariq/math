module

public import Witness.QuadSplitRankFour
public import Witness.QuadSplitStabilizer

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
open QuadraticMap
namespace HS.AlmostSimple.Quadratic
noncomputable section

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 4000000
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]
variable (Q : QuadraticForm K E)

/-- In the split eight-dimensional paired model, an automorphism of
`POmega Q 4` either preserves the conjugacy class of the point-translation
group, or carries the lifted point-translation group to the pointwise
stabilizer of a maximal totally singular four-space. -/
theorem split_stabilize_or_pointwise (ha : Q.Anisotropic)
    (hfin : Module.finrank K E = 0)
    (F : MulAut (AxisGroup (form Q 3))) :
    (∃ a : AxisGroup (form Q 3),
      ((pointGroup (form Q 3) (twoPairs_form Q 1)).map F.toMonoidHom).map
        (MulAut.conj a).toMonoidHom =
        pointGroup (form Q 3) (twoPairs_form Q 1)) ∨
    ∃ (P : Subgroup (Omega (plane (form Q 3))))
      (W : Submodule K (PlaneSpace K (Space K E 3))),
      P.map (bar (plane (form Q 3))) =
          (pointGroup (form Q 3) (twoPairs_form Q 1)).map F.toMonoidHom ∧
      IsPGroup (ringChar K) P ∧
      Module.finrank K W = 4 ∧
      (∀ w ∈ W, plane (form Q 3) w = 0) ∧
      (∀ v, v ∈ W ↔
        v ∈ fixedSpace (plane (form Q 3)) P ∧ plane (form Q 3) v = 0) ∧
      P.map (Omega (plane (form Q 3))).subtype =
        pointwiseStabilizer (plane (form Q 3)) W := by
  obtain ⟨P, hm, hp, W, hw, hdim⟩ := paired_ranks (Q := Q) ha 1 F
  rw [show (1 : ℕ) + 3 = 4 from rfl, hfin] at hdim
  rcases hdim with h1 | ⟨_, _, h4⟩
  · exact Or.inl (paired_recognizes_of_fixed_line (Q := Q) ha 1 F P hp W hw h1 hm)
  · refine Or.inr ⟨P, W, hm, hp, h4, fun w hwW => ((hw w).mp hwW).2, hw, ?_⟩
    have hcard : Nat.card (P.map (bar (plane (form Q 3)))) = Nat.card K ^ 6 := by
      rw [hm, Subgroup.card_map_of_injective F.injective]
      exact pointGroup_card_three Q hfin
    exact pgroup_eq_pointwiseStabilizer_plane Q hfin W
      (fun w hwW => ((hw w).mp hwW).2) h4 P hp hw hcard

#print axioms split_stabilize_or_pointwise

end
end HS.AlmostSimple.Quadratic
