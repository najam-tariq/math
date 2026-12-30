module

public import Witness.NormalExtension
public import Witness.SimpleCosetIndex
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

namespace HS.AlmostSimple

noncomputable section

open MulAction

/-- If a subgroup `U` of `P` is nontrivial and every subgroup of `P` not
containing `U` has index at least `m`, then any faithful `P`-set has at least
`m` elements. -/
theorem degree_ge_of_subgroup_bound {G X : Type} [Group G] [Finite G]
    [Finite X] [MulAction G X] [FaithfulSMul G X] (P : Subgroup G) (U : Subgroup P)
    (hU : U ≠ ⊥) {m : Nat}
    (hbound : ∀ H : Subgroup P, ¬ U ≤ H → m ≤ H.index) :
    m ≤ Nat.card X := by
  classical
  obtain ⟨u, hu, hune⟩ : ∃ u : P, u ∈ U ∧ u ≠ 1 := by
    by_contra h
    apply hU
    rw [eq_bot_iff]
    intro u hu
    by_contra hne
    exact h ⟨u, hu, hne⟩
  have hx : ∃ x : X, ((u : P) : G) • x ≠ x := by
    by_contra h
    apply hune
    apply Subtype.ext
    apply FaithfulSMul.eq_of_smul_eq_smul (M := G) (α := X)
    intro x
    change ((u : P) : G) • x = ((1 : P) : G) • x
    rw [show ((1 : P) : G) = (1 : G) from rfl, one_smul]
    by_contra hne
    exact h ⟨x, hne⟩
  obtain ⟨x, hxne⟩ := hx
  let H : Subgroup P := stabilizer P x
  have hH : ¬ U ≤ H := by
    intro hle
    exact hxne (hle hu)
  have hb := hbound H hH
  have hi : H.index = (orbit P x).ncard := MulAction.index_stabilizer P x
  have hle : (orbit P x).ncard ≤ Nat.card X := by
    rw [← Set.ncard_univ X]
    exact Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
  omega

/-- A proper subgroup index bound for a finite simple group follows from the
subgroup-index bound for a nontrivial subgroup `U` of any subgroup `P`. -/
theorem index_ge_of_subgroup_bound {G : Type} [Group G] [Finite G]
    [IsSimpleGroup G] (P : Subgroup G) (U : Subgroup P) (hU : U ≠ ⊥)
    {m : Nat}
    (hbound : ∀ H : Subgroup P, ¬ U ≤ H → m ≤ H.index)
    (H : Subgroup G) (hH : H ≠ ⊤) : m ≤ H.index := by
  classical
  letI : MulAction G (G ⧸ H) := inferInstance
  letI : FaithfulSMul G (G ⧸ H) :=
    ⟨fun he => cosetAction_injective_of_simple H hH (Equiv.ext he)⟩
  have h := degree_ge_of_subgroup_bound (G := G) (X := G ⧸ H) P U hU hbound
  rw [Subgroup.index_eq_card]
  exact h

#print axioms degree_ge_of_subgroup_bound
#print axioms index_ge_of_subgroup_bound

end

end HS.AlmostSimple
