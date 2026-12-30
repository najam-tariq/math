module

public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.GroupTheory.Index
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Subgroup.Simple

@[expose] public section

open Equiv

namespace HS.AlmostSimple

/-- A proper subgroup of a simple group gives a faithful action on its
left cosets. -/
theorem cosetAction_injective_of_simple {G : Type*} [Group G]
    [IsSimpleGroup G] (H : Subgroup G) (hH : H ≠ ⊤) :
    Function.Injective (MulAction.toPermHom G (G ⧸ H)) := by
  have hc : H.normalCore = ⊥ := by
    rcases (inferInstance : H.normalCore.Normal).eq_bot_or_eq_top with he | he
    · exact he
    · exact (hH (top_le_iff.mp (he ▸ H.normalCore_le))).elim
  have hKer : (MulAction.toPermHom G (G ⧸ H)).ker = ⊥ := by
    rwa [← Subgroup.normalCore_eq_ker]
  exact (MonoidHom.ker_eq_bot_iff _).mp hKer

/-- The faithful coset action gives the factorial lower bound on the index
of a proper subgroup of a finite simple group. -/
theorem card_le_index_factorial_of_simple {G : Type*} [Group G] [Finite G]
    [IsSimpleGroup G] (H : Subgroup G) (hH : H ≠ ⊤) :
    Nat.card G ≤ H.index.factorial := by
  classical
  letI := Fintype.ofFinite (G ⧸ H)
  have hEmb := cosetAction_injective_of_simple H hH
  have hCard := Nat.card_le_card_of_injective _ hEmb
  have hPerm : Nat.card (Perm (G ⧸ H)) = H.index.factorial := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card]
    rfl
  exact hCard.trans_eq hPerm

#print axioms cosetAction_injective_of_simple
#print axioms card_le_index_factorial_of_simple

end HS.AlmostSimple
