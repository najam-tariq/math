module

public import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple
public import Witness.AlternatingSixPerms

@[expose] public section

open Equiv

namespace HS.AlmostSimple

def adjacentThree (i : Fin 4) : Perm (Fin 6) :=
  let a : Fin 6 := ⟨i.val,by omega⟩
  let b : Fin 6 := ⟨i.val+1,by omega⟩
  let c : Fin 6 := ⟨i.val+2,by omega⟩
  swap a c * swap a b

theorem adjacentThree_even (i : Fin 4) : Perm.sign (adjacentThree i) = 1 := by
  have h : ∀ j : Fin 4, Perm.sign (adjacentThree j) = 1 := by decide +kernel
  exact h i

def adjacentComm (i : Fin 4) (g : Perm (Fin 6)) : Perm (Fin 6) :=
  adjacentThree i * g * (adjacentThree i)⁻¹ * g⁻¹

def reachesThree (g : Perm (Fin 6)) : Prop :=
  g.support.card = 3 ∨
    ∃ i : Fin 4, (adjacentComm i g).support.card = 3 ∨
      ∃ j : Fin 4, (adjacentComm j (adjacentComm i g)).support.card = 3

instance (g : Perm (Fin 6)) : Decidable (reachesThree g) := by
  unfold reachesThree
  infer_instance

set_option maxRecDepth 20000 in
set_option maxHeartbeats 20000000 in
theorem reachesThree_test :
    ((smallPerms 6).filter (fun g => Perm.sign g = 1 ∧ g ≠ 1 ∧ ¬reachesThree g)) = ∅ := by
  decide +kernel

theorem alternatingSix_card_actual : Nat.card (alternatingGroup (Fin 6)) = 360 := by
  rw [nat_card_alternatingGroup,Nat.card_fin]
  decide

/-- The library now supplies the full alternating simplicity theorem. -/
theorem alternatingSix_isSimpleGroup : IsSimpleGroup (alternatingGroup (Fin 6)) :=
  alternatingGroup.isSimpleGroup (by rw [Nat.card_fin]; decide)

#print axioms reachesThree_test
#print axioms alternatingSix_isSimpleGroup

end HS.AlmostSimple
