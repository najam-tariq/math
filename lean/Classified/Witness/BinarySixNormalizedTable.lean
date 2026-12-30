module

public import Witness.BinarySixOrbitData

@[expose] public section

namespace HS.AlmostSimple.BinarySixOrbitRows

open BinarySixBits

def eligible (i : Fin 6) (u v : Row) : Prop :=
  u ≠ 0 ∧ v ≠ 0 ∧ pairing u v = false ∧
  let T := transvection u v
  let X := mul (codes i) T
  let Y := mul (code4 i) T
  fifteenth X = BinarySixBits.one ∧ cube X ≠ BinarySixBits.one ∧ fifth X ≠ BinarySixBits.one ∧
  twentyFirst Y = BinarySixBits.one ∧ cube Y ≠ BinarySixBits.one ∧ seventh Y ≠ BinarySixBits.one

instance (i : Fin 6) (u v : Row) : Decidable (eligible i u v) := by
  unfold eligible
  infer_instance

def found (i : Fin 6) (u v : Row) : Prop :=
  ∃ (j : Fin 2) (n : Fin 31), i = chosen j ∧ transvection u v = orbit j n

instance (i : Fin 6) (u v : Row) : Decidable (found i u v) := by
  unfold found
  infer_instance

set_option maxRecDepth 65000 in
set_option maxHeartbeats 0 in
theorem normalized_table : ∀ (i : Fin 6) (u v : Row), eligible i u v → found i u v := by
  intro i
  fin_cases i <;> decide +kernel

#print axioms normalized_table
end HS.AlmostSimple.BinarySixOrbitRows
