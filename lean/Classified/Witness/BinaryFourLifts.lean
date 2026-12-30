module

public import Witness.BinaryFourTables

@[expose] public section

open Matrix Equiv
open scoped MatrixGroups
namespace HS.AlmostSimple.BinaryFour

open BinaryRankOne BinaryGeometry

/-- A lift transports each row to a row in the new table. -/
def Lifts (g : S) (p : Alt) : Prop :=
  ∀ x : Space, ∀ b : Point, ∃ c : Point, ∀ a : Point,
    p.val (label x b a) = label (g.val *ᵥ x) c (p.val a)

def check (i j : Fin 4) (h : i≠j) : Prop :=
  ∀ k : Fin 16, ∀ b a : Point,
    let p := images i j
    let c := p (tables k b (p 0))
    p (tables k b a) = label ((gen i j h).val *ᵥ vec k) c (p a)

instance (i j : Fin 4) (h : i≠j) : Decidable (check i j h) := by
  unfold check
  infer_instance

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
theorem tables_checked : ∀ i j (h : i≠j), check i j h := by decide +kernel

theorem gen_lifts (i j : Fin 4) (h : i≠j) : Lifts (gen i j h) (even i j) := by
  intro x b
  let p := images i j
  refine ⟨p (tables (code x) b (p 0)),fun a => ?_⟩
  have he := tables_checked i j h (code x) b a
  rw [decode] at he
  exact he

#print axioms gen_lifts

end HS.AlmostSimple.BinaryFour
