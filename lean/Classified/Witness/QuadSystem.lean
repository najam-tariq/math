module

public import Witness.QuadPoints

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}

variable {D : Type} [AddCommGroup D] [Module K D]

variable (F : Frame Q D) [Nontrivial D]


def actionSystem : System K D (project (orth Q)) where
  T t := centralProjection _ (centerStep Q F t)
  W x := centralProjection _ (walk Q F x)
  fee := cost Q F
  add a b := by rw [base_add,map_mul]
  zero := by rw [base_zero,map_one]
  idle := by rw [walk_zero,map_one]
  comm t x := (walk_comm Q F t x).map _
  combine x y := by rw [←map_mul,walk_add,map_mul]
  B := bracket Q F
  eval _ _ := rfl
  sub := bracket_sub Q F
  onto := bracket_onto Q F
  ne := center_ne Q F

omit [Module K D] [Nontrivial D] in
private theorem system_degree {G : Type} [Group G] (S : System K D G)
    [Finite K] [Finite D] (X : Type) [Finite X] [MulAction G X] [FaithfulSMul G X] :
    2*Nat.card D ≤ Nat.card X := by
  obtain ⟨x,hx⟩ : ∃ x : X, S.T 1 • x≠x := by
    by_contra! h
    exact S.ne (FaithfulSMul.eq_of_smul_eq_smul fun x => (h x).trans (one_smul _ x).symm)
  exact count_points S x hx

include F in
theorem frame_degree [Finite K] [Finite D] (X : Type) [Finite X]
    [MulAction (project (orth Q)) X] [FaithfulSMul (project (orth Q)) X] :
    2*Nat.card D ≤ Nat.card X := by
  exact system_degree (actionSystem Q F) X

#print axioms frame_degree

end
end HS.AlmostSimple.Quadratic
