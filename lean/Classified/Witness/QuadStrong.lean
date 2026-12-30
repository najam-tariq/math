module

public import Witness.QuadCoords

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}


def standardFrame (d : ℕ) : Frame (form Q (d+2)) (Tail K d) := by
  refine {
    v := (pad 1 0 0,0,0), u := (pad 0 1 0,0,0)
    a := (0,pad 1 0 0,0), b := (0,pad 0 1 0,0)
    L := tailMap K E d
    qv := ?_, qu := ?_, qa := ?_, qb := ?_
    va := ?_, ub := ?_, vu := ?_, vb := ?_, au := ?_, ab := ?_
    vl := ?_, ul := ?_, al := ?_, bl := ?_
    onto := tail_onto Q }
  all_goals simp [form_apply,pairing,tailMap,pad,dotProduct,Fin.sum_univ_succ]

theorem strong_degree [Finite K] (hd : 3≤d) (X : Type) [Finite X]
    [MulAction (POmega Q d) X] [FaithfulSMul (POmega Q d) X] :
    2*Nat.card K^(2*d-4) ≤ Nat.card X := by
  obtain ⟨k,rfl⟩ : ∃ k, d=k+2 := ⟨d-2,by omega⟩
  letI : NeZero k := ⟨by omega⟩
  have he := frame_degree (form Q (k+2)) (standardFrame Q k) X
  rw [Nat.card_prod,Nat.card_fun,Nat.card_fin,←pow_add] at he
  rw [show 2*(k+2)-4=k+k by omega]
  exact he

#print axioms strong_degree

end
end HS.AlmostSimple.Quadratic
