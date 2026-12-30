module

public import Witness.QuadFrame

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


def centerStep (t : K) : commutator (orth Q) := ⟨_,base_mem Q F t⟩
def first (x : D) : commutator (orth Q) := ⟨_,first_mem Q F x⟩
def second (x : D) : commutator (orth Q) := ⟨_,second_mem Q F x⟩

theorem center_ne : centralProjection _ (centerStep Q F 1)≠1 := by
  intro h
  have hz := (QuotientGroup.eq_one_iff _).mp h
  obtain ⟨x,hx⟩ := exists_ne (0:D)
  obtain ⟨y,hy⟩ := F.onto x hx 1
  let k := shear Q F.a (F.L x)
  have hk : k.val F.b=F.b := axis_fixed Q F.qa (F.al _) (by rw [polar_comm,F.ab]) (F.bl _)
  have ht := Subgroup.mem_center_iff.mp hz (⟨k,opposite_mem Q F x⟩ : commutator (orth Q))
  have hh := congrArg (fun z : commutator (orth Q) => z.val.val F.b) ht
  change k.val ((shear Q F.v ((1:K) • F.u)).val F.b) =
    (shear Q F.v ((1:K) • F.u)).val (k.val F.b) at hh

  rw [one_smul,hk,shear_apply Q F.qv F.vu,shift,F.vb,F.ub,mul_zero,add_zero,
    zero_smul,add_zero,one_smul,map_sub,hk,sub_right_inj] at hh
  unfold k at hh
  rw [shear_apply Q F.qa (F.al _),shift,polar_comm Q F.a F.v,F.va,one_smul] at hh
  have hh' := congrArg (fun z => polar Q z (F.L y)) hh
  try dsimp only at hh'
  rw [polar_sub_left,polar_add_left,polar_smul_left,F.al,smul_zero,sub_zero,hy] at hh'
  exact one_ne_zero (add_left_cancel (hh'.trans (add_zero _).symm))

#print axioms center_ne

end
end HS.AlmostSimple.Quadratic
