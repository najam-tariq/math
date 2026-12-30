module

public import Witness.QuadTranslation

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}


variable {g : orth (plane Q)}

theorem comm_push_eval (hg : ∀ x, Commute g (push Q x)) (x : E) (v : PlaneSpace K E) :
    g.val ((push Q x).val v)=(push Q x).val (g.val v) :=
  congrArg (fun k : orth (plane Q) => k.val v) (hg x).eq

theorem comm_push_left (h : TwoPairs Q) (hg : ∀ x, Commute g (push Q x)) :
    g.val (left K E)=(g.val (right K E)).2.1 • left K E := by
  obtain ⟨x,y,_,_,_,_,hp,_⟩ := h
  have ht := congrArg g.val (push_second Q x y (right K E))
  rw [map_sub,comm_push_eval Q hg,map_sub,comm_push_eval Q hg,push_second,map_smul,hp] at ht
  simpa [right] using ht.symm

theorem push_comm (x y : E) : Commute (push Q x) (push Q y) := by
  rw [commute_iff_eq,←push_add,←push_add,add_comm]

theorem comm_push_scalar (h : TwoPairs Q) (hg : ∀ x, Commute g (push Q x)) :
    ∃ c : K, c*c=1 ∧ ∃ u : E, ∀ v, g.val v=c • (push Q u).val v := by
  let c := (g.val (right K E)).2.1
  have hl : g.val (left K E)=c • left K E := comm_push_left Q h hg
  have hc : c*c=1 := by
    have ht := preserve _ g (left K E) (right K E)
    rw [hl,polar_smul_left,left_pair,left_pair] at ht
    exact ht
  let u := (c • g.val (right K E)).2.2
  have hr : g.val (right K E)=c • (push Q u).val (right K E) := by
    have ht := unique_partner Q (c • g.val (right K E))
      (by rw [QuadraticMap.map_smul,g.property,right_zero,smul_zero]) (by rw [left_pair]; exact hc)
    rw [push_right,show partnerVec Q u=_ from ht.symm,smul_smul,hc,one_smul]
  refine ⟨c,hc,u,?_⟩
  intro v
  have he : v=(v.1+Q v.2.2) • left K E + (v.2.1-1) • right K E +
      (push Q v.2.2).val (right K E) := by
    rw [push_right]
    ext <;> simp [left,right,partnerVec]
  generalize v.1+Q v.2.2=a, v.2.1-1=b, v.2.2=x at he
  rw [he,map_add,map_add,map_smul,map_smul,comm_push_eval Q hg,hl,hr,map_smul,
    map_add,map_add,map_smul,map_smul,push_left,comm_push_eval Q (fun y => push_comm Q u y)]
  module

#print axioms comm_push_scalar

end
end HS.AlmostSimple.Quadratic
