module

public import Witness.QuadShared

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1600000


theorem exchange_axis (h : TwoPairs Q) (hr : Regular Q) (ht : TransNull Q)
    {x : E} (hx : Q x=0) (hn : x≠0) :
    ∃ g : Omega (plane Q), g.val.val (left K E)=mid K x ∧ g.val.val (mid K x)=left K E := by
  have hl : left K E≠0 := fun e => one_ne_zero (α:=K) (congrArg Prod.fst e)
  have hm : mid K x≠0 := fun e => hn (congrArg (fun t => t.2.2) e)
  have ha : Adj (plane Q) (left K E) (mid K x) := (adj_left Q _).mpr ⟨rfl,hx,hn⟩
  have hb : Adj (plane Q) (mid K x) (left K E) := by
    refine ⟨left_zero Q,by rw [polar_comm,left_pair]; rfl,?_⟩
    rintro ⟨c,hc⟩
    simpa [left,mid] using congrArg Prod.fst hc
  exact adj_travel Q h hr ht ⟨⟨x,hx,hn⟩⟩ ⟨_,left_zero _,hl⟩
    ⟨_,(mid_eval Q _).trans hx,hm⟩ ha hb

theorem singular_criterion [Finite K] (h : TwoPairs Q) (hr : Regular Q) (ht : TransNull Q)
    (x : E) : Q x=0 ↔ x=0 ∨ Shared (pointGroup Q h) (tr Q h x) := by
  constructor
  · intro hx
    by_cases hn : x=0
    · exact Or.inl hn
    obtain ⟨g,ha,hb⟩ := exchange_axis Q h hr ht hx hn
    right
    refine ⟨bar _ g,⟨Multiplicative.ofAdd (-x),((conjugate_tr Q h g _ _).mpr
      (push_exchanged Q hx g.val ha hb)).symm⟩,?_⟩
    by_contra! he
    obtain ⟨c,hc⟩ := (normal_axis Q h hr g).mp he
    rw [ha] at hc
    exact hn ((congrArg (fun v => v.2.2) hc).trans (smul_zero c))
  rintro (rfl|⟨g,hg,b,hb,hn⟩)
  · exact Q.map_zero
  obtain ⟨k,rfl⟩ := (show Function.Surjective (bar (plane Q)) from QuotientGroup.mk'_surjective _) g
  by_contra he
  exact hn (point_line Q h k (conjugate_axis Q h hr k he hg) b hb)

#print axioms singular_criterion

end
end HS.AlmostSimple.Quadratic
