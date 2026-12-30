module

public import Witness.QuadNeighbors

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}


def liftHom : orth Q →* orth (plane Q) where
  toFun x := (lift Q x).val
  map_one' := ortho_ext _ (fun _ => rfl)
  map_mul' _ _ := ortho_ext _ (fun _ => rfl)

theorem left_travel (h : TwoPairs Q) (hr : Regular Q) (ht : TransNull Q)
    {x y : PlaneSpace K E} (hx : Adj (plane Q) (left K E) x)
    (hy : Adj (plane Q) (left K E) y) :
    ∃ g : Omega (plane Q), g.val.val (left K E)=left K E ∧ g.val.val x=y := by
  obtain ⟨hx1,hx2,hx3⟩ := (adj_left Q x).mp hx
  obtain ⟨hy1,hy2,hy3⟩ := (adj_left Q y).mp hy
  obtain ⟨k,hk⟩ := ht ⟨_,hx2,hx3⟩ ⟨_,hy2,hy3⟩
  change k.val.val x.2.2=y.2.2 at hk
  obtain ⟨z,hz⟩ := paired_with Q hr hy2 hy3
  let t := ((x.1-y.1)/polar Q y.2.2 z) • z
  have he : polar Q t y.2.2=x.1-y.1 := by
    rw [polar_comm,polar_smul_right,smul_eq_mul,div_mul_cancel₀ _ hz]
  let g := restriction (liftHom Q) k
  have hg : g.val.val x=(x.1,0,y.2.2) := Prod.ext rfl (Prod.ext hx1 hk)
  refine ⟨⟨_,push_mem Q h t⟩ * g,?_,?_⟩
  · change (push Q t*g.val).val _=_
    rw [act_mul,show g.val.val (left K E)=left K E from (lift Q k.val).property.1,push_left]
  change (push Q t*g.val).val x=y
  rw [act_mul,hg,push_eval]
  ext <;> simp [he,hy1]

theorem adj_travel (h : TwoPairs Q) (hr : Regular Q) (ht : TransNull Q)
    (hs : Nonempty (Singular Q)) (x y : Singular (plane Q))
    {v w : PlaneSpace K E} (hv : Adj (plane Q) x.val v) (hw : Adj (plane Q) y.val w) :
    ∃ g : Omega (plane Q), g.val.val x.val=y.val ∧ g.val.val v=w := by
  let a : Singular (plane Q) := ⟨left K E,left_zero _,fun e =>
    one_ne_zero (α:=K) (congrArg Prod.fst e)⟩
  obtain ⟨i,hi⟩ := plane_trans Q hr hs x a
  obtain ⟨j,hj⟩ := plane_trans Q hr hs y a
  change i.val.val x.val=left K E at hi
  change j.val.val y.val=left K E at hj
  obtain ⟨k,hk,hk'⟩ := left_travel Q h hr ht (x:=i.val.val v) (y:=j.val.val w)
    (hi ▸ (adj_map _ i.val _ _).mpr hv) (hj ▸ (adj_map _ j.val _ _).mpr hw)
  refine ⟨j⁻¹*(k*i),?_,?_⟩
  · change (j.val⁻¹*(k.val*i.val)).val _=_
    rw [act_mul,act_mul,hi,hk]
    exact inverse_at _ hj
  change (j.val⁻¹*(k.val*i.val)).val _=_
  rw [act_mul,act_mul,hk']
  exact j.val.val.symm_apply_apply _

#print axioms adj_travel

end
end HS.AlmostSimple.Quadratic
