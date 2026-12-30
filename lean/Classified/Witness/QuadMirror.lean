module

public import Witness.QuadLevel

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K E : Type} [Field K] [AddCommGroup E] [Module K E]
variable {d : ℕ} (Q : QuadraticForm K E)

open QuadraticMap
variable {u v w z : E}


open BinarySp (NZ nz_card)
variable [Finite K] [Finite E] (h : Q.Anisotropic) (hs : Nat.card E=Nat.card K^2)

include h hs in
theorem local_mirror (hv : v≠0) (hw : Q w≠0) (hp : polar Q v w=0)
    (g : orth Q) (hg : g.val v=v) (x : E) (hx : g.val x≠x) :
    g.val x=(reflect Q hw).val x := by
  have he : polar Q v (x-g.val x)=0 := by
    have ht := preserve Q g v x
    rw [hg] at ht
    rw [polar_sub_right,ht,sub_self]
  have hw0 : w≠0 := by rintro rfl; simp at hw
  obtain ⟨b,hb⟩ := perp_line Q h hs hv hw0 hp he
  have hb0 : b≠0 := fun e => hx.symm (sub_eq_zero.mp (hb.symm.trans (by rw [e,zero_smul])))
  have hd := reflect_diff Q h (g.property x).symm hx.symm
  have hq : Q (x-g.val x)≠0 := fun hz => hx.symm (sub_eq_zero.mp (h _ hz))
  have hr : reflect Q hq=reflect Q hw := by
    have lift (u : E) (hu : Q u≠0) (he : b • w=u) : reflect Q hu=reflect Q hw := by
      subst u
      exact reflect_scale Q b hb0 hw hu
    exact lift _ hq hb
  rw [hr] at hd
  exact hd.symm

include h hs in
theorem global_mirror (hv : v≠0) (hw : Q w≠0) (hp : polar Q v w=0)
    (g : orth Q) (hg : g.val v=v) (hne : g≠1) : g=reflect Q hw := by
  obtain ⟨x,hx⟩ : ∃ x, g.val x≠x := by
    by_contra! ha
    exact hne (ortho_ext Q ha)
  have hex := local_mirror Q h hs hv hw hp g hg x hx
  apply ortho_ext Q
  intro y
  by_cases hy : g.val y=y
  · have he := local_mirror Q h hs hv hw hp g hg (x+y) (by rw [map_add,hy]; exact fun e => hx (add_right_cancel e))
    rw [map_add,map_add,hex,add_right_inj] at he
    exact he
  exact local_mirror Q h hs hv hw hp g hg y hy

#print axioms global_mirror

end
end HS.AlmostSimple.Quadratic
