module

public import Witness.EvenFlat

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

variable [CharP K 2] {v u : V} {α : Type} [MulAction (sp B) α] {a : α}

theorem bad_flat (h : B.pair v u=1) (hs : Shifts B a v u) {x : perp B v u}
    (hx : x≠0) (hb : Bad B a v u x) : Flat B a v u x := by
  have he : Hit B a v u x 0 := by
    have h0 : tr B (0:perp B v u).val 1=1 := sp_ext B fun t => by simp [tr_apply]
    unfold Hit
    rw [h0,one_smul]
    exact hb
  exact (flat_or_line B h hs he).resolve_right (by
    rintro ⟨t,ht⟩
    exact hx (by rw [ht,smul_zero]))

theorem line_product (x : V) (t : K) :
    tr B x 1 * tr B (t • x) 1 = tr B ((1+t) • x) 1 := by
  rw [tr_scale,tr_scale,←tr_add,CharTwo.add_sq,one_pow,mul_one,mul_one]

theorem collision (h : B.pair v u=1) (hs : Shifts B a v u) {x y : perp B v u}
    (hx : x≠0) (hn : ¬ Flat B a v u x) (hy : y≠x) (he : Hit B a v u x y) :
    ∃ b : K, b≠0 ∧ y=b • x ∧ Flat B a v u ((1+b) • x) := by
  obtain ⟨b,hb⟩ := (flat_or_line B h hs he).resolve_left hn
  have hb0 : b≠0 := fun hz => hx (by rw [hb,hz,zero_smul])
  have hx' : y=b⁻¹ • x := by rw [hb,inv_smul_smul₀ hb0]
  refine ⟨_,inv_ne_zero hb0,hx',bad_flat B h hs ?_ ?_⟩
  · rw [add_smul,one_smul,←hx']
    intro ht
    apply hy
    exact add_left_cancel (ht.trans (show x+x=0 by
      rw [←one_smul K x,←add_smul,CharTwo.add_self_eq_zero,zero_smul]).symm)
  · obtain ⟨t,ht⟩ := he
    refine ⟨t,?_⟩
    rw [hx'] at ht
    change tr B ((1+b⁻¹) • x.val) 1 • a=_
    have hh : tr B x.val 1 * tr B (b⁻¹ • x.val) 1=tr B (b⁻¹ • x.val) 1 * tr B x.val 1 := by
      rw [tr_scale,←tr_add,←tr_add,add_comm]
    rw [←line_product,hh,mul_smul,ht]
    let z := b⁻¹ • x
    change tr B z.val 1 • (tr B v t • (tr B z.val 1 • a))=_
    rw [←mul_smul,(vec_fix_comm B (perp_tr B z) t).eq,mul_smul,
      ←mul_smul (tr B z.val 1),ev_twice,one_smul]

#print axioms collision

end
end HS.AlmostSimple.Polar
