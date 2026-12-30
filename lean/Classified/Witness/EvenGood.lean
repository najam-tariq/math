module

public import Witness.EvenTypes

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

variable [CharP K 2] [Finite V] {v u : V}

def good : Subgroup (MulAut (sp B)) where
  carrier := {F | ∃ e : Equiv.Perm V, ∀ x, F (tr B x 1)=tr B (e x) 1}
  one_mem' := ⟨1,fun _ => rfl⟩
  mul_mem' := by
    rintro F G ⟨e,h⟩ ⟨e',h'⟩
    exact ⟨e*e',fun x => by rw [MulAut.mul_apply,h',h]; rfl⟩
  inv_mem' := by
    rintro F ⟨e,h⟩
    refine ⟨e.symm,fun x => F.injective ?_⟩
    change F (F.symm _) = _
    rw [F.apply_symm_apply,h,e.apply_symm_apply]

omit [CharP K 2] [Finite V] in
theorem ev_inner (g : sp B) : MulAut.conj g∈good B :=
  ⟨g.val.toEquiv,fun x => conj_tr B g x 1⟩

omit [CharP K 2] [Finite V] in
theorem ev_zero : tr B (0:V) 1=1 := sp_ext B fun x => by simp [tr_apply]

theorem ev_good {F : MulAut (sp B)} (hv : v≠0) (h : ∃ y, F (tr B v 1)=tr B y 1) :
    F∈good B := by
  obtain ⟨y,hy⟩ := h
  have hm (x : V) : ∃ z, F (tr B x 1)=tr B z 1 := by
    by_cases hx : x=0
    · exact ⟨0,by rw [hx,ev_zero,map_one]⟩
    obtain ⟨g,_,hg⟩ := move_in B ⊤ (fun _ _ => trivial) hv hx
    exact ⟨(F g).val y,by rw [←hg,←conj_tr,map_mul,map_mul,map_inv,hy,conj_tr]⟩
  choose e he using hm
  have hi : Function.Injective e := by
    intro a b h
    apply ev_inj B
    exact F.injective ((he a).trans (by rw [h,←he]))
  exact ⟨Equiv.ofBijective e ((Nat.bijective_iff_injective_and_card e).mpr ⟨hi,rfl⟩),he⟩

theorem ev_bad [Finite K] (h : B.pair v u=1) (hd : 2 ∣ Nat.card V)
    {F : MulAut (sp B)} (hf : F∉good B) :
    ∃ x, x≠0 ∧ ∃ w : perp B v u, w≠0 ∧ F (tr B x 1)=shear B v w.val := by
  obtain ⟨x,hx,w,hw,t,he⟩ := ev_image B h hd F
  by_cases ht : t=0
  · rw [ht,tr_zero,one_mul] at he
    let z : perp B v u := ⟨w+B.pair u w • v,by
      change (B.pair v _,B.pair u _)=(0,0)
      rw [map_add,map_add,map_smul,map_smul,B.alt,hw,evsym B u v,h,smul_zero,smul_eq_mul,
        mul_one,CharTwo.add_self_eq_zero,CharTwo.add_self_eq_zero]⟩
    have hz : F (tr B x 1)=shear B v z.val := he.trans (ev_shear_line B hw _).symm
    refine ⟨x,hx,z,?_,hz⟩
    intro e
    rw [e,Submodule.coe_zero,shear_trivial,←ev_zero] at hz
    exact hf (ev_good B hx ⟨0,hz⟩)
  obtain ⟨g,_,hg⟩ := move_in B ⊤ (fun _ _ => trivial) (first_ne B h) hx
  have hh : (F * MulAut.conj g) (tr B v 1)=tr B v t * shear B v w := by
    rw [MulAut.mul_apply,MulAut.conj_apply,conj_tr,hg,he]
  obtain ⟨y,hy⟩ := ev_recognize B (first_ne B h) hw ht _ hh
  rw [MulAut.mul_apply,MulAut.conj_apply,conj_tr,hg] at hy
  exact (hf (ev_good B hx ⟨y,hy⟩)).elim

#print axioms ev_bad

end
end HS.AlmostSimple.Polar
