module

public import Witness.EvenCollision

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

variable [CharP K 2] {G : Type} [Group G] (π : sp B →* G) {x y : V}

omit [CharP K 2] in
theorem slide (h : π (tr B x 1)=π (tr B y 1)) {w : V} (hw : B.pair w x=0)
    (hy : B.pair w y≠0) (s : K) :
    π (tr B (y+s • w) 1)=π (tr B y 1) := by
  let g := tr B w (s / B.pair w y)
  have h1 : g.val x=x := by simp [g,tr_apply,hw]
  have h2 : g.val y=y+s • w := by rw [tr_apply,div_mul_cancel₀ _ hy]
  have he := congrArg π (conj_tr B g x 1)
  rw [h1,map_mul,map_mul,h,←map_mul,←map_mul,conj_tr,h2] at he
  exact he

theorem nonorth_collapse (β : K) (hb : β≠0) (hb' : β≠1)
    (he : π (tr B x 1)=π (tr B y 1)) (hxy : B.pair x y≠0) :
    ∃ z : V, z≠0 ∧ π (tr B z 1)=1 := by
  have hx : x≠0 := by intro h; simp [h] at hxy
  have hβ := slide B π he (B.alt x) hxy β
  have hy : B.pair y (y+β • x) ≠ 0 := by
    rw [map_add,B.alt,zero_add,map_smul,smul_eq_mul,evsym B y x]
    exact mul_ne_zero hb hxy
  have hh := slide B π hβ.symm (B.alt y) hy 1
  rw [one_smul,add_comm y (β • x),add_assoc,show y+y=0 by rw [←one_smul K y,←add_smul,CharTwo.add_self_eq_zero,zero_smul],add_zero,add_comm (β • x) y,hβ,←he] at hh
  refine ⟨(1+β) • x,smul_ne_zero (fun h => hb' (by
    have hh' := add_left_cancel (h.trans (CharTwo.add_self_eq_zero (1:K)).symm)
    exact hh')) hx,?_⟩
  rw [←line_product,map_mul,hh,←map_mul,ev_twice,map_one]

theorem collapse (β : K) (hb : β≠0) (hb' : β≠1) (hx : x≠0) (hne : y≠x)
    (he : π (tr B x 1)=π (tr B y 1)) :
    ∃ z : V, z≠0 ∧ π (tr B z 1)=1 := by
  by_cases h : ∀ w, B.pair x w=0 → B.pair y w=0
  · obtain ⟨a,rfl⟩ := perp_line B hx h
    have ha : 1+a≠0 := fun e => hne (by
      have eq : a=1 := add_left_cancel (e.trans (CharTwo.add_self_eq_zero (1:K)).symm)
      rw [eq,one_smul])
    exact ⟨_,smul_ne_zero ha hx,by rw [←line_product,map_mul,←he,←map_mul,ev_twice,map_one]⟩
  push Not at h
  obtain ⟨w,hw,hw'⟩ := h
  have ht := slide B π he ((evsym B w x).trans hw) (by rwa [evsym]) 1
  rw [one_smul] at ht
  exact nonorth_collapse B π β hb hb' ht.symm (by rw [map_add,B.alt,zero_add]; exact hw')

#print axioms collapse

end
end HS.AlmostSimple.Polar
