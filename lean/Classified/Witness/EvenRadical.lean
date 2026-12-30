module

public import Witness.EvenRoots

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

variable [CharP K 2] {v w u : V}

theorem ev_fix (g : sp B) (v : V) : Commute g (tr B v 1) ↔ g.val v=v := by
  rw [commute_iff_eq,←mul_inv_eq_iff_eq_mul,conj_tr]
  exact (ev_inj B).eq_iff

theorem ev_central (h : B.pair v u=1) (g : sp B)
    (hc : ∀ z∈radical B v, Commute g z) :
    ∃ w, B.pair v w=0 ∧ ∃ t, g=tr B v t * shear B v w := by
  have hv := (ev_fix B g v).mp (hc _ ⟨0,by simp,1,by rw [shear_trivial,mul_one]⟩)
  let w := g.val u-u
  have hu : B.pair v (g.val u)=1 := by
    have e := g.property v u
    rwa [hv,h] at e
  have hw : B.pair v w=0 := by unfold w; rw [map_sub,hu,h,sub_self]
  have hz (z : V) (hz : B.pair v z=0) : g.val z=(shear B v w).val z := by
    have hh := congrArg (fun a : sp B => a.val u)
      (hc (shear B v z) ⟨z,hz,0,by rw [tr_zero,one_mul]⟩).eq
    dsimp only [act_mul] at hh
    rw [shear_apply B hz,shear_apply B hz,h,hu,one_smul,map_add,map_add,map_smul,hv] at hh
    rw [shear_apply B hw,hz,zero_smul,add_zero,evsym B w]
    unfold w
    rw [map_sub,sub_smul]
    rw [←add_sub_assoc,eq_sub_iff_add_eq]
    rw [add_assoc,add_assoc,add_right_inj] at hh
    exact hh
  obtain ⟨a,ha⟩ := fixed_perp B (g:=(shear B v w)⁻¹*g) (first_ne B h) (by
    intro z hze
    rw [act_mul,hz z hze,←act_mul,inv_mul_cancel]; rfl)
  refine ⟨w,hw,a,?_⟩
  rw [(vec_fix_comm B (shear_fix B hw) a).symm.eq]
  exact inv_mul_eq_iff_eq_mul.mp ha

theorem ev_quadratic (hw : B.pair v w=0) (t : K) (z : V) :
    B.pair ((tr B v t*shear B v w).val z) z=t*(B.pair v z)^2 := by
  rw [act_mul,tr_apply,shear_apply B hw]
  simp only [map_add,LinearMap.add_apply,map_smul,LinearMap.smul_apply,smul_eq_mul,
    B.alt,hw,mul_zero,add_zero,zero_add]
  rw [mul_comm (B.pair w z),CharTwo.add_self_eq_zero,zero_add,mul_assoc,pow_two]

theorem ev_detect (hw : B.pair v w=0) {t : K} (ht : t≠0) (g : sp B)
    (hc : Commute g (tr B v t*shear B v w)) : g.val v=v := by
  apply sub_eq_zero.mp
  apply B.nondeg
  intro y
  obtain ⟨z,rfl⟩ := g.val.surjective y
  rw [map_sub,LinearMap.sub_apply,g.property,sub_eq_zero]
  apply CharTwo.sq_injective
  apply mul_left_cancel₀ ht
  rw [←ev_quadratic B hw,←ev_quadratic B hw,←act_mul,←hc.eq,act_mul B g,g.property]

#print axioms ev_central
#print axioms ev_detect

end
end HS.AlmostSimple.Polar
