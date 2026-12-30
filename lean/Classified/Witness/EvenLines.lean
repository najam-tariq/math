module

public import Witness.EvenIndex

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

variable [CharP K 2] {v : V}

def evPerm (F : good B) : Equiv.Perm V := Classical.choose F.property

omit [CharP K 2] in
theorem ev_spec (F : good B) (x : V) : F.val (tr B x 1)=tr B (evPerm B F x) 1 :=
  Classical.choose_spec F.property x

theorem ev_perm_zero (F : good B) : evPerm B F 0=0 := by
  apply ev_inj B
  change tr B _ _=tr B _ _
  rw [←ev_spec,ev_zero,map_one]

theorem ev_perm_ne (F : good B) (hv : v≠0) : evPerm B F v≠0 :=
  fun he => hv ((evPerm B F).injective (he.trans (ev_perm_zero B F).symm))

theorem ev_ortho (F : good B) (x y : V) :
    B.pair (evPerm B F x) (evPerm B F y)=0 ↔ B.pair x y=0 := by
  rw [←ev_comm,←ev_comm,←ev_spec,←ev_spec,commute_iff_eq,commute_iff_eq,
    ←map_mul,←map_mul,F.val.injective.eq_iff]

theorem ev_action (F : good B) (g : sp B) (x : V) :
    evPerm B F (g.val x)=(F.val g).val (evPerm B F x) := by
  apply ev_inj B
  change tr B _ _=tr B _ _
  rw [←ev_spec,←conj_tr,←conj_tr,map_mul,map_mul,map_inv,ev_spec]

theorem ev_line (F : good B) (hv : v≠0) (a : K) :
    ∃ b : K, evPerm B F (a • v)=b • evPerm B F v := by
  apply perp_line B (ev_perm_ne B F hv)
  intro y hy
  obtain ⟨z,rfl⟩ := (evPerm B F).surjective y
  rw [ev_ortho,map_smul,LinearMap.smul_apply,(ev_ortho B F _ _).mp hy,smul_zero]

def evScalar (hv : v≠0) (F : good B) (a : K) := Classical.choose (ev_line B F hv a)

theorem ev_smul (hv : v≠0) (F : good B) (a : K) (x : V) :
    evPerm B F (a • x)=evScalar B hv F a • evPerm B F x := by
  by_cases hx : x=0
  · rw [hx,smul_zero,ev_perm_zero,smul_zero]
  obtain ⟨g,_,hg⟩ := move_in B ⊤ (fun _ _ => trivial) hv hx
  rw [←hg,←map_smul,ev_action,ev_action,Classical.choose_spec (ev_line B F hv a),map_smul]
  rfl

#print axioms ev_smul

end
end HS.AlmostSimple.Polar
