module

public import Witness.EvenLines

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

variable [CharP K 2] {v : V}

theorem ev_perm_mul (F G : good B) (x : V) :
    evPerm B (F*G) x=evPerm B F (evPerm B G x) := by
  apply ev_inj B
  change tr B _ _=tr B _ _
  rw [←ev_spec,←ev_spec,←ev_spec,Subgroup.coe_mul,MulAut.mul_apply]

theorem ev_perm_inner (g : sp B) (x : V) :
    evPerm B ⟨MulAut.conj g,ev_inner B g⟩ x=g.val x := by
  apply ev_inj B
  exact (ev_spec B _ _).symm.trans (conj_tr B g x 1)

theorem ev_add (x : V) (a b : K) :
    tr B ((a+b) • x) 1=tr B (a • x) 1 * tr B (b • x) 1 := by
  rw [tr_scale,tr_scale,tr_scale,←tr_add,CharTwo.add_sq,add_mul]

variable [Finite K]

def evRing (hv : v≠0) (F : good B) : RingAut K := by
  have hi : Function.Injective (evScalar B hv F) := by
    intro a b h
    apply smul_left_injective K hv
    apply (evPerm B F).injective
    rw [ev_smul B hv,ev_smul B hv,h]
  exact {
    Equiv.ofBijective _ ((Nat.bijective_iff_injective_and_card _).mpr ⟨hi,rfl⟩) with
    map_mul' := by
      intro a b
      change evScalar B hv F (a*b)=evScalar B hv F a*evScalar B hv F b
      apply smul_left_injective K (ev_perm_ne B F hv)
      dsimp only
      rw [←ev_smul,mul_smul,mul_smul,←ev_smul,←ev_smul]
    map_add' := by
      intro a b
      change evScalar B hv F (a+b)=evScalar B hv F a+evScalar B hv F b
      apply smul_left_injective K (ev_perm_ne B F hv)
      dsimp only
      apply ev_inj B
      change tr B _ _=tr B _ _
      rw [←ev_smul,←ev_spec,ev_add,map_mul,ev_spec,ev_spec,ev_smul B hv,ev_smul B hv,ev_add] }

def evSig (hv : v≠0) : good B →* RingAut K where
  toFun := evRing B hv
  map_one' := by
    ext a
    change evScalar B hv 1 a=a
    apply smul_left_injective K (ev_perm_ne B 1 hv)
    dsimp only
    rw [←ev_smul]
    have he (x : V) : evPerm B 1 x=x := (ev_inj B) (ev_spec B 1 x).symm
    rw [he,he]
  map_mul' F G := by
    ext a
    change evScalar B hv (F*G) a=evScalar B hv F (evScalar B hv G a)
    apply smul_left_injective K (ev_perm_ne B (F*G) hv)
    dsimp only
    rw [←ev_smul,ev_perm_mul,ev_perm_mul,ev_smul B hv G,ev_smul B hv F]

#print axioms evSig

end
end HS.AlmostSimple.Polar
