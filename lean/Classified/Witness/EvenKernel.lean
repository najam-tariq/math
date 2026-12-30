module

public import Witness.EvenPair
public import Witness.PolarOuter

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

variable [CharP K 2] [Finite K] {v : V}

theorem ev_kernel_le (hv : v≠0) (F : good B) (hf : evSig B hv F=1) :
    F.val ∈ innerAut (sp B) := by
  have hadd (x y : V) : evPerm B F (x+y)=evPerm B F x+evPerm B F y := by
    apply sub_eq_zero.mp
    apply B.nondeg
    intro z
    obtain ⟨t,rfl⟩ := (evPerm B F).surjective z
    rw [map_sub,LinearMap.sub_apply,map_add B.pair,LinearMap.add_apply,
      ev_pair B hv F hf,ev_pair B hv F hf,ev_pair B hv F hf,map_add B.pair,LinearMap.add_apply,sub_self]
  let g : sp B := ⟨{ evPerm B F with
    map_add' := hadd
    map_smul' := by
      intro a x
      have h : evScalar B hv F a=a := DFunLike.congr_fun hf a
      exact (ev_smul B hv F a x).trans (by rw [h]; rfl) },ev_pair B hv F hf⟩
  refine ⟨g,?_⟩
  apply MulEquiv.ext
  intro a
  rw [MulAut.conj_apply,mul_inv_eq_iff_eq_mul]
  exact sp_ext B fun x => ev_action B F a x

theorem ev_ker (hv : v≠0) :
    (evSig B hv).ker.map (good B).subtype=innerAut (sp B) := by
  apply le_antisymm
  · rintro _ ⟨F,hF,rfl⟩
    exact ev_kernel_le B hv F hF
  rintro _ ⟨g,rfl⟩
  refine ⟨⟨MulAut.conj g,ev_inner B g⟩,MonoidHom.mem_ker.mpr ?_,rfl⟩
  ext a
  change evScalar B hv ⟨MulAut.conj g,ev_inner B g⟩ a=a
  apply smul_left_injective K (g.val.map_ne_zero_iff.mpr hv)
  dsimp only
  rw [←ev_perm_inner B g v,←ev_smul,ev_perm_inner,ev_perm_inner,map_smul]

#print axioms ev_ker

end
end HS.AlmostSimple.Polar
