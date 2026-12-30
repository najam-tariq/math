module

public import Witness.EvenGood

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

variable [CharP K 2] [Finite K] [Finite V] {v u : V}

theorem ev_index_cases (h : B.pair v u=1) (hd : 2 ∣ Nat.card V) :
    (good B).index=1 ∨ (good B).index=2 := by
  by_cases he : ∀ F, F∈good B
  · exact Or.inl (Subgroup.index_eq_one.mpr (top_unique (fun F _ => he F)))
  push Not at he
  obtain ⟨G,hG⟩ := he
  refine Or.inr (Subgroup.index_eq_two_iff_exists_notMem_and'.mpr
    ⟨G⁻¹,fun e => hG ((good B).inv_mem_iff.mp e),fun F => ?_⟩)
  by_cases hF : F∈good B
  · exact Or.inr hF
  obtain ⟨x,hx,w,hw,h1⟩ := ev_bad B h hd hF
  obtain ⟨y,_,z,hz,h2⟩ := ev_bad B h hd hG
  obtain ⟨g,hg,he⟩ := act_perp B h z w hz hw
  left
  apply ev_good B hx
  refine ⟨(G.symm g).val y, G.injective ?_⟩
  change G (G.symm (F _))=_
  rw [G.apply_symm_apply,←conj_tr,map_mul,map_mul,map_inv,G.apply_symm_apply,h2,shear_conj,hg,he,h1]

#print axioms ev_index_cases

end
end HS.AlmostSimple.Polar
