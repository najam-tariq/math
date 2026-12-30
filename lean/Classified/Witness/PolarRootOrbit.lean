module

public import Witness.PolarRootCenter

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

variable {v : V} {p : ℕ} [Fact p.Prime] [CharP K p] [Finite V]

theorem root_preimage (hp : Odd p) (h2 : (2:K)≠0) (hd : p ∣ Nat.card V)
    (f : MulAut (P B)) (hv : v≠0) :
    ∃ x : V, x≠0 ∧ ∀ a : K, ∃ b, f (root B x a)=root B v b := by
  let π := f.toMonoidHom.comp (proj B)
  have hπ : Function.Surjective π :=
    f.surjective.comp (QuotientGroup.mk'_surjective _)
  obtain ⟨S,hS⟩ := ((radical_pgroup B p v).map (proj B)).exists_le_sylow
  obtain ⟨T,hT⟩ := Sylow.mapSurjective_surjective hπ p S
  obtain ⟨x,hx,hfix⟩ := fixed_vector B hd T
  refine ⟨x,hx,fun a => central_root B hp h2 hv _ ?_⟩
  intro g hg
  have hm : proj B g∈T.toSubgroup.map π := by
    rw [←Sylow.coe_mapSurjective hπ,hT]
    exact hS ⟨g,hg,rfl⟩
  obtain ⟨t,ht,he⟩ := hm
  rw [←he]
  exact (vec_fix_comm B (hfix t ht) a).symm.map π

theorem root_image (hp : Odd p) (h2 : (2:K)≠0) (hd : p ∣ Nat.card V)
    (f : MulAut (P B)) (hv : v≠0) :
    ∃ y : V, y≠0 ∧ ∀ a : K, ∃ b, f (root B v a)=root B y b := by
  obtain ⟨x,hx,h⟩ := root_preimage B hp h2 hd f hv
  obtain ⟨g,_,hg⟩ := move_in B ⊤ (fun _ _ => Subgroup.mem_top _) hx hv
  obtain ⟨k,hk⟩ := (show Function.Surjective (proj B) from QuotientGroup.mk'_surjective _) (f (proj B g))
  refine ⟨k.val v,k.val.map_ne_zero_iff.mpr hv,fun a => ?_⟩
  obtain ⟨b,hb⟩ := h a
  refine ⟨b,?_⟩
  have he := congrArg f (root_conj B g x a)
  rw [hg,map_mul,map_mul,map_inv,hb,←hk,root_conj] at he
  exact he.symm

#print axioms root_image

end
end HS.AlmostSimple.Polar
