module

public import Bridge.CentralPairCount
public import CFSG.Blueprint.NativeSporadic
import CFSG.Monster.SteinbergMCatalogNativeIso
import CFSG.Monster.Existence.TwoB

public section
namespace HS.Classified
open CFSG CFSG.Blueprint CFSG.Monster CFSG.Monster.Visible CFSG.Monster.Existence
open HS.AlmostSimple
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-- Embed the extraspecial group in the visible 2B centralizer and then in
the simple group through its Y443 presentation. -/
theorem monster_index {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (e : S ≃* NativeSporadic.M) (H : Subgroup S) (hne : H ≠ ⊤) :
    8192 ≤ H.index := by
  let u := MulEquiv.ofBijective _
    (ComponentClassification.BMCase.catalog_fM_comp_mulEquiv_bijective e)
  let j := (cent xGmat).subtype.comp centGmatEquiv.symm.toMonoidHom
  have hj : Function.Injective j :=
    (cent xGmat).subtype_injective.comp centGmatEquiv.symm.injective
  let f := (u.symm.toMonoidHom.comp j).comp rhoQvis.subtype
  have hi : Function.Injective f :=
    (u.symm.injective.comp hj).comp rhoQvis.subtype_injective
  have hs := isExtraspecialPGroup_rhoQvis
  have hcen : Nat.card (Subgroup.center rhoQvis) = 2 := hs.2.2.2
  letI : Finite rhoQvis := Nat.finite_of_card_ne_zero (natCard_rhoQvis.trans_ne (by decide))
  have hm := CentralPair.index_of_embedding hs.2.1.le
    (hcen.symm ▸ Nat.prime_two) f hi H hne
  rw [hcen,natCard_rhoQvis] at hm
  by_contra! hx
  exact (not_lt.mpr hm) (Nat.pow_lt_pow_left hx (by decide : (2:ℕ) ≠ 0))

#print axioms monster_index
end HS.Classified
