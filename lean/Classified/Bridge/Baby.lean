module

public import Bridge.CentralPairCount
public import CFSG.Blueprint.NativeSporadic
import CFSG.Monster.B.Cbar.LocalStructure
import CFSG.LocalAnalysis.ComponentClassification.BMCaseBabySchreier

public section
namespace HS.Classified
open CFSG CFSG.Blueprint CFSG.Monster.B
open HS.AlmostSimple

/-- The Baby Monster contains an extraspecial 2-group of order 2^23.
This bound uses only that subgroup, not a maximal subgroup table. -/
theorem baby_index {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (e : S ≃* NativeSporadic.B) (H : Subgroup S) (hne : H ≠ ⊤) :
    4096 ≤ H.index := by
  obtain ⟨iso⟩ := ComponentClassification.BMCase.nonempty_pinnedB_equiv_Cbar
  let u := (e.trans iso).symm
  let f := u.toMonoidHom.comp Ebar.subtype
  have hi : Function.Injective f := u.injective.comp Ebar.subtype_injective
  have hs := Ebar_extraspecial
  have hcen : Nat.card (Subgroup.center Ebar) = 2 := hs.1.2.2.2
  have hm := CentralPair.index_of_embedding hs.1.2.1.le
    (hcen.symm ▸ Nat.prime_two) f hi H hne
  rw [hcen,hs.2] at hm
  by_contra! hx
  exact (not_lt.mpr hm) (Nat.pow_lt_pow_left hx (by decide : (2:ℕ) ≠ 0))

#print axioms baby_index
end HS.Classified
