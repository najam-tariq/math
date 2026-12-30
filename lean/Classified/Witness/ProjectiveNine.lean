module

public import Witness.NineSubgroup
public import Witness.AlternatingSixOuter

@[expose] public section

open Matrix Equiv
open scoped MatrixGroups

namespace HS.AlmostSimple

/-- The exceptional isomorphism is induced by the faithful six-coset
action of the actual PSL₂(9), not by the unrelated ten-point line. -/
noncomputable def pslTwoNine_equiv_A6 : PSL(2,FieldNine) ≃* A6 := by
  classical
  let t := Classical.choose NineCoeff.exists_square_neg_one
  have ht : t^2=-1 := Classical.choose_spec NineCoeff.exists_square_neg_one
  let H := NineSubgroup.sixtySubgroup t ht
  let X := PSL(2,FieldNine) ⧸ H
  letI : Fintype X := Fintype.ofFinite X
  have hH : Nat.card H = 60 := NineSubgroup.sixtySubgroup_card t ht
  have hi := H.index_mul_card
  rw [hH,pslTwoNine_card] at hi
  have hX : Fintype.card X = 6 := by
    rw [← Nat.card_eq_fintype_card]
    change H.index = 6
    omega
  let f₀ : PSL(2,FieldNine) →* Perm X := MulAction.toPermHom _ X
  have hCore : H.normalCore = ⊥ := NineSubgroup.sixtySubgroup_core t ht
  have hf₀ : Function.Injective f₀ := by
    apply (MonoidHom.ker_eq_bot_iff _).mp
    change (MulAction.toPermHom (PSL(2,FieldNine)) (PSL(2,FieldNine) ⧸ H)).ker = ⊥
    exact (Subgroup.normalCore_eq_ker H).symm.trans hCore
  let e := Fintype.equivFinOfCardEq hX
  let f : PSL(2,FieldNine) →* Perm (Fin 6) := e.permCongrHom.toMonoidHom.comp f₀
  have hfi : Function.Injective f := e.permCongrHom.injective.comp hf₀
  let em := f.ofInjective hfi
  have hR : Nat.card f.range = 360 :=
    (Nat.card_congr em.toEquiv).symm.trans pslTwoNine_card
  have hS : Nat.card (Perm (Fin 6)) = 720 := by
    rw [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_fin]
    decide
  have hInd := f.range.index_mul_card
  rw [hR,hS] at hInd
  have he := Perm.eq_alternatingGroup_of_index_eq_two (show f.range.index = 2 by omega)
  exact em.trans (MulEquiv.subgroupCongr he)

/-- The L₂(9) duplicate now feeds the actual A₆ socle theorem. -/
theorem pslTwoNine_extension_of_socle {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (e : N ≃* PSL(2,FieldNine))
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g=1) :
    CosetIndexRepetition G :=
  alternatingSix_extension_of_socle N (e.trans pslTwoNine_equiv_A6) hC

#print axioms pslTwoNine_equiv_A6
#print axioms pslTwoNine_extension_of_socle

end HS.AlmostSimple
