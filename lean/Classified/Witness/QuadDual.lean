module

public import Witness.QuadHeld

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

variable {K D G : Type} [Field K] [AddCommGroup D] [Group G]
variable (S : System K D G) {X : Type} [MulAction G X] (a : X)

theorem label_index [Finite K] [Finite D] {t : K} (ht : t∉fixedCenter S a) :
    Nat.card D ≤ Nat.card ((D × D) ⧸ labels S a) := by
  classical
  let M := fixedCenter S a
  let L := labels S a
  let m := QuotientAddGroup.mk' M
  have hne : m t≠0 := fun e => ht ((QuotientAddGroup.eq_zero_iff _).mp e)
  obtain ⟨χ,hχ⟩ := AddChar.exists_apply_ne_zero.mpr hne
  let g (x : L) := QuotientAddGroup.lift L (m.comp (S.B x.val)) (by
    intro y hy
    exact (QuotientAddGroup.eq_zero_iff _).mpr (fee_fixed S a x.property hy))
  let f (x : L) := χ.compAddMonoidHom (g x)
  have hi : Function.Injective f := by
    intro x y e
    by_contra he
    obtain ⟨z,hz⟩ := S.onto (x.val-y.val) (sub_ne_zero.mpr (fun h => he (Subtype.ext h))) t
    have hh : χ (m (S.B x.val z))=χ (m (S.B y.val z)) :=
      DFunLike.congr_fun e (QuotientAddGroup.mk' L z)
    apply hχ
    rw [←hz,S.sub,map_sub,sub_eq_add_neg,AddChar.map_add_eq_mul,hh,
      ←AddChar.map_add_eq_mul,add_neg_cancel,AddChar.map_zero_eq_one]
  letI := Fintype.ofFinite ((D × D) ⧸ L)
  have he := Nat.card_le_card_of_injective f hi
  rw [Nat.card_eq_fintype_card (α:=AddChar _ ℂ),AddChar.card_eq,←Nat.card_eq_fintype_card] at he
  have hm := Nat.mul_le_mul_left (Nat.card ((D × D) ⧸ L)) he
  rw [←AddSubgroup.card_eq_card_quotient_mul_card_addSubgroup,Nat.card_prod] at hm
  by_contra! h
  exact hm.not_gt (Nat.mul_self_lt_mul_self h)

#print axioms label_index

end
end HS.AlmostSimple.Quadratic
