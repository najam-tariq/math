module

public import Mathlib.GroupTheory.Sylow
public import Mathlib.GroupTheory.Coset.Card

@[expose] public section

open scoped Pointwise

namespace HS.AlmostSimple

/-- If the prime occurs to exponent one in the parent group, a Sylow
normalizer in the subgroup has order divisible by the prime and
dividing the order of the parent Sylow normalizer. Its index is
one modulo the prime. -/
theorem subgroup_order_constraint_of_sylow {G : Type*} [Group G] [Finite G]
    {p : ℕ} [Fact p.Prime] (hG : (Nat.card G).factorization p=1)
    (S : Sylow p G) (H : Subgroup G) (h : p∣Nat.card H) :
    ∃ q m : ℕ, p∣q ∧ q∣Nat.card (Subgroup.normalizer ((S : Subgroup G) : Set G)) ∧
      m%p=1%p ∧ Nat.card H=m*q := by
  have hf := (Nat.factorization_le_iff_dvd (Nat.card_pos (α:=H)).ne'
    (Nat.card_pos (α:=G)).ne').mpr H.card_subgroup_dvd_card
  have hfp := hf p
  have hpos := (Fact.out : p.Prime).factorization_pos_of_dvd (Nat.card_pos (α:=H)).ne' h
  have hH : (Nat.card H).factorization p=1 := by omega
  let T : Sylow p H := Sylow.nonempty.some
  have hT : Nat.card (T : Subgroup H)=p := by rw [T.card_eq_multiplicity,hH,pow_one]
  let U : Subgroup G := (T : Subgroup H).map H.subtype
  have hU : Nat.card U=p := (Subgroup.card_map_of_injective H.subtype_injective).trans hT
  let P : Sylow p G := Sylow.ofCard U (by rw [hG,pow_one,hU])
  have hP : (P : Subgroup G)=U := Sylow.coe_ofCard _ _
  obtain ⟨g,hg⟩ := MulAction.exists_smul_eq G P S
  have hg' := congrArg (fun A : Sylow p G => A.toSubgroup) hg
  change (g • P : Sylow p G).toSubgroup=(S : Subgroup G) at hg'
  rw [Sylow.smul_def,Sylow.pointwise_smul_def,Subgroup.pointwise_smul_def,hP] at hg'
  change U.map (MulAut.conj g).toMonoidHom=(S : Subgroup G) at hg'
  have hCard : Nat.card (Subgroup.normalizer (U : Set G))=Nat.card (Subgroup.normalizer ((S : Subgroup G) : Set G)) := by
    rw [← (Subgroup.card_map_of_injective (K:=Subgroup.normalizer (U : Set G)) (f:=(MulAut.conj g).toMonoidHom) (MulAut.conj g).injective),
      Subgroup.map_equiv_normalizer_eq,hg']
  let N := Subgroup.normalizer ((T : Subgroup H) : Set H)
  have hq : Nat.card N ∣ Nat.card (Subgroup.normalizer ((S : Subgroup G) : Set G)) := by
    have hh : N.map H.subtype ≤ Subgroup.normalizer (U : Set G) := Subgroup.le_normalizer_map _
    rw [← hCard,← Subgroup.card_map_of_injective (K:=N) H.subtype_injective]
    exact Subgroup.card_dvd_of_le hh
  have hd := Subgroup.card_dvd_of_le (Subgroup.le_normalizer (H:=(T : Subgroup H)))
  rw [hT] at hd
  have hm := card_sylow_modEq_one p H
  have hh := Subgroup.card_eq_card_quotient_mul_card_subgroup N
  have he : Nat.card (Sylow p H) = Nat.card (H ⧸ N) := T.card_eq_card_quotient_normalizer
  rw [← he] at hh
  exact ⟨Nat.card N, Nat.card (Sylow p H),hd,hq,hm,hh⟩

#print axioms subgroup_order_constraint_of_sylow
end HS.AlmostSimple
