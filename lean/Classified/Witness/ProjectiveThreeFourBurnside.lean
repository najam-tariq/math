module

public import Witness.SimpleCosetIndex
public import Mathlib.GroupTheory.GroupAction.FixedPoints

@[expose] public section

open Set
open scoped BigOperators

namespace HS.AlmostSimple

section

variable {S G α : Type*} [Group S] [Group G] [MulAction G α]

private def fixedConjEquiv (g x y : G) (h : g*x*g⁻¹=y) :
    MulAction.fixedBy α x ≃ MulAction.fixedBy α y where
  toFun t := ⟨g • t.val,by
    change y • (g • t.val)=g • t.val
    rw [← h,←mul_smul,mul_assoc,inv_mul_cancel,mul_one,mul_smul]
    exact congrArg (g • ·) t.property⟩
  invFun t := ⟨g⁻¹ • t.val,by
    change x • (g⁻¹ • t.val)=g⁻¹ • t.val
    have hr : g⁻¹*y*g=x := by rw [←h]; simp [mul_assoc]
    rw [← hr,←mul_smul,mul_assoc,mul_inv_cancel,mul_one,mul_smul]
    exact congrArg (g⁻¹ • ·) t.property⟩
  left_inv t := Subtype.ext (inv_smul_smul g t.val)
  right_inv t := Subtype.ext (smul_inv_smul g t.val)

/-- Burnside's formula forces the positive number of points moved by
each nonidentity element to be a multiple of the subgroup order. -/
theorem degree_ge_of_conjugate_subgroup [Finite S] [Nontrivial S] [Finite α]
    [FaithfulSMul G α] (i : S →* G) (hi : Function.Injective i)
    (hconj : ∀ x y : S, x≠1 → y≠1 → ∃ g : G, g*i x*g⁻¹=i y) :
    Nat.card S ≤ Nat.card α := by
  classical
  obtain ⟨s,hs⟩ := exists_ne (1:S)
  letI : MulAction S α := MulAction.compHom α i
  letI : Fintype S := Fintype.ofFinite S
  letI : Fintype α := Fintype.ofFinite α
  letI (t : S) : Fintype (MulAction.fixedBy α t) := Fintype.ofFinite _
  letI : Fintype (MulAction.orbitRel.Quotient S α) := Fintype.ofFinite _
  let c := Fintype.card (MulAction.fixedBy α s)
  have fixed_count (y : S) (hy : y≠1) : Fintype.card (MulAction.fixedBy α y)=c := by
    obtain ⟨g,hg⟩ := hconj y s hy hs
    exact Fintype.card_congr (fixedConjEquiv (α:=α) g (i y) (i s) hg)
  have hnonfix : ∃ a : α, (i s) • a≠a := by
    by_contra! h
    have hm : i s = 1 :=
      FaithfulSMul.eq_of_smul_eq_smul (fun x => (h x).trans (one_smul G x).symm)
    exact hs (hi (hm.trans (map_one i).symm))
  obtain ⟨x,hx⟩ := hnonfix
  have hsmall : c < Fintype.card α := Fintype.card_subtype_lt (p:=fun t => t∈MulAction.fixedBy α s) hx
  have hone : Fintype.card (MulAction.fixedBy α (1 : S))=Fintype.card α :=
    Fintype.card_congr (Equiv.subtypeUnivEquiv (fun x => one_smul S x))
  have hsum := MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group S α
  have hsum' : (∑ y ∈ (Finset.univ.erase (1:S)), Fintype.card (MulAction.fixedBy α y)) = (Fintype.card S - 1)*c := by
    rw [Finset.sum_congr rfl (fun y hy => fixed_count y (Finset.ne_of_mem_erase hy)),
      Finset.sum_const,nsmul_eq_mul,Finset.card_erase_of_mem (Finset.mem_univ _),Finset.card_univ,Nat.cast_id]
  rw [←Finset.sum_erase_add Finset.univ (fun y : S => Fintype.card (MulAction.fixedBy α y)) (Finset.mem_univ (1:S)),
    hsum',hone] at hsum
  have hpos : 0 < Fintype.card S := Fintype.card_pos
  have hd : Fintype.card S ∣ Fintype.card α - c := by
    have he : Fintype.card α - c =
        Fintype.card (MulAction.orbitRel.Quotient S α) * Fintype.card S - Fintype.card S * c := by
      rw [←hsum,Nat.sub_mul,one_mul]
      have := Nat.mul_le_mul_right c (show 1 ≤ Fintype.card S from hpos)
      rw [one_mul] at this
      omega
    rw [he]
    exact Nat.dvd_sub (dvd_mul_left _ _) (dvd_mul_right _ _)
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact (Nat.le_of_dvd (Nat.sub_pos_of_lt hsmall) hd).trans (Nat.sub_le _ _)

theorem degree_ge_sixteen_of_conjugate_subgroup [Finite S] [Finite α]
    [FaithfulSMul G α] (i : S →* G) (hi : Function.Injective i)
    (hS : Nat.card S=16)
    (hconj : ∀ x y : S, x≠1 → y≠1 → ∃ g : G, g*i x*g⁻¹=i y) :
    16≤Nat.card α := by
  classical
  have hnt : Nontrivial S := Finite.one_lt_card_iff_nontrivial.mp (by rw [hS]; decide)
  letI : Nontrivial S := hnt
  rw [← hS]
  exact degree_ge_of_conjugate_subgroup i hi hconj

end

#print axioms degree_ge_of_conjugate_subgroup
#print axioms degree_ge_sixteen_of_conjugate_subgroup
end HS.AlmostSimple
