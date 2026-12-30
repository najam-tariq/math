module

public import Witness.AlternatingCycleArithmetic

@[expose] public section

namespace HS.AlmostSimple

open Equiv Equiv.Perm Subgroup

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem centralizer_compare [Nontrivial α] (a : alternatingGroup α) :
    let Z := centralizer ({(a : Perm α)} : Set (Perm α))
    let C := centralizer ({a} : Set (alternatingGroup α))
    Nat.card C ≤ Nat.card Z ∧ Nat.card Z ≤ 2 * Nat.card C := by
  dsimp only
  let N := alternatingGroup α
  let Z := centralizer ({(a : Perm α)} : Set (Perm α))
  let C := centralizer ({a} : Set N)
  have hc : C = Z.subgroupOf N := by
    ext g
    simp only [C, Z, mem_subgroupOf, mem_centralizer_singleton_iff]
    exact ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  have hcard : Nat.card C = Nat.card (N.subgroupOf Z) := by
    calc
      _ = Nat.card ((Z.subgroupOf N).map N.subtype) := by
        rw [hc, card_map_of_injective N.subtype_injective]
      _ = Nat.card ((N.subgroupOf Z).map Z.subtype) := by
        rw [subgroupOf_map_subtype, subgroupOf_map_subtype, inf_comm]
      _ = _ := card_map_of_injective Z.subtype_injective
  have hidx : (N.subgroupOf Z).index ∣ 2 := by
    change N.relIndex Z ∣ 2
    rw [← alternatingGroup.index_eq_two (α := α)]
    exact relIndex_dvd_index_of_normal N Z
  have hle : (N.subgroupOf Z).index ≤ 2 := Nat.le_of_dvd (by decide) hidx
  have hpos : 0 < (N.subgroupOf Z).index :=
    Nat.pos_of_ne_zero (N.subgroupOf Z).index_ne_zero_of_finite
  have he : Nat.card Z = Nat.card C * (N.subgroupOf Z).index := by
    rw [hcard, card_mul_index]
  constructor
  · change Nat.card C ≤ Nat.card Z
    rw [he]
    calc
      _ = Nat.card C * 1 := (mul_one _).symm
      _ ≤ _ := Nat.mul_le_mul_left _ hpos
  · change Nat.card Z ≤ 2 * Nat.card C
    rw [he, mul_comm 2]
    exact Nat.mul_le_mul_left _ hle

private theorem centralizer_replicate_three {a : Perm α} {r : ℕ} (hr : 0 < r)
    (h : a.cycleType = Multiset.replicate r 3) :
    Nat.card (centralizer ({a} : Set (Perm α))) =
      (Fintype.card α - 3*r).factorial * 3^r * r.factorial := by
  rw [nat_card_centralizer, h, Multiset.sum_replicate, Multiset.prod_replicate,
    Multiset.toFinset_replicate, if_neg hr.ne', Finset.prod_singleton,
    Multiset.count_replicate_self, nsmul_eq_mul, Nat.cast_id, mul_comm r 3]

private theorem centralizer_card_aut {G : Type*} [Group G] (e : MulAut G) (x : G) :
    Nat.card (centralizer ({e x} : Set G)) = Nat.card (centralizer ({x} : Set G)) := by
  apply Nat.card_congr
  exact {
    toFun := fun y => ⟨e.symm y.1, mem_centralizer_singleton_iff.mpr (by
      apply e.injective
      rw [map_mul, map_mul, MulEquiv.apply_symm_apply]
      exact mem_centralizer_singleton_iff.mp y.2)⟩
    invFun := fun y => ⟨e y.1, mem_centralizer_singleton_iff.mpr (by
      exact (mem_centralizer_singleton_iff.mp y.2).map e)⟩
    left_inv := fun y => Subtype.ext (e.apply_symm_apply y.1)
    right_inv := fun y => Subtype.ext (e.symm_apply_apply y.1)
  }

/-- In degrees at least seven the centralizer distinguishes a
single three-cycle from all other elements of order three.
The comparison uses the full symmetric centralizer as an upper
bound, so it does not assume a conjugacy class remains unsplit in
the alternating group. -/
theorem alternating_automorphism_preserves_three_cycles (hn : 7 ≤ Fintype.card α)
    (e : MulAut (alternatingGroup α)) (a : alternatingGroup α)
    (ha : IsThreeCycle (a : Perm α)) : IsThreeCycle (e a : Perm α) := by
  haveI : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have horder : orderOf (e a : Perm α) = 3 := by
    calc
      _ = orderOf (e a) := orderOf_injective (alternatingGroup α).subtype Subtype.coe_injective _
      _ = orderOf a := orderOf_injective e.toMonoidHom e.injective _
      _ = orderOf (a : Perm α) :=
        (orderOf_injective (alternatingGroup α).subtype Subtype.coe_injective a).symm
      _ = 3 := by rw [← lcm_cycleType, ha, Multiset.lcm_singleton]; decide
  obtain ⟨k,hk⟩ := cycleType_prime_order (horder.symm ▸ Nat.prime_three)
  rw [horder] at hk
  by_cases h₀ : k = 0
  · simpa [IsThreeCycle, h₀] using hk
  have hs : 3*(k+1) ≤ Fintype.card α := by
    have hh := (e a : Perm α).sum_cycleType
    rw [hk, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id, mul_comm (k+1) 3] at hh
    exact hh.trans_le (e a : Perm α).support.card_le_univ
  have h₂ : 2 ≤ k+1 := by omega
  have h₁ : (a : Perm α).cycleType = Multiset.replicate 1 3 := by simpa [IsThreeCycle] using ha
  have hf := centralizer_replicate_three (by decide : 0 < (1:ℕ)) h₁
  have hfe := centralizer_replicate_three (Nat.succ_pos k) hk
  have hineq := alternating_three_cycle_centralizer_inequality hn h₂ hs
  have hlt :
      2 * Nat.card (centralizer ({(e a : Perm α)} : Set (Perm α))) <
      Nat.card (centralizer ({(a : Perm α)} : Set (Perm α))) := by
    rw [hfe, hf]
    simpa [Nat.factorial_one, mul_comm] using hineq
  have hc := (centralizer_compare a).2
  have hb := (centralizer_compare (e a)).1
  have he := centralizer_card_aut e a
  rw [he] at hb
  omega

#print axioms alternating_automorphism_preserves_three_cycles

end HS.AlmostSimple
