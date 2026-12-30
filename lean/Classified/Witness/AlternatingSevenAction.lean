module

public import Witness.AlternatingGeneralOuter
public import Witness.SimpleCosetIndex
public import Mathlib.GroupTheory.GroupAction.Jordan
public import Mathlib.GroupTheory.GroupAction.SubMulAction.Combination

@[expose] public section

namespace HS.AlmostSimple

open Equiv Equiv.Perm MulAction
open scoped Pointwise

abbrev A7 := alternatingGroup (Fin 7)

theorem alternatingSeven_order : Nat.card A7 = 2520 := by
  rw [nat_card_alternatingGroup, Nat.card_fin]
  decide

theorem alternatingSeven_proper_index_ge (H : Subgroup A7) (hH : H ≠ ⊤) :
    7 ≤ H.index := by
  letI : IsSimpleGroup A7 := HS.AlternatingFactors.alternating_simple (by decide)
  have h := card_le_index_factorial_of_simple H hH
  rw [alternatingSeven_order] at h
  by_contra! he
  have hle := Nat.factorial_le (show H.index ≤ 6 by omega)
  norm_num at hle
  omega

/-- In degree at most eight, a subgroup of order nine has a three-cycle.
Take a size-three orbit of the 3-group. The kernel of the action on
that orbit has a nonidentity element of order three, which fixes
the whole orbit and hence has only one nontrivial cycle. -/
theorem contains_three_cycle_of_nine_dvd_of_small_degree {X : Type*}
    [Fintype X] [DecidableEq X] (hX : Nat.card X ≤ 8)
    (H : Subgroup (alternatingGroup X)) (h9 : 9 ∣ Nat.card H) :
    ∃ g : H, (((g : alternatingGroup X) : Perm X)).IsThreeCycle := by
  classical
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨P,hP⟩ := Sylow.exists_subgroup_card_pow_prime (G := H) 3 (n := 2) h9
  have hP₉ : Nat.card P = 9 := hP
  have hpg : IsPGroup 3 P := IsPGroup.of_card hP
  letI : Nontrivial P := Finite.one_lt_card_iff_nontrivial.mp (by rw [hP₉]; decide)
  let φ : P →* Perm X := (alternatingGroup X).subtype.comp (H.subtype.comp P.subtype)
  have hφ : Function.Injective φ :=
    Subtype.coe_injective.comp (Subtype.coe_injective.comp Subtype.coe_injective)
  obtain ⟨g,hg⟩ := exists_ne (1 : P)
  have hmove : ∃ a : X, φ g a ≠ a := by
    by_contra! hall
    apply hg
    apply hφ
    rw [map_one]
    exact Equiv.ext hall
  obtain ⟨a,ha⟩ := hmove
  let O := orbit P a
  have hga : φ g a ∈ O := mem_orbit_iff.mpr ⟨g,rfl⟩
  haveI : Nontrivial O := ⟨⟨⟨φ g a,hga⟩,⟨a,mem_orbit_self a⟩,
    fun h => ha (congrArg Subtype.val h)⟩⟩
  have hOlo : 1 < Nat.card O := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  have hOhi : Nat.card O ≤ 8 :=
    (Nat.card_le_card_of_injective (fun t : O => t.1) Subtype.coe_injective).trans hX
  obtain ⟨n,hn⟩ := hpg.card_orbit a
  change Nat.card O = 3^n at hn
  have hn' : n = 1 := by
    rcases n with _ | _ | n
    · exact (hOlo.ne' (hn.trans (Nat.pow_zero 3))).elim
    · rfl
    · have hh : 9 ≤ 3^(n+2) :=
        Nat.pow_le_pow_right (by decide : 0 < (3 : ℕ)) (show 2 ≤ n + 2 by omega)
      change Nat.card O = 3^(n+2) at hn
      rw [← hn] at hh
      exact (Nat.not_le_of_lt (by decide : 8 < 9) (hh.trans hOhi)).elim
  have hO : Nat.card O = 3 := by simpa [hn'] using hn
  let ρ := MulAction.toPermHom P O
  let K := ρ.ker
  have hRange₁ : Nat.card ρ.range ∣ 9 := hP₉ ▸ Subgroup.card_range_dvd ρ
  have hRange₂ : Nat.card ρ.range ∣ 6 := by
    have h := ρ.range.card_subgroup_dvd_card
    have hPerm : Nat.card (Perm O) = 6 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, ← Nat.card_eq_fintype_card, hO]
      rfl
    rwa [hPerm] at h
  have hRange : Nat.card ρ.range ∣ 3 := by
    exact Nat.dvd_gcd hRange₁ hRange₂
  have hMul : Nat.card K * Nat.card ρ.range = 9 := by
    change Nat.card ρ.ker * Nat.card ρ.range = 9
    rw [← Subgroup.index_ker, Subgroup.card_mul_index, hP₉]
  have hK : 3 ∣ Nat.card K := by
    rcases (Nat.dvd_prime Nat.prime_three).mp hRange with h | h
    · rw [h,mul_one] at hMul
      rw [hMul]; decide
    · rw [h] at hMul
      have he : Nat.card K = 3 := by omega
      rw [he]
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' (G := K) 3 hK
  let z : Perm X := φ (u:P)
  have hz₀ : orderOf z = 3 :=
    (orderOf_injective (φ.comp K.subtype) (hφ.comp K.subtype_injective) u).trans hu
  have hzFix (x : X) (hx : x ∈ O) : z x = x := by
    have he : ρ (u:P) = 1 := u.2
    have hh := congrArg (fun f : Perm O => (f ⟨x,hx⟩).1) he
    exact hh
  have hzDis : Disjoint (↑z.support : Set X) O := Set.disjoint_left.mpr
    (fun x hx hy => (Perm.mem_support.mp hx) (hzFix x hy))
  have hsum := Set.ncard_union_eq hzDis (Set.toFinite _) (Set.toFinite _)
  have hbound := Set.ncard_le_card ((↑z.support : Set X) ∪ O)
  rw [hsum, Set.ncard_coe_finset] at hbound
  change z.support.card + Nat.card O ≤ Nat.card X at hbound
  rw [hO] at hbound
  obtain ⟨m,hm⟩ := Perm.cycleType_prime_order (hz₀.symm ▸ Nat.prime_three)
  rw [hz₀] at hm
  have hsize := z.sum_cycleType
  rw [hm, Multiset.sum_replicate, nsmul_eq_mul, Nat.cast_id] at hsize
  have hm₀ : m = 0 := by omega
  exact ⟨((u:P):H), by change z.IsThreeCycle; simpa [Perm.IsThreeCycle, hm₀] using hm⟩

theorem a7_contains_three_cycle_of_nine_dvd (H : Subgroup A7) (h9 : 9 ∣ Nat.card H) :
    ∃ g : H, (((g : A7) : Perm (Fin 7))).IsThreeCycle :=
  contains_three_cycle_of_nine_dvd_of_small_degree (by rw [Nat.card_fin]; decide) H h9

theorem a7_transitive_proper_not_nine_dvd (H : Subgroup A7) (hH : H ≠ ⊤)
    [IsPretransitive H (Fin 7)] : ¬ 9 ∣ Nat.card H := by
  intro h9
  obtain ⟨g,hg⟩ := a7_contains_three_cycle_of_nine_dvd H h9
  let K := H.map A7.subtype
  letI : IsPretransitive K (Fin 7) := by
    constructor
    intro a b
    obtain ⟨x,hx⟩ := exists_smul_eq H a b
    exact ⟨(A7.subtype.subgroupMap H) x,hx⟩
  have hprim : IsPreprimitive K (Fin 7) := IsPreprimitive.of_prime_card (by rw [Nat.card_fin]; decide)
  have hA := Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hprim hg ⟨g.1,g.2,rfl⟩
  have he : K = A7 := le_antisymm (Subgroup.map_subtype_le H) hA
  apply hH
  apply (Subgroup.map_injective A7.subtype_injective)
  rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  exact he

#print axioms a7_transitive_proper_not_nine_dvd

end HS.AlmostSimple
