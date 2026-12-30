module

public import Witness.AlternatingSevenNormalizer

@[expose] public section

namespace HS.AlmostSimple

open Equiv Equiv.Perm MulAction Subgroup

abbrev A8 := alternatingGroup (Fin 8)

theorem a8_primitive_proper_not_nine_dvd (H : Subgroup A8) (ht : H ≠ ⊤)
    [IsPreprimitive H (Fin 8)] : ¬ 9 ∣ Nat.card H := by
  intro h9
  obtain ⟨g,hg⟩ := contains_three_cycle_of_nine_dvd_of_small_degree
    (by rw [Nat.card_fin]) H h9
  let K := H.map A8.subtype
  let f : H →* K := A8.subtype.subgroupMap H
  let fX : Fin 8 →ₑ[f] Fin 8 := ⟨id,fun _ _ => rfl⟩
  have hprim : IsPreprimitive K (Fin 8) :=
    IsPreprimitive.of_surjective (f := fX) Function.surjective_id
  have hA : A8 ≤ K :=
    Perm.alternatingGroup_le_of_isPreprimitive_of_isThreeCycle_mem hprim hg ⟨g.1,g.2,rfl⟩
  apply ht
  apply Subgroup.map_injective A8.subtype_injective
  rw [← MonoidHom.range_eq_map, Subgroup.range_subtype]
  exact le_antisymm (Subgroup.map_subtype_le H) hA

private theorem sylow_count_160 (m : ℕ) (hm : m ∣ 160) (hmod : m ≡ 1 [MOD 7]) :
    m = 1 ∨ m = 8 := by
  have hsmall : ∀ m : Fin 161, (m:ℕ) ∣ 160 → (m:ℕ) ≡ 1 [MOD 7] →
      (m:ℕ) = 1 ∨ (m:ℕ) = 8 := by decide +kernel
  exact hsmall ⟨m,Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hm)⟩ hm hmod

/-- Order 1120 would require a normalizer of at least 140 elements
for an order-seven Sylow subgroup, but the actual normalizer has at most 49. -/
theorem a8_no_subgroup_order_1120 (H : Subgroup A8) (hH : Nat.card H = 1120) : False := by
  letI : Fact (Nat.Prime 7) := ⟨Nat.prime_seven⟩
  let P : Sylow 7 H := default
  let S : Subgroup H := P
  have hP : Nat.card P = 7 := by
    rw [P.card_eq_multiplicity,hH]
    decide +kernel
  have hidx : S.index = 160 := by
    have hh := S.index_mul_card
    change Nat.card S = 7 at hP
    rw [hP,hH] at hh
    omega
  have hd : Nat.card (Sylow 7 H) ∣ 160 := hidx ▸ P.card_dvd_index
  have hcases := sylow_count_160 _ hd (card_sylow_modEq_one 7 H)
  let N := normalizer (S : Set H)
  have hni : N.index = 1 ∨ N.index = 8 := P.card_eq_index_normalizer ▸ hcases
  let ψ : H →* Perm (Fin 8) := A8.subtype.comp H.subtype
  have hψ : Function.Injective ψ := Subtype.coe_injective.comp Subtype.coe_injective
  obtain ⟨u,hu⟩ := exists_prime_orderOf_dvd_card' (G := P) 7 (by rw [hP])
  let f := ψ (u : H)
  have hf : orderOf f = 7 := (orderOf_injective ψ hψ _).trans
    ((orderOf_injective S.subtype S.subtype_injective u).trans hu)
  have hzp : zpowers f = S.map ψ := by
    have htop : zpowers u = ⊤ := zpowers_eq_top_of_prime_card hP (by
      intro he
      rw [he, orderOf_one] at hu
      omega)
    change zpowers (ψ (S.subtype u)) = _
    rw [← MonoidHom.map_zpowers ψ, ← MonoidHom.map_zpowers S.subtype, htop,
      ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  have hle : N.map ψ ≤ normalizer (zpowers f : Set (Perm (Fin 8))) := by
    rw [hzp]
    exact Subgroup.le_normalizer_map ψ
  have hcap : Nat.card N ≤ 49 := calc
    _ = Nat.card (N.map ψ) := (Subgroup.card_map_of_injective hψ).symm
    _ ≤ _ := Nat.le_of_dvd Nat.card_pos (Subgroup.card_dvd_of_le hle)
    _ ≤ 49 := seven_cycle_normalizer_card_le_of_small_degree (by rw [Nat.card_fin]) f hf
  have hsize := N.index_mul_card
  rw [hH] at hsize
  rcases hni with h | h <;> rw [h] at hsize <;> omega

#print axioms a8_primitive_proper_not_nine_dvd
#print axioms a8_no_subgroup_order_1120

end HS.AlmostSimple
