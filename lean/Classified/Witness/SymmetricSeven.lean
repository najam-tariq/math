module

public import Witness.AlternatingSevenNormalizer
public import Witness.AlternatingSevenOrbits
public import Witness.AlternatingSocleReduction
public import Witness.QuotientsTwentyFour

@[expose] public section

namespace HS.AlmostSimple

open Equiv MulAction
open scoped BigOperators

def a7AllowedOrders : Finset ℕ :=
  a7IntransitiveOrders ∪
    (2520:ℕ).divisors.filter (fun h => h ≤ 360 ∧ 7 ∣ h ∧ ¬ 9 ∣ h ∧ h ≠ 70 ∧ h ≠ 140)

def s7AllowedExceptIndexTwo : Finset ℕ :=
  a7AllowedOrders ∪ a7AllowedOrders.image (2 * ·)

set_option maxRecDepth 8192 in
theorem a7_allowed_orders_sum : a7AllowedOrders.sum id = 2220 := by decide +kernel

set_option maxRecDepth 8192 in
theorem s7_allowed_orders_sum : s7AllowedExceptIndexTwo.sum id = 4966 := by decide +kernel

/-- The order list deliberately overcounts; the transitive exclusions
needed are divisibility by nine and the orders 70 and 140. -/
theorem a7_order_cover (H : Subgroup A7) (hH : H ≠ ⊤) :
    Nat.card H ∈ a7AllowedOrders := by
  by_cases ht : IsPretransitive H (Fin 7)
  · letI := ht
    have h₁ := alternatingSeven_proper_index_ge H hH
    have hh := H.card_mul_index
    rw [alternatingSeven_order] at hh
    have hle : Nat.card H ≤ 360 := by
      have h := Nat.mul_le_mul_left (Nat.card H) h₁
      omega
    have hd := H.card_subgroup_dvd_card
    rw [alternatingSeven_order] at hd
    have h7 : 7 ∣ Nat.card H := by
      have he := (stabilizer H (0 : Fin 7)).index_mul_card
      rw [index_stabilizer_of_transitive, Nat.card_fin] at he
      exact ⟨_,he.symm⟩
    exact Finset.mem_union_right _ (Finset.mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨hd,by decide⟩, hle, h7,
        a7_transitive_proper_not_nine_dvd H hH,
        fun h => a7_no_subgroup_orders_70_140 H (Or.inl h),
        fun h => a7_no_subgroup_orders_70_140 H (Or.inr h)⟩)
  · exact Finset.mem_union_left _ (a7_intransitive_order H ht)

theorem symmetricSeven_order : Nat.card (Perm (Fin 7)) = 5040 := by
  rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
  decide

theorem s7_order_cover_except_index_two (H : Subgroup (Perm (Fin 7))) (hH : H ≠ ⊤)
    (htwo : H.index ≠ 2) : Nat.card H ∈ s7AllowedExceptIndexTwo := by
  let D := H.subgroupOf A7
  let E := A7.subgroupOf H
  have hn : D ≠ ⊤ := by
    intro h
    have hh : A7 ≤ H := by
      intro a ha
      have he : (⟨a,ha⟩ : A7) ∈ D := h.symm ▸ Subgroup.mem_top _
      exact he
    have hdiv := Subgroup.index_dvd_of_le hh
    have htwo' : A7.index = 2 := alternatingGroup.index_eq_two
    rw [htwo'] at hdiv
    rcases (Nat.dvd_prime Nat.prime_two).mp hdiv with h₁ | h₂
    · exact hH (Subgroup.index_eq_one.mp h₁)
    · exact htwo h₂
  have ha := a7_order_cover D hn
  have he : Nat.card E = Nat.card D := by
    calc
      _ = Nat.card (E.map H.subtype) :=
        (Subgroup.card_map_of_injective H.subtype_injective).symm
      _ = Nat.card (D.map A7.subtype) := by
        rw [show E = A7.subgroupOf H from rfl, show D = H.subgroupOf A7 from rfl,
          Subgroup.subgroupOf_map_subtype, Subgroup.subgroupOf_map_subtype, inf_comm]
      _ = _ := Subgroup.card_map_of_injective A7.subtype_injective
  have hind := E.card_mul_index
  rw [he] at hind
  have hdiv : E.index ∣ 2 := by
    change A7.relIndex H ∣ 2
    rw [← alternatingGroup.index_eq_two (α := Fin 7)]
    exact Subgroup.relIndex_dvd_index_of_normal A7 H
  rcases (Nat.dvd_prime Nat.prime_two).mp hdiv with h₁ | h₂
  · rw [h₁,mul_one] at hind
    exact Finset.mem_union_left _ (hind ▸ ha)
  · rw [h₂,mul_comm] at hind
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨Nat.card D,ha,hind⟩)

theorem alternatingSeven_cosetIndexRepetition : CosetIndexRepetition A7 := by
  classical
  intro n hn H g hp
  by_contra! h
  have hi : Function.Injective (fun i => (H i).index) :=
    fun i j he => by_contra fun hne => h i j hne he
  obtain ⟨s,hs,hm,hPick⟩ := proper_part_orders H g hp hn hi
  have hc : s ⊆ a7AllowedOrders := by
    intro k hk
    obtain ⟨i,hi⟩ := hPick k hk
    rw [← hi]
    apply a7_order_cover
    intro ht
    have hd := (Finset.mem_erase.mp (hs hk)).1
    rw [ht,Subgroup.card_top] at hi
    exact hd hi.symm
  have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := id) hc (fun _ _ _ => Nat.zero_le _)
  have hsmall : a7AllowedOrders.sum id < 2520 := by rw [a7_allowed_orders_sum]; decide
  rw [hm,alternatingSeven_order] at hle
  exact (Nat.not_lt_of_ge hle) hsmall

theorem symmetricSeven_cosetIndexRepetition : CosetIndexRepetition (Perm (Fin 7)) := by
  classical
  intro n hn H g hp
  cases n with
  | zero => omega
  | succ n =>
    by_contra! h
    have hI : Function.Injective (fun i => (H i).index) :=
      fun i j he => by_contra fun hne => h i j hne he
    obtain ⟨s,hs,hm,hPick⟩ := proper_part_orders H g hp hn hI
    by_cases htwo : ∃ i, (H i).index = 2
    · obtain ⟨i,hi⟩ := htwo
      have he : H i = A7 := Equiv.Perm.eq_alternatingGroup_of_index_eq_two hi
      have hr : CosetIndexRepetition (H i) := he.symm ▸ alternatingSeven_cosetIndexRepetition
      by_cases hₙ : 2 ≤ n
      · obtain ⟨j,k,hjk,heq⟩ := repetition_of_index_two_part H g hp hₙ i hi hr
        exact h j k hjk heq
      have hn₁ : n = 1 := by omega
      subst n
      have ht := sum_card_parts H g hp
      rw [Fin.sum_univ_two, symmetricSeven_order] at ht
      have h₀ := (H 0).index_mul_card
      have h₁ := (H 1).index_mul_card
      rw [symmetricSeven_order] at h₀ h₁
      have hcap : Nat.card (H i) = 2520 := by rw [he,alternatingSeven_order]
      fin_cases i
      · have hc : Nat.card (H 1) = 2520 := by
          change Nat.card (H 0) = 2520 at hcap
          omega
        change (H 0).index = 2 at hi
        rw [hc] at h₁
        exact h 0 1 (by decide) (by omega)
      · have hc : Nat.card (H 0) = 2520 := by
          change Nat.card (H 1) = 2520 at hcap
          omega
        change (H 1).index = 2 at hi
        rw [hc] at h₀
        exact h 0 1 (by decide) (by omega)
    · have hc : s ⊆ s7AllowedExceptIndexTwo := by
        intro k hk
        obtain ⟨i,hi⟩ := hPick k hk
        rw [← hi]
        apply s7_order_cover_except_index_two
        · intro ht
          have hd := (Finset.mem_erase.mp (hs hk)).1
          rw [ht,Subgroup.card_top] at hi
          exact hd hi.symm
        · exact fun he => htwo ⟨i,he⟩
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := id) hc (fun _ _ _ => Nat.zero_le _)
      have hsmall : s7AllowedExceptIndexTwo.sum id < 5040 := by rw [s7_allowed_orders_sum]; decide
      rw [hm,symmetricSeven_order] at hle
      exact (Nat.not_lt_of_ge hle) hsmall

theorem alternatingSeven_extension_of_socle {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (e : N ≃* A7)
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g=1) : CosetIndexRepetition G :=
  alternating_socle_repetition_from_two_cases (α := Fin 7) (by decide) N e hC
    alternatingSeven_cosetIndexRepetition symmetricSeven_cosetIndexRepetition

#print axioms alternatingSeven_cosetIndexRepetition
#print axioms symmetricSeven_cosetIndexRepetition
#print axioms alternatingSeven_extension_of_socle
#print axioms a7_allowed_orders_sum
#print axioms s7_allowed_orders_sum

end HS.AlmostSimple
