module

public import Witness.AlternatingLargeNonprimitive
public import Witness.AlternatingMiddleOrderSum
public import Witness.SymmetricSeven
public import Witness.SymmetricSix

@[expose] public section

namespace HS.AlmostSimple

open Equiv Equiv.Perm
open scoped BigOperators

theorem alternatingOrderEnvelope_large (n : ℕ) (hn : 63 ≤ n) :
    3*(alternatingOrderEnvelope n).sum id < n.factorial := by
  have hnp := alternating_large_nonprimitive_order_sum n hn
  have hp : 12*(alternatingPrimitiveOrderTail n).sum id ≤ finiteAlternatingOrder n :=
    alternating_large_primitive_order_sum n hn
  have henv := alternatingOrderEnvelope_sum_bound n
  have hsize : 2*finiteAlternatingOrder n = n.factorial :=
    Nat.mul_div_cancel' (Nat.dvd_factorial (by decide) (by omega : 2 ≤ n))
  omega

theorem alternating_and_symmetric_repetition_large {n : ℕ} (hn : 63 ≤ n) :
    CosetIndexRepetition (alternatingGroup (Fin n)) ∧ CosetIndexRepetition (Perm (Fin n)) :=
  alternating_and_symmetric_repetition_of_orderEnvelope (by omega) (alternatingOrderEnvelope_large n hn)

theorem alternating_and_symmetric_repetition_from_eight {n : ℕ} (hn : 8 ≤ n) :
    CosetIndexRepetition (alternatingGroup (Fin n)) ∧ CosetIndexRepetition (Perm (Fin n)) := by
  by_cases he : n ≤ 18
  · exact ⟨alternating_cosetIndexRepetition_eight_through_eighteen hn he,
      symmetric_cosetIndexRepetition_eight_through_eighteen hn he⟩
  by_cases hm : n ≤ 62
  · exact alternating_and_symmetric_repetition_middle (by omega) hm
  exact alternating_and_symmetric_repetition_large (by omega)

theorem symmetric_cosetIndexRepetition_all (n : ℕ) : CosetIndexRepetition (Perm (Fin n)) := by
  by_cases h₁ : n ≤ 6
  · exact smallSymmetric_cosetIndexRepetition n h₁
  by_cases h₂ : n = 7
  · subst n
    exact symmetricSeven_cosetIndexRepetition
  exact (alternating_and_symmetric_repetition_from_eight (by omega : 8 ≤ n)).2

theorem alternating_cosetIndexRepetition_all (n : ℕ) : CosetIndexRepetition (alternatingGroup (Fin n)) := by
  by_cases h₀ : n ≤ 4
  · apply cosetIndexRepetition_of_card_dvd_twentyfour
    have h := (alternatingGroup (Fin n)).card_subgroup_dvd_card
    rw [Nat.card_perm,Nat.card_fin] at h
    exact h.trans (Nat.factorial_dvd_factorial h₀)
  by_cases h₁ : n = 5
  · subst n
    letI : IsSimpleGroup A5 := HS.AlternatingFactors.alternating_simple (by decide)
    exact cosetIndexRepetition_of_simple_card_sixty _ alternatingFive_card
  by_cases h₂ : n = 6
  · subst n
    let T : Subgroup A6 := ⊤
    have hq : Nat.card (A6 ⧸ T) ∣ 4 := by
      change (⊤ : Subgroup A6).index ∣ 4
      rw [Subgroup.index_top]
      decide
    exact alternatingSix_extension_of_identification T Subgroup.topEquiv hq
  by_cases h₃ : n = 7
  · subst n
    exact alternatingSeven_cosetIndexRepetition
  exact (alternating_and_symmetric_repetition_from_eight (by omega : 8 ≤ n)).1

/-- The full alternating-socle branch of the almost-simple
manuscript, with no subgroup table or ambient group classification. -/
theorem alternating_extension_of_socle_all {G : Type} [Group G] [Finite G] {n : ℕ}
    (hn : 5 ≤ n) (N : Subgroup G) [N.Normal] (e : N ≃* alternatingGroup (Fin n))
    (hC : ∀ g : G, (∀ x : N, Commute g (x:G)) → g = 1) : CosetIndexRepetition G := by
  by_cases h₅ : n = 5
  · subst n
    exact alternatingFive_extension_of_socle N e hC
  by_cases h₆ : n = 6
  · subst n
    exact alternatingSix_extension_of_socle N e hC
  exact alternating_socle_repetition_from_two_cases
    (α := Fin n) (by rw [Fintype.card_fin]; omega) N e hC
    (alternating_cosetIndexRepetition_all n) (symmetric_cosetIndexRepetition_all n)

#print axioms alternatingOrderEnvelope_large
#print axioms symmetric_cosetIndexRepetition_all
#print axioms alternating_cosetIndexRepetition_all
#print axioms alternating_extension_of_socle_all

end HS.AlmostSimple
