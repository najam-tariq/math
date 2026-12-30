module

public import CFSG.LocalAnalysis.ComponentClassification.OuterAutomorphisms
public import CFSG.Blueprint.NativeSporadic
import CFSG.RankThree.PartOne.SPOR.OuterSimple
import CFSG.RankThree.PartTwo.Sec4.Item47Native
import CFSG.RankThree.PartTwo.Sec4.Item47Kinds
import CFSG.RankThree.PartTwo.Sec4.Item47CoreOut
import CFSG.LocalAnalysis.QuasithinUnique.Constrained.Setup.X1J4OutFinal
import CFSG.Sporadic.Schreier.J4SOuter
import CFSG.Sporadic.ONOddCore.OuterOrder
import CFSG.RankThree.PartOne.KP.Co3Aut
import CFSG.Sporadic.FischerOddCore.Fi23Aut
import CFSG.Sporadic.Schreier.Fi24Schreier
import CFSG.Sporadic.SuzOddCore.Outer
import CFSG.LocalAnalysis.ComponentClassification.CatalogueOuterTwoPartSporadicCases

public section
namespace HS.Classified
open CFSG CFSG.Blueprint CFSG.ComponentClassification.OuterAutomorphisms
open CFSG.RankThree.PartTwo.Sec4
open TauCeti
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem only23 {n : ℕ} (ho : Odd n) (h3 : ¬ 3 ∣ n)
    (h : ∀ p : ℕ, p.Prime → p ∣ n → p = 2 ∨ p = 3) : n = 1 := by
  by_contra hn
  obtain ⟨p,hp,hd⟩ := Nat.exists_prime_and_dvd hn
  rcases h p hp hd with rfl|rfl
  · obtain ⟨k,hk⟩ := ho
    omega
  · exact h3 hd

set_option maxHeartbeats 110000 in
theorem j4_odd : Odd (Nat.card (Outer (NativeSporadic.Carrier .J4))) :=
  CFSG.QuasithinUnique.Setup.X1.j4OuterOdd

set_option maxHeartbeats 110000 in
theorem j4_d3 : ¬ 3 ∣ Nat.card (Outer (NativeSporadic.Carrier .J4)) :=
  inputs47Core_outJ4

set_option maxHeartbeats 110000 in
theorem j4_primes :
    ∀ p : ℕ, p.Prime → p ∣ Nat.card (Outer (NativeSporadic.Carrier .J4)) → p = 2 ∨ p = 3 :=
  by
    have hJ4 : Nonempty (NativeSporadic.Carrier .J4 ≃* NativeSporadic.J4) := ⟨MulEquiv.refl _⟩
    obtain ⟨hh,_⟩ := Sporadic.J4Schreier.R3E_J4_outer_automorphism_group_no_large_primes hJ4
    exact hh

set_option maxHeartbeats 110000 in
theorem j4_trivial : Nat.card (Outer (NativeSporadic.Carrier .J4)) = 1 :=
  @only23 (Nat.card (Outer (NativeSporadic.Carrier .J4))) j4_odd j4_d3 j4_primes

theorem small_outer {s : SporadicName} [Finite (NativeSporadic.Carrier s)]
    (hs : s ≠ .ONan)
    (hbig : ¬ (s = .Co1 ∨ s = .Co2 ∨ s = .HN ∨ s = .Ly ∨ s = .Th ∨ s = .B ∨ s = .M)) :
    Nat.card (Outer (NativeSporadic.Carrier s)) ≤ 2 := by
  by_cases h : s = .M11 ∨ s = .M12 ∨ s = .M23 ∨ s = .J1 ∨ s = .J2 ∨ s = .J3 ∨
      s = .McL ∨ s = .HS ∨ s = .He ∨ s = .Ru
  · exact card_outer_carrier_le_two h
  by_cases hm : s = .M22 ∨ s = .M24
  · exact card_outer_le_two_of_card_mulAut_le (center_carrier_M22_M24 hm)
      (card_mulAut_carrier_le_two_mul hm)
  have rem : s = .J4 ∨ s = .Co3 ∨ s = .Fi22 ∨ s = .Fi23 ∨ s = .Fi24Prime ∨ s = .Suz := by
    cases s <;> simp_all
  rcases rem with rfl|rfl|rfl|rfl|rfl|rfl
  · exact j4_trivial.le.trans (by decide)
  · have h1 : Nat.card (Outer NativeSporadic.Co3) = 1 :=
      CFSG.RankThree.PartOne.CTUC_Co3_all_automorphisms_inner.{0}.2.2.2.1
    exact h1.le.trans (by decide)
  · exact ComponentClassification.CatalogueOuterTwoPart.card_outer_fi22.le
  · exact Sporadic.FischerOddCore.card_outer_fi23.le.trans (by decide)
  · exact Sporadic.Schreier.Fi24.card_outer_fi24prime.le
  · exact Sporadic.SuzOddCore.outer_carrier_suz.1.le

#print axioms j4_trivial
#print axioms small_outer
theorem generic_outer {S : Type} [Group S] [Finite S] [IsSimpleGroup S]
    (hn : ∃ a b : S, a * b ≠ b * a) (s : SporadicName)
    (e : S ≃* NativeSporadic.Carrier s) (hs : s ≠ .ONan) :
    Nat.card (Outer S) ≤ 2 := by
  by_cases h : s = .Co1 ∨ s = .Co2 ∨ s = .HN ∨ s = .Ly ∨ s = .Th ∨ s = .B ∨ s = .M
  · exact CFSG.RankThree.PartOne.SPOR.sporadicOuterOrderLeTwoSimple_holds s h S hn ⟨e⟩
  letI := Finite.of_injective _ e.symm.injective
  rw [Nat.card_congr (equivalence e).toEquiv]
  exact small_outer hs h

theorem on_outer {S : Type} [Group S] (e : S ≃* NativeSporadic.Carrier .ONan) :
    Nat.card (Outer S) ∣ 4 := by
  rw [Nat.card_congr (equivalence e).toEquiv]
  exact Sporadic.ONOddCore.r3e_on_outer_order_divides_four.1

#print axioms generic_outer
#print axioms on_outer


end HS.Classified
