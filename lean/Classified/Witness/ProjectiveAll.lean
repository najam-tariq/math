module

public import Witness.ProjectiveCoverage
public import Witness.ProjectiveTransport
public import Witness.ProjectiveThreeThreeOuter
public import Witness.ProjectiveThreeFourOuter
public import Witness.ProjectiveRankTwoComplete

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise commutatorElement
namespace HS.AlmostSimple.FieldGeometry

open FieldRankOne
variable {K : Type} [Field K] {n : ℕ}

variable [Finite K] {G : Type} [Group G] [Finite G]

private theorem finish_small {p f : ℕ} [Fact p.Prime] [CharP K p]
    (N : Subgroup G) [N.Normal] (e : N ≃* PSL(n,K)) (hn : 3≤n)
    (hC : ∀ g : G, (∀ a : N, Commute g (a:G)) → g=1)
    (hq : Nat.card K=p^f) (hf : 0<f) (h : Covered n (Nat.card K) f) :
    CosetIndexRepetition G := by
  rcases h with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|h|h
  · exact pslThreeThree_almostSimple_extension N
      (e.trans (sameField _ (h.trans (Nat.card_zmod 3).symm))) hC
  · exact PSL34.pslThreeFour_almostSimple_extension N
      (e.trans (sameField _ (h.trans fourField_card.symm))) hC
  · exact TernaryRankOne.PSL43Pair.pslFourThree_almostSimple_extension N
      (e.trans (sameField _ (h.trans (Nat.card_zmod 3).symm))) hC
  · exact small_socle N e hC h
  · obtain ⟨r,hr,hkey⟩ := List.mem_map.mp h
    exact r.apply (residualRows_valid r hr) N e hn hq hf hkey hC

/-- Index repetition for all finite groups with a self-centralizing
normal projective special linear subgroup in dimension at least three. -/
theorem higher_projective_socle (N : Subgroup G) [N.Normal] (e : N ≃* PSL(n,K)) (hn : 3≤n)
    (hC : ∀ g : G, (∀ a : N, Commute g (a:G)) → g=1) : CosetIndexRepetition G := by
  have hfield : 1<Nat.card K := Finite.one_lt_card_iff_nontrivial.mpr inferInstance
  by_cases h2 : Nat.card K=2
  · exact BinaryMass.binary_all N hn (e.trans (sameField _ (h2.trans (Nat.card_zmod 2).symm))) hC
  have h3 : 3≤Nat.card K := by omega
  rcases le_or_gt (2^99) (Nat.card K^(n-1)) with hs|hs
  · exact large_socle N e hn h3 hs hC
  letI := Fintype.ofFinite K
  obtain ⟨p,hc,d,hp,hq⟩ := FiniteField.card' K
  letI : Fact p.Prime := ⟨hp⟩
  letI : CharP K p := hc
  rw [←Nat.card_eq_fintype_card] at hq
  rcases le_or_gt (floorQ n) (Nat.card K) with h|h
  · exact above_cut N e hn hq d.pos h3 hC hs h
  by_cases hprime : n=3 ∧ (d:ℕ)=1 ∧ 780≤Nat.card K
  · obtain ⟨rfl,hd,hb⟩ := hprime
    rw [hd] at hq
    exact above_prime_cut N e hq hb hC
  exact finish_small N e hn hC hq d.pos
    (below_cut hn hp hq d.pos h h3 (by intro h1 h2; exact lt_of_not_ge fun h3 => hprime ⟨h1,h2,h3⟩))

/-- The entire projective linear family with the simple parameters:
dimension ≥ 3, or dimension two over a field with more than three elements. -/
theorem all_projective_socle (N : Subgroup G) [N.Normal] (e : N ≃* PSL(n,K))
    (hn : 3≤n ∨ (n=2 ∧ 3<Nat.card K))
    (hC : ∀ g : G, (∀ a : N, Commute g (a:G)) → g=1) : CosetIndexRepetition G := by
  rcases hn with h|⟨rfl,h⟩
  · exact higher_projective_socle N e h hC
  · exact RankTwo.pslTwo_all_finite_field_extension h N e hC

#print axioms higher_projective_socle
#print axioms all_projective_socle

end HS.AlmostSimple.FieldGeometry
