module

public import Witness.ProjectiveSmallNonprime
public import Witness.ProjectiveFive

set_option backward.privateInPublic true

@[expose] public section

open scoped MatrixGroups

namespace HS.AlmostSimple.RankTwo

/-- The finite prime-field gap between the original small cases and
the uniform sieve beginning at 223. -/
private def intermediatePrimeRows : List ProjectivePowerRow := [
  ⟨67,1,67,[(2,2),(3,1),(11,1),(17,1),(67,1)]⟩,
  ⟨71,1,71,[(2,3),(3,2),(5,1),(7,1),(71,1)]⟩,
  ⟨73,1,73,[(2,3),(3,2),(37,1),(73,1)]⟩,
  ⟨79,1,79,[(2,4),(3,1),(5,1),(13,1),(79,1)]⟩,
  ⟨83,1,83,[(2,2),(3,1),(7,1),(41,1),(83,1)]⟩,
  ⟨89,1,89,[(2,3),(3,2),(5,1),(11,1),(89,1)]⟩,
  ⟨97,1,97,[(2,5),(3,1),(7,2),(97,1)]⟩,
  ⟨101,1,101,[(2,2),(3,1),(5,2),(17,1),(101,1)]⟩,
  ⟨103,1,103,[(2,3),(3,1),(13,1),(17,1),(103,1)]⟩,
  ⟨107,1,107,[(2,2),(3,3),(53,1),(107,1)]⟩,
  ⟨109,1,109,[(2,2),(3,3),(5,1),(11,1),(109,1)]⟩,
  ⟨113,1,113,[(2,4),(3,1),(7,1),(19,1),(113,1)]⟩,
  ⟨127,1,127,[(2,7),(3,2),(7,1),(127,1)]⟩,
  ⟨131,1,131,[(2,2),(3,1),(5,1),(11,1),(13,1),(131,1)]⟩,
  ⟨137,1,137,[(2,3),(3,1),(17,1),(23,1),(137,1)]⟩,
  ⟨139,1,139,[(2,2),(3,1),(5,1),(7,1),(23,1),(139,1)]⟩,
  ⟨149,1,149,[(2,2),(3,1),(5,2),(37,1),(149,1)]⟩,
  ⟨151,1,151,[(2,3),(3,1),(5,2),(19,1),(151,1)]⟩,
  ⟨157,1,157,[(2,2),(3,1),(13,1),(79,1),(157,1)]⟩,
  ⟨163,1,163,[(2,2),(3,4),(41,1),(163,1)]⟩,
  ⟨167,1,167,[(2,3),(3,1),(7,1),(83,1),(167,1)]⟩,
  ⟨173,1,173,[(2,2),(3,1),(29,1),(43,1),(173,1)]⟩,
  ⟨179,1,179,[(2,2),(3,2),(5,1),(89,1),(179,1)]⟩,
  ⟨181,1,181,[(2,2),(3,2),(5,1),(7,1),(13,1),(181,1)]⟩,
  ⟨191,1,191,[(2,6),(3,1),(5,1),(19,1),(191,1)]⟩,
  ⟨193,1,193,[(2,6),(3,1),(97,1),(193,1)]⟩,
  ⟨197,1,197,[(2,2),(3,2),(7,2),(11,1),(197,1)]⟩,
  ⟨199,1,199,[(2,3),(3,2),(5,2),(11,1),(199,1)]⟩,
  ⟨211,1,211,[(2,2),(3,1),(5,1),(7,1),(53,1),(211,1)]⟩
]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem intermediatePrimeRows_checked :
    ∀ r ∈ intermediatePrimeRows, r.Check := by
  decide +kernel

set_option maxRecDepth 16000 in
set_option maxHeartbeats 12000000 in
private theorem intermediatePrimeRows_cover :
    ∀ p : Fin 223, 64 ≤ (p:ℕ) → Nat.Prime p →
      ∃ r ∈ intermediatePrimeRows, r.prime = (p:ℕ) ∧ r.exponent = 1 := by
  decide +kernel

private theorem pslPrime_intermediate_extension {p : ℕ} [Fact p.Prime]
    (hp : 64 ≤ p) (hp' : p < 223)
    {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] (e : N ≃* PSL(2,ZMod p))
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g = 1) : CosetIndexRepetition G := by
  obtain ⟨r,hr,hp,hf⟩ := intermediatePrimeRows_cover ⟨p,hp'⟩ hp Fact.out
  letI : CharP (ZMod p) r.prime := hp.symm ▸ (inferInstance : CharP (ZMod p) p)
  have hK : Nat.card (ZMod p) = r.fieldOrder := by
    rw [ProjectivePowerRow.fieldOrder,hp,hf,pow_one,Nat.card_zmod]
  exact r.extension_of_checked (intermediatePrimeRows_checked r hr) hK N e hC

private theorem prime_eq_five_or_ge_seven {p : ℕ} (hp : p.Prime) (hp' : 3 < p) :
    p = 5 ∨ 7 ≤ p := by
  by_cases h : p ≤ 6
  · left
    interval_cases p <;> norm_num at *
  · exact .inr (by omega)

/-- Every almost simple group with the literal prime-field PSL₂ socle
satisfies the Herzog–Schönheim conclusion. -/
theorem pslPrime_all_extension {p : ℕ} [Fact p.Prime] (hp : 3 < p)
    {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] (e : N ≃* PSL(2,ZMod p))
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g = 1) : CosetIndexRepetition G := by
  rcases prime_eq_five_or_ge_seven Fact.out hp with h5 | h7
  · subst p
    exact pslTwoFive_extension_of_socle N e hC
  by_cases h : p < 64
  · exact pslPrime_small_extension h7 h N e hC
  by_cases h23 : p < 223
  · exact pslPrime_intermediate_extension (by omega) h23 N e hC
  · exact pslPrime_large_extension (by omega) N e hC

/-- Transport the result to any field of prime order, without fixing a
concrete field model in the theorem's socle. -/
theorem pslPrime_field_extension
    {K : Type} [Field K] [Finite K] {p : ℕ} [Fact p.Prime] [CharP K p]
    (hK : Nat.card K = p) (hp : 3 < p)
    {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] (e : N ≃* PSL(2,K))
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g = 1) : CosetIndexRepetition G := by
  letI : Algebra (ZMod p) K := ZMod.algebra K p
  letI : Fintype K := Fintype.ofFinite K
  have hcard : Fintype.card K = Fintype.card (ZMod p) := by
    rw [← Nat.card_eq_fintype_card,← Nat.card_eq_fintype_card,hK,Nat.card_zmod]
  let u := FiniteField.algEquivOfCardEq p hcard
  exact pslPrime_all_extension hp N (e.trans (projectiveTwoCongr u.toRingEquiv)) hC

/-- A uniform statement for prime fields of arbitrary size and for the
full finite field range below 4096, where the socle has size parameter
greater than three. -/
theorem pslTwo_extension_of_prime_or_small_field
    {K : Type} [Field K] [Finite K] {p f : ℕ} [Fact p.Prime] [CharP K p]
    (hPow : Nat.card K = p^f) (hSize : 3 < Nat.card K) (h : f = 1 ∨ Nat.card K < 4096)
    {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] (e : N ≃* PSL(2,K))
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g = 1) : CosetIndexRepetition G := by
  by_cases hf : f = 1
  · have hk : Nat.card K = p := by simpa [hf] using hPow
    exact pslPrime_field_extension hk (hk ▸ hSize) N e hC
  have h2 : 2 ≤ f := by
    by_contra! hlt
    have hz : f = 0 := by omega
    simp [hz] at hPow
    omega
  exact pslTwo_nonprime_extension_below4096 hPow h2 (h.resolve_left hf) N e hC

#print axioms pslPrime_all_extension
#print axioms pslPrime_field_extension
#print axioms pslTwo_extension_of_prime_or_small_field

end HS.AlmostSimple.RankTwo
