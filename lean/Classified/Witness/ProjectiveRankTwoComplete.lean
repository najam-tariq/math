module

public import Witness.ProjectiveRankTwoTailData
public import Witness.ProjectiveRankTwoLargeField
public import Witness.ProjectivePrimeAll

set_option backward.privateInPublic true

@[expose] public section

open scoped MatrixGroups

namespace HS.AlmostSimple.RankTwo

private def oddTailThreshold (f : ℕ) : ℚ :=
  96*(2*((f+1:ℕ):ℚ)*quotientMassBound (2*f))^3

set_option maxHeartbeats 16000000 in
/-- The next characteristic above the tabulated cutoff already passes
the sharp cube test. Larger characteristics then pass by monotonicity. -/
private theorem oddTailNext_passes :
    ∀ f : Fin 50, 2 ≤ (f:ℕ) →
      oddTailThreshold f < (((rankTwoTailOddCap f+1)^(f:ℕ):ℕ):ℚ) := by
  decide +kernel

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 16000 in
private theorem oddTailRows_cover :
    ∀ f : Fin 50, 2 ≤ (f:ℕ) →
      ∀ p : Fin (rankTwoTailOddCap f+1), 3 ≤ (p:ℕ) → Nat.Prime p →
        4096 ≤ (p:ℕ)^(f:ℕ) →
        ∃ r ∈ checkedRankTwoTailRows, r.prime = (p:ℕ) ∧ r.exponent = (f:ℕ) := by
  decide +kernel

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 16000 in
private theorem twoTailRows_cover :
    ∀ f : Fin 50, 2 ≤ (f:ℕ) → 4096 ≤ 2^(f:ℕ) →
      ¬ (96*(rankTwoRationalCoefficient (2^(f:ℕ)) f)^3 < ((2^(f:ℕ):ℕ):ℚ)) →
        ∃ r ∈ checkedRankTwoTailRows, r.prime = 2 ∧ r.exponent = (f:ℕ) := by
  decide +kernel

private theorem odd_field_denominator {p f : ℕ} (hp : p.Prime) (h2 : p ≠ 2) :
    (2:ℕ).gcd (p^f-1) = 2 := by
  have hOdd := ((hp.eq_two_or_odd').resolve_left h2).pow (n:=f)
  obtain ⟨k,hk⟩ := hOdd
  apply Nat.gcd_eq_left_iff_dvd.mpr
  exact ⟨k,by omega⟩

/-- Every case not covered by a uniform theorem has a certified score row.
The finite search is cut off by proven inequalities, not by the length of
the row list. -/
theorem rankTwoTailCovered {p f : ℕ} (hp : p.Prime) (hf : 2 ≤ f) (hf' : f < 50)
    (hq : 4096 ≤ p^f)
    (hFail : ¬ (96*(rankTwoRationalCoefficient (p^f) f)^3 < ((p^f:ℕ):ℚ))) :
    ∃ r ∈ checkedRankTwoTailRows, r.prime = p ∧ r.exponent = f := by
  by_cases h2 : p = 2
  · subst p
    exact twoTailRows_cover ⟨f,hf'⟩ hf hq hFail
  have hEven := odd_field_denominator (f:=f) hp h2
  have hId : 96*(rankTwoRationalCoefficient (p^f) f)^3 = oddTailThreshold f := by
    simp [rankTwoRationalCoefficient,oddTailThreshold,hEven]
  rw [hId] at hFail
  have hCap : p ≤ rankTwoTailOddCap f := by
    by_contra! h
    have hPow := Nat.pow_le_pow_left (show rankTwoTailOddCap f+1 ≤ p by omega) f
    have hPowQ : (((rankTwoTailOddCap f+1)^f:ℕ):ℚ) ≤ ((p^f:ℕ):ℚ) := by
      exact_mod_cast hPow
    exact hFail ((oddTailNext_passes ⟨f,hf'⟩ hf).trans_le hPowQ)
  have hfit : p < rankTwoTailOddCap ((⟨f,hf'⟩ : Fin 50):ℕ)+1 := Nat.lt_succ_of_le hCap
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  exact oddTailRows_cover ⟨f,hf'⟩ hf ⟨p,hfit⟩ hp3 hp hq

/-- The full rank-two socle case at a specified characteristic and field
exponent. Small, prime, large, and residual cases together are exhaustive. -/
theorem pslTwo_all_extension_of_card_pow
    {K : Type} [Field K] [Finite K] {p f : ℕ} [Fact p.Prime] [CharP K p]
    (hK : Nat.card K = p^f) (hSize : 3 < Nat.card K)
    {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] (e : N ≃* PSL(2,K))
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g = 1) : CosetIndexRepetition G := by
  by_cases hPrim : f = 1
  · have hk : Nat.card K = p := by simpa [hPrim] using hK
    exact pslPrime_field_extension hk (hk ▸ hSize) N e hC
  have hf : 2 ≤ f := by
    by_contra! hlt
    have hz : f = 0 := by omega
    simp [hz] at hK
    omega
  by_cases hSmall : Nat.card K < 4096
  · exact pslTwo_nonprime_extension_below4096 hK hf hSmall N e hC
  by_cases hExp : 50 ≤ f
  · have hLarge : 2^50 ≤ Nat.card K := by
      rw [hK]
      exact (Nat.pow_le_pow_right (by decide : 0 < 2) hExp).trans
        (Nat.pow_le_pow_left (Fact.out : Nat.Prime p).two_le f)
    exact pslTwo_extension_of_huge_field hK hLarge N e hC
  by_cases hPass : (96:ℚ)*(rankTwoRationalCoefficient (Nat.card K) f)^3 < Nat.card K
  · exact pslTwo_extension_of_rational_cube_criterion hK hPass N e hC
  · rw [hK] at hSmall hPass
    obtain ⟨r,hr,hp',hf'⟩ := rankTwoTailCovered Fact.out hf (by omega) (by omega) hPass
    letI : CharP K r.prime := hp'.symm ▸ (inferInstance : CharP K p)
    have hField : Nat.card K = r.fieldOrder := by
      rw [ProjectivePowerRow.fieldOrder,hp',hf']
      exact hK
    exact r.extension_of_scaled_check (checkedRankTwoTailRows_checked r hr) hField N e hC

/-- For any finite field of order greater than three, a finite group with
an identified self-centralizing normal PSL₂ socle satisfies the
Herzog–Schönheim coset-index repetition conclusion. -/
theorem pslTwo_all_finite_field_extension
    {K : Type} [Field K] [Finite K] (hSize : 3 < Nat.card K)
    {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] (e : N ≃* PSL(2,K))
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g = 1) : CosetIndexRepetition G := by
  letI := Fintype.ofFinite K
  obtain ⟨p,hChar,f,hPrime,hField⟩ := FiniteField.card' K
  letI : Fact p.Prime := ⟨hPrime⟩
  letI : CharP K p := hChar
  rw [← Nat.card_eq_fintype_card] at hField
  exact pslTwo_all_extension_of_card_pow hField hSize N e hC

/-- In particular the literal simple group itself has the repetition property. -/
theorem pslTwo_cosetIndexRepetition {K : Type} [Field K] [Finite K] (hSize : 3 < Nat.card K) :
    CosetIndexRepetition (PSL(2,K)) := by
  apply pslTwo_all_finite_field_extension hSize ⊤ Subgroup.topEquiv
  intro g hg
  apply Subgroup.mem_bot.mp
  rw [← pslTwo_center_eq_bot (K:=K)]
  exact Subgroup.mem_center_iff.mpr fun x => (hg ⟨x,Subgroup.mem_top x⟩).symm.eq

#print axioms rankTwoTailCovered
#print axioms pslTwo_all_extension_of_card_pow
#print axioms pslTwo_all_finite_field_extension
#print axioms pslTwo_cosetIndexRepetition

end HS.AlmostSimple.RankTwo
