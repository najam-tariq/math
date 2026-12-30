import NT.GroupTheory.CosetPartitions.NormalizedPackets
import NT.GroupTheory.CosetPartitions.AlternatingValuation

namespace HS.Packets

open scoped BigOperators

@[irreducible] def manuscriptPrimes : Finset ℕ :=
  (Finset.range 524289).filter fun p => p.Prime ∧ p ≠ 2

@[irreducible] def manuscriptBits : ℕ := ∑ p ∈ manuscriptPrimes, 4*Nat.size p

@[irreducible] def manuscriptProductMass : ℚ :=
  ∏ p ∈ manuscriptPrimes, ∑ e ∈ Finset.range 5, (↑(p^e : ℕ) : ℚ)⁻¹

@[irreducible] def manuscriptTailBound : ℚ :=
  manuscriptProductMass - packetMass (smallOdds 16777216)

theorem mem_manuscriptPrimes (p : ℕ) :
    p ∈ manuscriptPrimes ↔ p < 524289 ∧ p.Prime ∧ p ≠ 2 := by
  rw [manuscriptPrimes, Finset.mem_filter, Finset.mem_range]

private theorem prime_in_manuscript {p : ℕ} (hp : p ∈ manuscriptPrimes) :
    p.Prime ∧ p ≠ 2 ∧ p ≤ 524288 := by
  obtain ⟨h₀,h₁,h₂⟩ := (mem_manuscriptPrimes p).mp hp
  exact ⟨h₁,h₂,Nat.le_of_lt_succ h₀⟩

private theorem manuscript_primes_nonempty : manuscriptPrimes.Nonempty :=
  ⟨3, (mem_manuscriptPrimes 3).mpr ⟨by decide, Nat.prime_three, by decide⟩⟩

private theorem two_not_in_manuscript : 2 ∉ manuscriptPrimes :=
  fun hp => (prime_in_manuscript hp).2.1 rfl

theorem normalized_packets_controlled (P : Finset ℕ) {T B Pmax : ℕ}
    (hP : ∀ p ∈ P, p.Prime) (hPmax : ∀ p ∈ P, p ≤ Pmax)
    (hodd : 2 ∉ P) (hmax₂ : 2 ≤ Pmax) (hT : 3 ≤ T)
    (hB : fourthProduct P < 2^B)
    (hmass : (5 : ℚ)*(53/100 + (T : ℚ)⁻¹) < packetMass (largeDivisors P T)) :
    ∃ out : Fin 5 → Finset ℕ, (∀ i, packetMass (out i) = 1) ∧
      Pairwise (fun i j => Disjoint (out i) (out j)) ∧
      ∀ i n, n ∈ out i → T < n ∧ padicValNat 2 n ≤ 2*B+5 ∧
        (∀ p, p.Prime → p ∣ n → p ≤ Pmax) ∧
        (∀ p, p.Prime → p ≠ 2 → padicValNat p n ≤ 4) := by
  obtain ⟨out, hone, hdis, h⟩ := five_packets_from_large_divisor_mass P hP hodd hT hB hmass
  refine ⟨out,hone,hdis,fun i n hn => ?_⟩
  obtain ⟨k,hk,e,he,rfl⟩ := h i n hn
  obtain ⟨hkD,hlarge⟩ := Finset.mem_filter.mp hk
  have hkodd := odd_divisor_fourth_product P hP hodd hkD
  have hkpos := Nat.pos_of_mem_divisors hkD
  have hpowe : 0 < 2^e := by positivity
  have hlarge' : T < 2^e*k :=
    hlarge.trans_le (by
      simpa only [one_mul] using Nat.mul_le_mul_right k (show 1 ≤ 2^e from hpowe))
  refine ⟨hlarge', (valuation_of_odd_times_power hkodd e).trans_le he, ?_, ?_⟩
  · intro p hp hpdiv
    letI : Fact p.Prime := ⟨hp⟩
    rcases hp.dvd_mul.mp hpdiv with h₂ | hK
    · rw [(Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h₂)]
      exact hmax₂
    · exact hPmax p (prime_of_divisor_fourth_product _ hP p hkD hK)
  · intro p hp hne
    letI : Fact p.Prime := ⟨hp⟩
    have hv0 : padicValNat p (2^e) = 0 :=
      padicValNat.eq_zero_of_not_dvd
        (fun h => hne ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h)))
    rw [padicValNat.mul hpowe.ne' hkpos.ne', hv0, zero_add]
    exact (divisor_valuation_bound _ hP p hkD).trans (by split <;> decide)

/-- The exact arithmetic inputs still awaiting a checked evaluator
are a bound on the bit sum and a bound on the reciprocal product
minus the small odd reciprocal sum. From those, this constructs the
five disjoint packets with every stated size and valuation bound. -/
theorem manuscript_packets_from_two_bounds
    (hbits : manuscriptBits ≤ 3099628)
    (hmass : (272/100 : ℚ) < manuscriptTailBound) :
    ∃ out : Fin 5 → Finset ℕ, (∀ i, packetMass (out i) = 1) ∧
      Pairwise (fun i j => Disjoint (out i) (out j)) ∧
      ∀ i n, n ∈ out i → 16777216 < n ∧ padicValNat 2 n ≤ 6199261 ∧
        (∀ p, p.Prime → p ∣ n → p ≤ 524288) ∧
        (∀ p, p.Prime → p ≠ 2 → padicValNat p n ≤ 4) := by
  have hP (p) (hp : p ∈ manuscriptPrimes) := (prime_in_manuscript hp).1
  have hd : fourthProduct manuscriptPrimes < 2^manuscriptBits := by
    rw [manuscriptBits]
    exact fourth_product_lt_two_pow_bit_budget _ hP manuscript_primes_nonempty
  have htail : manuscriptTailBound ≤ packetMass (largeDivisors manuscriptPrimes 16777216) := by
    rw [manuscriptTailBound, manuscriptProductMass]
    exact large_divisor_mass_lower manuscriptPrimes 16777216 hP two_not_in_manuscript
  have hm : (5 : ℚ)*(53/100+(16777216:ℚ)⁻¹) < packetMass (largeDivisors manuscriptPrimes 16777216) :=
    (by norm_num : (5 : ℚ)*(53/100+(16777216:ℚ)⁻¹) < 272/100).trans
      (hmass.trans_le htail)
  obtain ⟨out, hone, hdis, h⟩ := normalized_packets_controlled manuscriptPrimes
    hP (fun _ hp => (prime_in_manuscript hp).2.2) two_not_in_manuscript (by decide)
    (by decide) hd hm
  refine ⟨out,hone,hdis,fun i n hn => ?_⟩
  obtain ⟨hl,hv,hs,hodd⟩ := h i n hn
  exact ⟨hl, hv.trans (by omega), hs, hodd⟩

#print axioms manuscript_packets_from_two_bounds

end HS.Packets
