import NT.GroupTheory.CosetPartitions.PacketRounding

namespace HS.Packets

open scoped BigOperators ArithmeticFunction.zeta
open ArithmeticFunction

def fourthProduct (P : Finset ℕ) : ℕ := ∏ p ∈ P, p^4

noncomputable def reciprocalFunction : ArithmeticFunction ℚ :=
  ⟨fun n => (n : ℚ)⁻¹, by simp⟩

private theorem reciprocal_multiplicative : reciprocalFunction.IsMultiplicative := by
  constructor
  · simp [reciprocalFunction]
  · intro m n _
    change (↑(m*n) : ℚ)⁻¹ = (m : ℚ)⁻¹ * (n : ℚ)⁻¹
    simp [mul_comm]

theorem reciprocal_mass_fourth_product (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    packetMass (fourthProduct P).divisors =
      ∏ p ∈ P, ∑ e ∈ Finset.range 5, (↑(p^e : ℕ) : ℚ)⁻¹ := by
  let f : ArithmeticFunction ℚ := reciprocalFunction * ζ
  have he (n : ℕ) : f n = packetMass n.divisors := by
    rw [show f = reciprocalFunction * ζ from rfl, coe_mul_zeta_apply]
    rfl
  have hmul : f.IsMultiplicative := reciprocal_multiplicative.mul isMultiplicative_zeta.natCast
  have hcop : (P : Set ℕ).Pairwise (fun p q => (p^4).Coprime (q^4)) :=
    fun p hp q hq hh => Nat.coprime_pow_primes 4 4 (hP p hp) (hP q hq) hh
  rw [← he, fourthProduct, hmul.map_prod (fun p => p^4) P hcop]
  apply Finset.prod_congr rfl
  intro p hp
  rw [he, packetMass, Nat.sum_divisors_prime_pow (hP p hp)]

theorem fourth_product_pos (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    0 < fourthProduct P :=
  Finset.prod_pos fun p hp => pow_pos (hP p hp).pos _

theorem fourth_product_valuation (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime) (p : ℕ)
    [Fact p.Prime] : padicValNat p (fourthProduct P) = if p ∈ P then 4 else 0 := by
  classical
  have hp : p.Prime := Fact.out
  induction P using Finset.induction_on with
  | empty => simp [fourthProduct]
  | insert q S hq ih =>
    have hqP := hP q (Finset.mem_insert_self _ _)
    have hSP (j : ℕ) (hj : j ∈ S) := hP j (Finset.mem_insert_of_mem hj)
    rw [show fourthProduct (insert q S) = q^4 * fourthProduct S from
      Finset.prod_insert hq, padicValNat.mul (pow_ne_zero _ hqP.ne_zero)
        (fourth_product_pos S hSP).ne', ih hSP]
    by_cases he : p = q
    · subst q
      simp [hq, padicValNat.prime_pow]
    · have hz : padicValNat p (q^4) = 0 :=
        padicValNat.eq_zero_of_not_dvd
          (fun hd => he ((Nat.prime_dvd_prime_iff_eq hp hqP).mp (hp.dvd_of_dvd_pow hd)))
      simp [he, hz]

theorem divisor_valuation_bound (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime)
    (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : k ∈ (fourthProduct P).divisors) :
    padicValNat p k ≤ if p ∈ P then 4 else 0 := by
  have h := (pow_padicValNat_dvd (p := p) (n := k)).trans (Nat.dvd_of_mem_divisors hk)
  have hb := (padicValNat_dvd_iff_le (fourth_product_pos P hP).ne').mp h
  rwa [fourth_product_valuation P hP p] at hb

theorem prime_of_divisor_fourth_product (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime)
    (p : ℕ) [Fact p.Prime] {k : ℕ} (hk : k ∈ (fourthProduct P).divisors) (hd : p ∣ k) :
    p ∈ P := by
  by_contra h
  have hb := divisor_valuation_bound P hP p hk
  rw [if_neg h] at hb
  exact (Nat.not_succ_le_zero _) ((one_le_padicValNat_of_dvd (Nat.pos_of_mem_divisors hk).ne'
    hd).trans hb)

theorem odd_divisor_fourth_product (P : Finset ℕ) (hP : ∀ q ∈ P, q.Prime)
    (hodd : 2 ∉ P) {k : ℕ} (hk : k ∈ (fourthProduct P).divisors) : Odd k := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [← Nat.not_even_iff_odd, even_iff_two_dvd]
  exact fun hd => hodd (prime_of_divisor_fourth_product P hP 2 hk hd)

def largeDivisors (P : Finset ℕ) (T : ℕ) : Finset ℕ :=
  (fourthProduct P).divisors.filter fun k => T < k

def smallOdds (T : ℕ) : Finset ℕ := (Finset.Icc 1 T).filter (fun k => k % 2 = 1)

/-- Subtracting every small odd reciprocal can only underestimate
the reciprocal mass of the actual large divisors. -/
theorem large_divisor_mass_lower (P : Finset ℕ) (T : ℕ)
    (hP : ∀ q ∈ P, q.Prime) (hodd : 2 ∉ P) :
    (∏ p ∈ P, ∑ e ∈ Finset.range 5, (↑(p^e : ℕ) : ℚ)⁻¹) - packetMass (smallOdds T)
      ≤ packetMass (largeDivisors P T) := by
  classical
  let U := (fourthProduct P).divisors.filter fun k => ¬ T < k
  have hsum : packetMass (largeDivisors P T) + packetMass U =
      packetMass (fourthProduct P).divisors :=
    Finset.sum_filter_add_sum_filter_not _ _ _
  have hu : U ⊆ smallOdds T := by
    intro k hk
    obtain ⟨hk',hle⟩ := Finset.mem_filter.mp hk
    have ho := odd_divisor_fourth_product P hP hodd hk'
    refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨Nat.pos_of_mem_divisors hk', le_of_not_gt hle⟩, ?_⟩
    exact Nat.odd_iff.mp ho
  have hle : packetMass U ≤ packetMass (smallOdds T) :=
    Finset.sum_le_sum_of_subset_of_nonneg hu (fun _ _ _ => by positivity)
  rw [reciprocal_mass_fourth_product P hP] at hsum
  linarith only [hsum,hle]

/-- The bit count in the checker bounds the literal common divisor
product, without evaluating that product or enumerating its divisors. -/
theorem fourth_product_lt_two_pow_bit_budget (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (hne : P.Nonempty) :
    fourthProduct P < 2^(∑ p ∈ P, 4*Nat.size p) := by
  rw [← Finset.prod_pow_eq_pow_sum, fourthProduct]
  apply Finset.prod_lt_prod_of_nonempty (fun p hp => pow_pos (hP p hp).pos _) _ hne
  intro p _
  rw [Nat.mul_comm 4, pow_mul]
  exact Nat.pow_lt_pow_left (Nat.lt_size_self p) (by decide)

#print axioms large_divisor_mass_lower
#print axioms divisor_valuation_bound
#print axioms fourth_product_lt_two_pow_bit_budget

end HS.Packets
