import NT.GroupTheory.CosetPartitions.AlternatingFactors

namespace HS.AlternatingFactors

open Nat

/-- The first term of Legendre's valuation already gives the lower
bound needed for each private alternating factor. -/
theorem alternating_degree_valuation_lower {p n : ℕ} [Fact p.Prime] (hn : 2 ≤ n) :
    n / p - padicValNat p 2 ≤ padicValNat p (Nat.card (alternatingGroup (Fin n))) := by
  letI : Nontrivial (Fin n) := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using hn)
  rw [nat_card_alternatingGroup, Nat.card_fin, padicValNat.div_of_dvd (Nat.dvd_factorial (by decide) hn)]
  have h : n / p ≤ padicValNat p n.factorial := by
    rw [← padicValNat_mul_div_factorial (p := p) n, padicValNat_factorial_mul]
    omega
  omega

private theorem prime_eq_of_dvd {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hd : p ∣ q) :
    p = q := ((Nat.dvd_prime hq).mp hd).resolve_left hp.ne_one

/-- The literal numerical bounds on the denominators in the
manuscript imply its strict separation of quotient and factor orders. -/
theorem manuscript_factor_valuation_separation {I : Type*} (d : I → ℕ)
    (hlarge : ∀ i, 16777216 < d i)
    (hsmooth : ∀ i p, p.Prime → p ∣ d i → p ≤ 524288)
    (htwo : ∀ i, padicValNat 2 (d i) ≤ 6199261)
    (hodd : ∀ i p, p.Prime → p ≠ 2 → padicValNat p (d i) ≤ 4) :
    ∀ p, p.Prime → (∃ j, p ∣ 5*d j) →
      ∀ i j, padicValNat p (5*d j) < padicValNat p (Nat.card (alternatingGroup (Fin (d i)))) := by
  intro p hp he i j
  letI : Fact p.Prime := ⟨hp⟩
  have hi := hlarge i
  have hj := hlarge j
  have hlower := alternating_degree_valuation_lower (p := p) (n := d i) (by omega)
  have hprod := padicValNat.mul (p := p) (a := 5) (b := d j) (by decide) (by omega)
  rw [hprod]
  by_cases hp₂ : p = 2
  · subst p
    have hzero : padicValNat 2 5 = 0 := padicValNat.eq_zero_of_not_dvd (by decide)
    rw [padicValNat_self] at hlower
    rw [hzero, zero_add]
    have hx := htwo j
    omega
  · have hzero : padicValNat p 2 = 0 := padicValNat.eq_zero_of_not_dvd
      (fun hd => hp₂ (prime_eq_of_dvd hp Nat.prime_two hd))
    rw [hzero, Nat.sub_zero] at hlower
    obtain ⟨k,hk⟩ := he
    have hpP : p ≤ 524288 := by
      rcases hp.dvd_mul.mp hk with h₅ | hd
      · rw [prime_eq_of_dvd hp Nat.prime_five h₅]; decide
      · exact hsmooth k p hp hd
    have h₅ : padicValNat p 5 ≤ 1 := by
      by_cases h : p ∣ 5
      · have heq := prime_eq_of_dvd hp Nat.prime_five h
        subst p
        simp
      · simp [padicValNat.eq_zero_of_not_dvd h]
    have h₂ : 32 ≤ d i / p :=
      (Nat.le_div_iff_mul_le hp.pos).mpr ((Nat.mul_le_mul_left 32 hpP).trans (by omega))
    have h₄ := hodd j p hp hp₂
    omega

#print axioms alternating_degree_valuation_lower
#print axioms manuscript_factor_valuation_separation

end HS.AlternatingFactors
