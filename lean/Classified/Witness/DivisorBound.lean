module

public import Witness.NormalExtension

@[expose] public section

open scoped BigOperators

namespace HS.AlmostSimple

/-- Every summand in a truncated divisor sum is at most its cutoff. -/
theorem quotientMassBound_le_card (t : ℕ) :
    quotientMassBound t ≤ (t.divisors.card : ℚ) := by
  by_cases ht : t=0
  · simp [quotientMassBound, ht]
  simp only [quotientMassBound, dif_neg ht]
  apply (Finset.sup'_le_iff _ _).mpr
  intro v hv
  have hv' : 0 < v := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hv) (Nat.pos_of_ne_zero ht)
  have hpos : (0:ℚ) < v := by exact_mod_cast hv'
  unfold divisorRating
  apply (div_le_iff₀ hpos).mpr
  have hBound : (smallDivisors t v).sum id ≤ (smallDivisors t v).card * v := calc
    _ ≤ ∑ _ ∈ smallDivisors t v, v := Finset.sum_le_sum
      (fun a ha => (Finset.mem_filter.mp ha).2)
    _ = _ := by simp
  have hCard := Finset.card_le_card (Finset.filter_subset (· ≤ v) t.divisors)
  have h := hBound.trans (Nat.mul_le_mul_right v hCard)
  unfold divisorSum
  exact_mod_cast h

/-- A large divisor pairs injectively with its small complementary
divisor. This gives the discrete square-root bound for the divisor count. -/
theorem card_divisors_le_twice_sqrt (t : ℕ) :
    t.divisors.card ≤ 2*t.sqrt := by
  by_cases ht : t=0
  · simp [ht]
  let L := t.divisors.filter (· ≤ t.sqrt)
  let R := t.divisors.filter (fun d => ¬d ≤ t.sqrt)
  have hL : L.card ≤ t.sqrt := by
    have hSub : L ⊆ Finset.Icc 1 t.sqrt := by
      intro d hd
      obtain ⟨hm,hle⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_Icc.mpr
        ⟨Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hm) (Nat.pos_of_ne_zero ht),hle⟩
    simpa using Finset.card_le_card hSub
  have hMaps : Set.MapsTo (fun d => t/d) (↑R : Set ℕ) (↑L : Set ℕ) := by
    intro d hd
    obtain ⟨hm, hlarge⟩ := Finset.mem_filter.mp (show d ∈ R from hd)
    have hdvd := Nat.dvd_of_mem_divisors hm
    have hf := Nat.div_mul_cancel hdvd
    have hsmall : t/d ≤ t.sqrt :=
      (Nat.le_sqrt_of_eq_mul hf.symm).resolve_right hlarge
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd,ht⟩,hsmall⟩
  have hInj : (↑R : Set ℕ).InjOn (fun d => t/d) := by
    intro d hd e he h
    have h1 := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (show d ∈ R from hd)).1)
    have h2 := Nat.div_mul_cancel (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp (show e ∈ R from he)).1)
    change t/d = t/e at h
    rw [h] at h1
    have hpos : 0 < t/e := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, zero_mul] at h2
      exact ht h2.symm
    exact Nat.eq_of_mul_eq_mul_left hpos (h1.trans h2.symm)
  have hR := Finset.card_le_card_of_injOn _ hMaps hInj
  have hEq : L.card + R.card = t.divisors.card := by
    simpa only [L,R,Finset.sum_const,smul_eq_mul, mul_one] using
      (Finset.sum_filter_add_sum_filter_not t.divisors (· ≤ t.sqrt) (fun _ => (1:ℕ)))
  omega

theorem quotientMassBound_le_twice_natSqrt (t : ℕ) :
    quotientMassBound t ≤ (2:ℚ)*(t.sqrt : ℚ) :=
  (quotientMassBound_le_card t).trans (by exact_mod_cast card_divisors_le_twice_sqrt t)

#print axioms quotientMassBound_le_card
#print axioms card_divisors_le_twice_sqrt
#print axioms quotientMassBound_le_twice_natSqrt

end HS.AlmostSimple
