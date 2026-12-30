/- Frozen reference for family 064. Keep separate from the candidate import graph. -/
import NT.NumberTheory.CoprimeProducts.SourceDefinition
import NT.NumberTheory.CoprimeProducts.CRTBound
import NT.NumberTheory.CoprimeProducts.FactorCapacity

namespace McNewSetty

open Finset
open scoped BigOperators

noncomputable section

/-- The archive's stronger, undivided bound, for the exact covering
number using at most one residue class per divisor modulus d>1. -/
theorem coveringNumber_coprime_additive (m n : ℕ) [NeZero m] [NeZero n] (hc : m.Coprime n) :
    coveringNumber (m*n)≤n*coveringNumber m+m*coveringNumber n := by
  apply coveringNumber_le
  intro c
  obtain ⟨A⟩ := exists_normalizedCover (leftChoices hc c)
  obtain ⟨B⟩ := exists_normalizedCover (rightChoices hc c)
  have hA : Disjoint (cover (leftChoices hc c)) (uncovered A) := by
    apply Finset.disjoint_left.mpr
    intro x hx hu
    exact (Finset.mem_sdiff.mp hu).2 (A.dominates hx)
  have hB : Disjoint (cover (rightChoices hc c)) (uncovered B) := by
    apply Finset.disjoint_left.mpr
    intro x hx hu
    exact (Finset.mem_sdiff.mp hu).2 (B.dominates hx)
  have hu : (uncovered A).card+(cover A.choices).card=m := by
    simpa only [uncovered,Finset.card_univ,ZMod.card] using
      (Finset.card_sdiff_add_card_eq_card (subset_univ (cover A.choices)))
  have hv : (uncovered B).card+(cover B.choices).card=n := by
    simpa only [uncovered,Finset.card_univ,ZMod.card] using
      (Finset.card_sdiff_add_card_eq_card (subset_univ (cover B.choices)))
  have h := cover_card_bound_of_factor_capacities hc c (uncovered A) (uncovered B) hA hB
    (classCapacity A) (classCapacity B) (cover A.choices).card (cover B.choices).card
      hu hv (capacity_sum A) (capacity_sum B) (class_capacity_bound A) (class_capacity_bound B)
  exact h.trans (Nat.add_le_add (Nat.mul_le_mul_left _ (cover_card_le_coveringNumber A.choices))
    (Nat.mul_le_mul_left _ (cover_card_le_coveringNumber B.choices)))

def coverDensity (n : ℕ) [NeZero n] : ℚ := (coveringNumber n : ℚ)/n

def coverConstant (n : ℕ) [NeZero n] : ℚ := 1+coverDensity n

theorem coverDensity_nonnegative (n : ℕ) [NeZero n] : 0≤coverDensity n := by
  unfold coverDensity
  positivity

theorem coverDensity_coprime_additive (m n : ℕ) [NeZero m] [NeZero n] (hc : m.Coprime n) :
    coverDensity (m*n)≤coverDensity m+coverDensity n := by
  have hm : (m:ℚ) ≠ 0 := by exact_mod_cast NeZero.ne m
  have hn : (n:ℚ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hp : 0 < (m:ℚ)*(n:ℚ) := by positivity
  have h : (coveringNumber (m*n):ℚ) ≤
      (n:ℚ)*(coveringNumber m:ℚ)+(m:ℚ)*(coveringNumber n:ℚ) := by
    exact_mod_cast coveringNumber_coprime_additive m n hc
  unfold coverDensity
  rw [Nat.cast_mul,div_le_iff₀ hp]
  have he : ((coveringNumber m:ℚ)/m + (coveringNumber n:ℚ)/n)*((m:ℚ)*(n:ℚ)) =
      (n:ℚ)*(coveringNumber m:ℚ)+(m:ℚ)*(coveringNumber n:ℚ) := by
    field_simp
  rwa [he]

theorem coverConstant_coprime_additive (m n : ℕ) [NeZero m] [NeZero n] (hc : m.Coprime n) :
    coverConstant (m*n)≤coverConstant m+coverConstant n-1 := by
  unfold coverConstant
  linarith only [coverDensity_coprime_additive m n hc]

/-- McNew–Setty Conjecture 4.4, in the published normalization
c(k)=1+r(k)/k, including the unit factor. -/
theorem mcnew_setty_conjecture_4_4 (m n : ℕ) [NeZero m] [NeZero n] (hc : m.Coprime n) :
    coverConstant (m*n)≤coverConstant m*coverConstant n := by
  have h := coverDensity_coprime_additive m n hc
  have hp := mul_nonneg (coverDensity_nonnegative m) (coverDensity_nonnegative n)
  unfold coverConstant
  nlinarith only [h,hp]

theorem coveringNumber_pos_of_one_lt (n : ℕ) [NeZero n] (hn : 1<n) :
    0<coveringNumber n := by
  let c : CoverSystem n := fun _ => 0
  let d : ActiveDivisor n := ⟨n,mem_activeDivisors_iff.mpr ⟨hn.ne',dvd_rfl,NeZero.ne n⟩⟩
  have hz : (0:ZMod n) ∈ cover c := by
    refine (mem_cover c 0).mpr ⟨d,?_⟩
    simp [chosenFiber,c]
  exact (Finset.card_pos.mpr ⟨0,hz⟩).trans_le (cover_card_le_coveringNumber c)

theorem additive_strictly_stronger (m n : ℕ) [NeZero m] [NeZero n] (hm : 1<m) (hn : 1<n) :
    coverConstant m+coverConstant n-1 < coverConstant m*coverConstant n := by
  have h (k : ℕ) [NeZero k] (hk : 1<k) : 0<coverDensity k := by
    unfold coverDensity
    exact div_pos (by exact_mod_cast coveringNumber_pos_of_one_lt k hk) (by positivity)
  have hp := mul_pos (h m hm) (h n hn)
  unfold coverConstant
  nlinarith only [hp]

#print axioms coveringNumber_coprime_additive
#print axioms coverConstant_coprime_additive
#print axioms mcnew_setty_conjecture_4_4
#print axioms additive_strictly_stronger

end
end McNewSetty
