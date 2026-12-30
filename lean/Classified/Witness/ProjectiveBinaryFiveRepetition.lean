module

public import Witness.ProjectiveBinaryFiveSeed
public import Witness.TableCertificate

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators

namespace HS.AlmostSimple

private def rankFiveFactors : List (ℕ×ℕ) := [(2,10),(3,2),(5,1),(7,1),(31,1)]

private theorem rankFiveFactorsPrime : ∀ x∈rankFiveFactors, x.1.Prime := by
  simp [rankFiveFactors]; decide +kernel

private theorem rankFiveDivisors :
    (9999360:ℕ).divisors = factorDivisors rankFiveFactors := by
  rw [factorDivisors_correct rankFiveFactorsPrime]
  rfl

private theorem rankFiveTailSum :
    ∑ a ∈ (9999360:ℕ).divisors.filter (fun a => a*31≤9999360), a = 6108864 := by
  rw [rankFiveDivisors]
  decide +kernel

/-- The actual index-31 bound suffices using all eligible divisors. No
maximal-subgroup order table is required for the mass estimate. -/
theorem binaryFive_extension_of_identification {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (e : N ≃* PSL(5,ZMod 2))
    (hOut : Nat.card (G ⧸ N) ∣ 2) : CosetIndexRepetition G := by
  letI := pslBinaryFive_isSimpleGroup
  letI := e.isSimpleGroup
  have hSize : Nat.card N = 9999360 := (Nat.card_congr e.toEquiv).trans
    ((Nat.card_congr (binaryPslEquivSL (by decide : (5:ℕ)≠0)).toEquiv).trans binaryFive_card)
  have hI (H : Subgroup N) (hH : H ≠ ⊤) : 31 ≤ H.index := by
    have hd : 31 ∣ Nat.card N := by rw [hSize]; decide
    exact (Nat.Prime.dvd_factorial (by decide : Nat.Prime 31)).mp
      (hd.trans (card_dvd_index_factorial_of_simple H hH))
  have hMass := kernelMass_le_divisor_tail (X := N) 31 hI
  rw [hSize,← Nat.cast_sum,rankFiveTailSum] at hMass
  have hm : quotientMassBound 2 = 3/2 := by decide +kernel
  have hQ : CosetIndexRepetition (G ⧸ N) :=
    cosetIndexRepetition_of_card_dvd_prime_power Nat.prime_two (k := 1) (by simpa using hOut)
  apply normal_extension N (t := 2) (by decide) hOut hQ
  rw [hm]
  exact (mul_le_mul_of_nonneg_right hMass (by norm_num)).trans_lt (by norm_num)

theorem binaryFive_cosetIndexRepetition : CosetIndexRepetition (PSL(5,ZMod 2)) :=
  binaryFive_extension_of_identification ⊤ Subgroup.topEquiv (by
    change (⊤ : Subgroup (PSL(5,ZMod 2))).index ∣ 2
    rw [Subgroup.index_eq_one.mpr rfl]
    exact one_dvd _)

#print axioms binaryFive_extension_of_identification
#print axioms binaryFive_cosetIndexRepetition
end HS.AlmostSimple
