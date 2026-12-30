module

public import Witness.BinarySixIndexBound
public import Witness.TableCertificate

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators

namespace HS.AlmostSimple.BinarySixBlock

theorem binarySix_card : Nat.card (BinarySL 6) = 20158709760 := by
  rw [binarySl_card]
  decide +kernel

theorem pslBinarySix_index_ge_fifty (H : Subgroup (PSL(6,ZMod 2))) (hH : H≠⊤) :
    50 ≤ H.index := by
  let e := binaryPslEquivSL (by decide : (6:ℕ)≠0)
  have he := H.index_map_equiv e
  have hp : H.map e.toMonoidHom ≠ ⊤ := by
    intro hh
    exact hH (Subgroup.index_eq_one.mp (he.symm.trans (Subgroup.index_eq_one.mpr hh)))
  exact he ▸ binarySix_index_ge_fifty (H.map e.toMonoidHom) hp

private def factors : List (ℕ×ℕ) := [(2,15),(3,4),(5,1),(7,2),(31,1)]

private theorem factor_primes : ∀ x∈factors, x.1.Prime := by
  simp [factors]; decide +kernel

private theorem orders_sum :
    ∑ a ∈ (20158709760:ℕ).divisors.filter (fun a => a*50≤20158709760), a = 11269435200 := by
  rw [show (20158709760:ℕ).divisors = factorDivisors factors by
    rw [factorDivisors_correct factor_primes]; rfl]
  decide +kernel

/-- The actual index-50 cutoff makes the divisor tail sufficient, so this
part of the socle proof has no maximal subgroup order table. -/
theorem binarySix_extension_of_identification {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (e : N ≃* PSL(6,ZMod 2))
    (hOut : Nat.card (G ⧸ N) ∣ 2) : CosetIndexRepetition G := by
  let E := e.trans (binaryPslEquivSL (by decide : (6:ℕ)≠0))
  have hs : Nat.card N = 20158709760 := (Nat.card_congr E.toEquiv).trans binarySix_card
  have hI (H : Subgroup N) (hH : H ≠ ⊤) : 50 ≤ H.index := by
    have he := H.index_map_equiv E
    have hp : H.map E.toMonoidHom ≠ ⊤ := by
      intro hh
      exact hH (Subgroup.index_eq_one.mp (he.symm.trans (Subgroup.index_eq_one.mpr hh)))
    exact he ▸ binarySix_index_ge_fifty (H.map E.toMonoidHom) hp
  have hMass := kernelMass_le_divisor_tail (X := N) 50 hI
  rw [hs,← Nat.cast_sum,orders_sum] at hMass
  have hm : quotientMassBound 2 = 3/2 := by decide +kernel
  have hQ : CosetIndexRepetition (G ⧸ N) :=
    cosetIndexRepetition_of_card_dvd_prime_power Nat.prime_two (k := 1) (by simpa using hOut)
  apply normal_extension N (t := 2) (by decide) hOut hQ
  rw [hm]
  exact (mul_le_mul_of_nonneg_right hMass (by norm_num)).trans_lt (by norm_num)

theorem pslBinarySix_cosetIndexRepetition : CosetIndexRepetition (PSL(6,ZMod 2)) :=
  binarySix_extension_of_identification ⊤ Subgroup.topEquiv (by
    change (⊤ : Subgroup (PSL(6,ZMod 2))).index ∣ 2
    rw [Subgroup.index_eq_one.mpr rfl]
    exact one_dvd _)

#print axioms binarySix_card
#print axioms pslBinarySix_index_ge_fifty
#print axioms binarySix_extension_of_identification
#print axioms pslBinarySix_cosetIndexRepetition
end HS.AlmostSimple.BinarySixBlock
