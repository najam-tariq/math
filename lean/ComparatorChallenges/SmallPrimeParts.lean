/- Frozen reference for family 059. Keep separate from the candidate import graph. -/
import NT.NumberTheory.SmallPrimeParts.Statement
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic

namespace ErdosSelfridge

def n : ℕ := 22126933373
def parts (i : Fin 16) : ℕ :=
  ([546, 125, 128, 243, 242, 1, 60, 49, 2, 3, 8, 5, 18, 13, 28, 33] : List ℕ)[i.val]'i.isLt
def rest (i : Fin 16) : ℕ := (n + 1 + i.val) / parts i

theorem bounded_primes_divide : ∀ p : Fin 16, p.val.Prime → p.val ∣ 30030 := by decide

theorem prime_dvd_product_lt {p : ℕ} (hp : p.Prime) (h : p ∣ 30030) : p < 16 := by
  change p ∣ 2 * (3 * (5 * (7 * (11 * 13)))) at h
  simp only [hp.dvd_mul] at h
  rcases h with h | h | h | h | h | h
  · have := Nat.le_of_dvd (by decide : 0 < 2) h; omega
  · have := Nat.le_of_dvd (by decide : 0 < 3) h; omega
  · have := Nat.le_of_dvd (by decide : 0 < 5) h; omega
  · have := Nat.le_of_dvd (by decide : 0 < 7) h; omega
  · have := Nat.le_of_dvd (by decide : 0 < 11) h; omega
  · have := Nat.le_of_dvd (by decide : 0 < 13) h; omega

set_option maxRecDepth 20000 in
set_option maxHeartbeats 15000000 in
theorem table_checks : ∀ i : Fin 16,
    n + 1 + i.val = parts i * rest i ∧ (rest i).Coprime 30030 ∧
    parts i ∣ 30030^8 := by decide

theorem parts_are_maximal : ∀ i : Fin 16, IsSmallPrimePart 16 (n + 1 + i.val) (parts i) := by
  intro i
  obtain ⟨hfactor, hcoprime, hpow⟩ := table_checks i
  refine ⟨⟨rest i, hfactor⟩, ?_, ?_⟩
  · intro p hp hpd
    exact prime_dvd_product_lt hp (hp.dvd_of_dvd_pow (dvd_trans hpd hpow))
  · intro d hd hs
    have hc : d.Coprime (rest i) := by
      apply Nat.coprime_of_dvd
      intro p hp hpd hpr
      have hp30030 : p ∣ 30030 := bounded_primes_divide ⟨p, hs p hp hpd⟩ hp
      exact hp.not_dvd_one (by simpa only [hcoprime.gcd_eq_one] using Nat.dvd_gcd hpr hp30030)
    have hpos : ∀ j : Fin 16, 0 < parts j := by decide
    exact Nat.le_of_dvd (hpos i) (hc.dvd_of_dvd_mul_right (hfactor ▸ hd))

def pairedProduct (ij : Fin 16 × Fin 16) : ℕ := parts ij.1 * parts ij.2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 15000000 in
theorem all_products_distinct :
    Set.InjOn pairedProduct (orderedPairs 16 : Set (Fin 16 × Fin 16)) := by
  apply Finset.card_image_iff.mp
  decide

theorem erdos_selfridge_proposed_threshold_false : ¬ Threshold16 := by
  intro h
  exact h n 16 parts (by decide) parts_are_maximal all_products_distinct

#print axioms table_checks
#print axioms all_products_distinct
#print axioms erdos_selfridge_proposed_threshold_false

end ErdosSelfridge
