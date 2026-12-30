module

public import Witness.MaximalDivisorSieve

@[expose] public section

/-! Small-parameter cases for the exceptional families. Each case
uses just an abstract finite simple normal subgroup of the indicated
order and divisibility of the quotient order. -/
namespace HS.AlmostSimple

noncomputable section
open Function

namespace SmallOrder

structure Case where
  order : ℕ
  prime : ℕ
  floor : ℕ
  factors : List (ℕ × ℕ)

def suzuki32 : Case := ⟨32537600,5,5,[(2,10),(5,3),(31,1),(41,1)]⟩
def g2three : Case := ⟨4245696,2,13,[(2,7),(3,6),(7,1),(13,1)]⟩
def g2five : Case := ⟨5859000000,2,22,[(2,7),(3,3),(5,6),(7,1),(31,1)]⟩
def triality2 : Case := ⟨211341312,3,14,[(2,12),(3,5),(7,2),(13,1)]⟩
def e6two : Case := ⟨214841575522005575270400,2,65,
  [(2,37),(3,6),(5,2),(7,3),(13,1),(17,1),(31,1),(73,1)]⟩

def rows := [suzuki32,g2three,g2five,triality2,e6two]

theorem small_checked :
    ∀ r ∈ rows, r.prime.Prime ∧ ¬ r.order ∣ (r.floor-1).factorial ∧
      verifiesTail (r.order*r.prime) r.floor r.factors = true := by decide +kernel

variable {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] [IsSimpleGroup N]

omit [N.Normal] in
theorem index_of_order {m : ℕ} (h : ¬ Nat.card N ∣ (m-1).factorial)
    (U : Subgroup N) (hu : U ≠ ⊤) : m ≤ U.index := by
  by_contra! hl
  exact h ((card_dvd_index_factorial_of_simple U hu).trans
    (Nat.factorial_dvd_factorial (show U.index ≤ m-1 by omega)))

theorem covered (r : Case) (hr : r ∈ rows) (hs : Nat.card N = r.order)
    (hq : Nat.card (G ⧸ N) ∣ r.prime) : CosetIndexRepetition G := by
  obtain ⟨hp,ha,hb⟩ := small_checked r hr
  apply extension_distinct_tail N hp (e:=1) (by simpa using hq)
    (index_of_order N (m:=r.floor) (by rw [hs]; exact ha))
  rw [pow_one,hs]
  exact verifiesTail_sound hb

theorem g2four (hs : Nat.card N = 251596800) (hq : Nat.card (G ⧸ N) ∣ 2) :
    CosetIndexRepetition G :=
  IndexData.gTwoFour.extension (IndexData.gap_valid _ (by simp)) N hs hq

#print axioms small_checked
#print axioms covered
#print axioms g2four

/-- The usual minimum index 65 is unnecessary. The factorial test
already forces index at least 13, and that suffices here. -/
theorem suzuki8 (hs : Nat.card N = 29120) (hq : Nat.card (G ⧸ N) ∣ 3) :
    CosetIndexRepetition G := by
  have hi := index_of_order N (m:=13) (by rw [hs]; decide +kernel)
  have h := kernelMass_le_divisor_tail (X := N) 13 hi
  rw [hs,← Nat.cast_sum] at h
  let fs : List (ℕ × ℕ) := [(2,6),(5,1),(7,1),(13,1)]
  have hfs : ∀ pe ∈ fs, pe.1.Prime := by decide +kernel
  have hdiv : factorDivisors fs = (29120:ℕ).divisors := by
    rw [factorDivisors_correct hfs,show factorValue fs = 29120 by decide +kernel]
  rw [←hdiv] at h
  have hm := mul_le_mul_of_nonneg_right h (show 0 ≤ quotientMassBound 3 by decide +kernel)
  exact normal_extension N (by decide : (3:ℕ)≠0) hq
    (cosetIndexRepetition_of_card_dvd_prime_power Nat.prime_three (k:=1) hq)
    (hm.trans_lt (by decide +kernel))

#print axioms suzuki8

end SmallOrder
end

end HS.AlmostSimple
