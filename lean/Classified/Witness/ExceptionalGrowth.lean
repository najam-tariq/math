module

public import Witness.FieldCutoff

@[expose] public section

/-! One arithmetic criterion for all ten exceptional types. We keep
these constants separate from the older logarithmic screen. In
particular use 2f for F4, including the graph automorphism in even
characteristic. Powers in the lower bounds are weakened from the
minimal permutation degrees (Garonzi–Margolis, Table 5). -/
open Real Finset
namespace HS.AlmostSimple.Weighted
noncomputable section
open BinaryMass

open ExceptionalFamily

def automorphismFactor : ExceptionalFamily → ℕ
  | suzuki | ree | f4Twisted | e8 => 1
  | g2 | f4 | e7 => 2
  | d4Twisted => 3
  | e6 | e6Twisted => 6

def minPower : ExceptionalFamily → ℕ
  | suzuki => 2 | ree => 3 | g2 => 5 | d4Twisted => 9 | f4Twisted => 10
  | f4 => 15 | e6 => 16 | e6Twisted => 20 | e7 => 26 | e8 => 50

def firstField : ExceptionalFamily → ℕ
  | suzuki => 128 | ree => 27 | f4Twisted => 8
  | g2 => 7 | d4Twisted | e6 => 3 | _ => 2

def gap (e : ExceptionalFamily) := 12 * minPower e - e.r

def lowFieldCheck (e : ExceptionalFamily) (f : ℕ) : Prop :=
  (17 * quotientMassBound (automorphismFactor e*f))^24 <
    ((max (firstField e) (2^f):ℕ):ℚ)^gap e

instance (e : ExceptionalFamily) (f : ℕ) : Decidable (lowFieldCheck e f) := by
  unfold lowFieldCheck
  infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7000000 in
theorem lowFieldEndPoints (e : ExceptionalFamily) :
    ∀ j ∈ List.range 15, lowFieldCheck e (j+1) := by
  cases e <;> decide +kernel

theorem fieldGrowth (e : ExceptionalFamily) {q f : ℕ}
    (hf : 0 < f) (hq : 2^f ≤ q) (h0 : firstField e ≤ q) :
    (17 * quotientMassBound (automorphismFactor e*f))^24 < (q:ℚ)^gap e := by
  by_cases h : 16 ≤ f
  · exact high_degree h (Nat.mul_le_mul_right f (show automorphismFactor e ≤ 6 by cases e <;> decide))
      hq (by cases e <;> decide)
  have hx := lowFieldEndPoints e (f-1) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hf] at hx
  exact lt_of_lt_of_le hx
    (pow_le_pow_left₀ (by positivity) (by exact_mod_cast (max_le h0 hq)) _)

/-- No bound on kernelMass, maximal subgroup count, logarithm, divisor count
or quotient repetition is among the inputs. -/
theorem exceptional_extension {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [Group.IsSolvable (G ⧸ N)]
    (e : ExceptionalFamily) {q f : ℕ} (hf : 0 < f) (hq : 2^f ≤ q)
    (h0 : firstField e ≤ q) (hs : Nat.card N ≤ q^e.r)
    (hd : Nat.card (G ⧸ N) ∣ automorphismFactor e * f)
    (hi : ∀ H : Subgroup N, H ≠ ⊤ → q^minPower e ≤ H.index) :
    CosetIndexRepetition G :=
  field_criterion N (Nat.mul_pos (show 0 < automorphismFactor e by cases e <;> decide) hf).ne'
    hd ((pow_pos (by decide : 0 < (2:ℕ)) f).trans_le hq) hs
    (by cases e <;> decide) hi (fieldGrowth e hf hq h0)

#print axioms lowFieldEndPoints
#print axioms fieldGrowth
#print axioms exceptional_extension
end
end HS.AlmostSimple.Weighted
