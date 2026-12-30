module

public import Witness.QuadRow

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

open BinaryGeometry Finset

/-- Reciprocal-prefix tail over all divisors below an arbitrary cutoff. -/
def exactPrefix (a m : ℕ) : ℕ :=
  ((Finset.range m).filter (fun i => i ∣ a)).sum (fun i => a / i)

theorem divisor_tail_prefix (a m : ℕ) (ha : 0 < a) :
    (a.divisors.filter (fun z => z * m ≤ a)).sum id + exactPrefix a m =
      a.divisors.sum id := by
  classical
  have hane : a ≠ 0 := Nat.pos_iff_ne_zero.mp ha
  have hnot : (a.divisors.filter (fun z => ¬ z * m ≤ a)).sum id =
      exactPrefix a m := by
    rw [exactPrefix]
    refine Finset.sum_bij (fun z _ => a / z) ?_ ?_ ?_ ?_
    · intro z hz
      obtain ⟨hzd, hzm⟩ := Finset.mem_filter.mp hz
      have hzdiv : z ∣ a := Nat.dvd_of_mem_divisors hzd
      simp only [Finset.mem_filter, Finset.mem_range]
      refine ⟨?_, Nat.div_dvd_of_dvd hzdiv⟩
      by_contra hge
      have hle : m ≤ a / z := Nat.le_of_not_lt hge
      have hprod : z * m ≤ z * (a / z) := Nat.mul_le_mul_left z hle
      rw [Nat.mul_div_cancel' hzdiv] at hprod
      exact hzm hprod
    · intro x hx y hy he
      obtain ⟨hxD, _⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyD, _⟩ := Finset.mem_filter.mp hy
      have hxdiv : x ∣ a := Nat.dvd_of_mem_divisors hxD
      have hydiv : y ∣ a := Nat.dvd_of_mem_divisors hyD
      change a / x = a / y at he
      calc
        x = a / (a / x) := (Nat.div_div_self hxdiv hane).symm
        _ = a / (a / y) := by rw [he]
        _ = y := Nat.div_div_self hydiv hane
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_range] at hi
      obtain ⟨him, hid⟩ := hi
      have hipos : 0 < i := Nat.pos_of_dvd_of_pos hid ha
      have hile : i ≤ a := Nat.le_of_dvd ha hid
      refine ⟨a / i, ?_, ?_⟩
      · simp only [Finset.mem_filter, Nat.mem_divisors]
        refine ⟨⟨Nat.div_dvd_of_dvd hid, hane⟩, ?_⟩
        have hpos : 0 < a / i := Nat.div_pos hile hipos
        have hmul : a / i * i < a / i * m := Nat.mul_lt_mul_of_pos_left him hpos
        rw [Nat.div_mul_cancel hid] at hmul
        exact Nat.not_le.mpr hmul
      · exact Nat.div_div_self hid hane
    · intro z hz
      have hzdiv : z ∣ a := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hz).1
      show z = a / (a / z)
      exact (Nat.div_div_self hzdiv hane).symm
  rw [← hnot]
  exact Finset.sum_filter_add_sum_filter_not (s := a.divisors)
    (p := fun z => z * m ≤ a) (f := id)

structure ExtRow where
  d : ℕ
  q : ℕ
  p : ℕ
  f : ℕ
  s : ℕ
  k : ℕ
  fs : List (ℕ × ℕ)
  t : ℕ
  small : Bool

def ExtRow.key (r : ExtRow) := (r.d, r.q, r.s)

def ExtRow.Accepted (r : ExtRow) : Prop :=
  let a := factorValue r.fs
  fastPrime r.p = true ∧ r.q = r.p ^ r.f ∧
  r.fs.all (fun pe => fastPrime pe.1) = true ∧ a = total r.q r.s r.d ∧
    (if r.small then
       ((fastSigma r.fs - exactPrefix a (floorIndex r.q r.s r.d) : ℕ) : ℚ) *
         quotientMassBound r.t < a
     else
       2 ^ r.k ≤ floorIndex r.q r.s r.d ∧
       ((fastSigma r.fs - prefixSum a r.k 0 : ℕ) : ℚ) *
         quotientMassBound r.t < a)

instance (r : ExtRow) : Decidable r.Accepted := by
  unfold ExtRow.Accepted
  dsimp only
  infer_instance

private theorem quotientMassBound_nonneg_local (t : ℕ) : 0 ≤ quotientMassBound t := by
  unfold quotientMassBound
  by_cases ht : t = 0
  · simp [ht]
  · rw [dif_neg ht]
    have h1 : 0 ≤ divisorRating t 1 := by
      unfold divisorRating divisorSum
      exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
    exact h1.trans (Finset.le_sup' (divisorRating t) (Nat.one_mem_divisors.mpr ht))

theorem ExtRow.apply {X : Type} [Group X] [Finite X] {d q s : ℕ}
    (ho : Nat.card X ∣ total q s d)
    (hi : ∀ H : Subgroup X, H ≠ ⊤ → floorIndex q s d ≤ H.index)
    (r : ExtRow) (ha : r.Accepted) (hk : r.key = (d, q, s)) :
    kernelMass X * quotientMassBound r.t < 1 := by
  simp only [ExtRow.key, Prod.mk.injEq] at hk
  obtain ⟨hd, hq, hs⟩ := hk
  rw [← hq, ← hs, ← hd] at hi ho
  unfold ExtRow.Accepted at ha
  try dsimp only at ha
  obtain ⟨_, _, hp, he, hrest⟩ := ha
  have hprime : ∀ pe ∈ r.fs, pe.1.Prime :=
    fun pe h => fastPrime_sound _ (List.all_eq_true.mp hp pe h)
  have hpos := factorValue_pos hprime
  have hu := factorDivisors_sum_le r.fs
  rw [factorDivisors_correct hprime, sigma_eq hprime] at hu
  have hdvd : Nat.card X ∣ factorValue r.fs := ho.trans (dvd_of_eq he.symm)
  have hQ := quotientMassBound_nonneg_local r.t
  cases hsm : r.small with
  | true =>
      simp only [hsm] at hrest
      have htail := divisor_tail_prefix (factorValue r.fs) (floorIndex r.q r.s r.d) hpos
      have hl : ((factorValue r.fs).divisors.filter
          (fun z => z * floorIndex r.q r.s r.d ≤ factorValue r.fs)).sum id
          ≤ fastSigma r.fs - exactPrefix (factorValue r.fs) (floorIndex r.q r.s r.d) := by omega
      have hm := BinarySp.mass_of_multiple (X := X) (m := floorIndex r.q r.s r.d) hpos hdvd
        (fun H hH => hi H hH)
      have hstep : kernelMass X * quotientMassBound r.t * (factorValue r.fs : ℚ) ≤
          ((fastSigma r.fs - exactPrefix (factorValue r.fs) (floorIndex r.q r.s r.d) : ℕ) : ℚ) *
            quotientMassBound r.t := by
        have h2 : kernelMass X * quotientMassBound r.t * (factorValue r.fs : ℚ) =
            (kernelMass X * (factorValue r.fs : ℚ)) * quotientMassBound r.t := by ring
        rw [h2]
        exact mul_le_mul_of_nonneg_right (hm.trans (Nat.cast_le.mpr hl)) hQ
      apply lt_of_mul_lt_mul_right _ (by exact_mod_cast hpos.le : (0 : ℚ) ≤ (factorValue r.fs : ℚ))
      rw [one_mul]
      exact hstep.trans_lt hrest
  | false =>
      simp only [hsm] at hrest
      obtain ⟨hbound, hs⟩ := hrest
      have hb := complement_le (factorValue r.fs) (2 ^ r.k) r.k hpos le_rfl
      have hl : ((factorValue r.fs).divisors.filter
          (fun z => z * 2 ^ r.k ≤ factorValue r.fs)).sum id
          ≤ fastSigma r.fs - prefixSum (factorValue r.fs) r.k 0 := by omega
      have hm := BinarySp.mass_of_multiple (X := X) (m := 2 ^ r.k) hpos hdvd
        (fun H hH => hbound.trans (hi H hH))
      have hstep : kernelMass X * quotientMassBound r.t * (factorValue r.fs : ℚ) ≤
          ((fastSigma r.fs - prefixSum (factorValue r.fs) r.k 0 : ℕ) : ℚ) *
            quotientMassBound r.t := by
        have h2 : kernelMass X * quotientMassBound r.t * (factorValue r.fs : ℚ) =
            (kernelMass X * (factorValue r.fs : ℚ)) * quotientMassBound r.t := by ring
        rw [h2]
        exact mul_le_mul_of_nonneg_right (hm.trans (Nat.cast_le.mpr hl)) hQ
      apply lt_of_mul_lt_mul_right _ (by exact_mod_cast hpos.le : (0 : ℚ) ≤ (factorValue r.fs : ℚ))
      rw [one_mul]
      exact hstep.trans_lt hs

#print axioms divisor_tail_prefix
#print axioms ExtRow.apply

end
end HS.AlmostSimple.Quadratic
