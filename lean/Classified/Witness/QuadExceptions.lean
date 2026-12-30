module

public import Witness.QuadExtRow
public import Witness.QuadExtCheck
public import Witness.QuadWeight
public import Witness.QuadParabolicIndex

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

open BinaryGeometry Finset

/-- A weighted row with an arbitrary proven index cutoff `m`. -/
structure CutRow where
  d : ℕ
  q : ℕ
  s : ℕ
  fs : List (ℕ × ℕ)
  m : ℕ
  t : ℕ

def CutRow.key (r : CutRow) := (r.d, r.q, r.s)

def CutRow.Accepted (r : CutRow) : Prop :=
  let a := factorValue r.fs
  r.fs.all (fun pe => fastPrime pe.1) = true ∧ a = total r.q r.s r.d ∧
    ((fastSigma r.fs - exactPrefix a r.m : ℕ) : ℚ) * quotientMassBound r.t < a

instance (r : CutRow) : Decidable r.Accepted := by
  unfold CutRow.Accepted
  dsimp only
  infer_instance

private theorem quotientMassBound_nonneg_cut (t : ℕ) : 0 ≤ quotientMassBound t := by
  unfold quotientMassBound
  by_cases ht : t = 0
  · simp [ht]
  · rw [dif_neg ht]
    have h1 : 0 ≤ divisorRating t 1 := by
      unfold divisorRating divisorSum
      exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
    exact h1.trans (Finset.le_sup' (divisorRating t) (Nat.one_mem_divisors.mpr ht))

theorem CutRow.apply {X : Type} [Group X] [Finite X] {d q s : ℕ}
    (ho : Nat.card X ∣ total q s d)
    (r : CutRow) (ha : r.Accepted) (hk : r.key = (d, q, s))
    (hm : ∀ H : Subgroup X, H ≠ ⊤ → r.m ≤ H.index) :
    kernelMass X * quotientMassBound r.t < 1 := by
  simp only [CutRow.key, Prod.mk.injEq] at hk
  obtain ⟨hd, hq, hs⟩ := hk
  rw [← hq, ← hs, ← hd] at ho
  unfold CutRow.Accepted at ha
  try dsimp only at ha
  obtain ⟨hp, he, hrest⟩ := ha
  have hprime : ∀ pe ∈ r.fs, pe.1.Prime :=
    fun pe h => fastPrime_sound _ (List.all_eq_true.mp hp pe h)
  have hpos := factorValue_pos hprime
  have hu := factorDivisors_sum_le r.fs
  rw [factorDivisors_correct hprime, sigma_eq hprime] at hu
  have hdvd : Nat.card X ∣ factorValue r.fs := ho.trans (dvd_of_eq he.symm)
  have hQ := quotientMassBound_nonneg_cut r.t
  have htail := divisor_tail_prefix (factorValue r.fs) r.m hpos
  have hl : ((factorValue r.fs).divisors.filter
      (fun z => z * r.m ≤ factorValue r.fs)).sum id
      ≤ fastSigma r.fs - exactPrefix (factorValue r.fs) r.m := by omega
  have hmm := BinarySp.mass_of_multiple (X := X) (m := r.m) hpos hdvd
    (fun H hH => hm H hH)
  have hstep : kernelMass X * quotientMassBound r.t * (factorValue r.fs : ℚ) ≤
      ((fastSigma r.fs - exactPrefix (factorValue r.fs) r.m : ℕ) : ℚ) *
        quotientMassBound r.t := by
    have h2 : kernelMass X * quotientMassBound r.t * (factorValue r.fs : ℚ) =
        (kernelMass X * (factorValue r.fs : ℚ)) * quotientMassBound r.t := by ring
    rw [h2]
    exact mul_le_mul_of_nonneg_right (hmm.trans (Nat.cast_le.mpr hl)) hQ
  apply lt_of_mul_lt_mul_right _ (by exact_mod_cast hpos.le : (0 : ℚ) ≤ (factorValue r.fs : ℚ))
  rw [one_mul]
  exact hstep.trans_lt hrest

def minusRow : CutRow :=
  ⟨3, 2, 2, [(2, 13), (3, 4), (5, 1), (7, 1), (17, 1)], 37, 2⟩

def plusRow : CutRow :=
  ⟨4, 2, 0, [(2, 13), (3, 5), (5, 2), (7, 1)], 51, 6⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem minusRow_valid : minusRow.Accepted := by decide +kernel

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem plusRow_valid : plusRow.Accepted := by decide +kernel

/-- Repetition for every self-centralizing extension with the minus-type
eight-dimensional socle over the binary field, given the proper-index bound
37 and quotient order dividing two. -/
theorem exception_minus_extension {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [IsSimpleGroup N]
    {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]
    (Q : QuadraticForm K E)
    (h : Q.Anisotropic) (hs : Module.finrank K E = 2) (hK : Nat.card K = 2)
    (e : N ≃* POmega Q 3)
    (hDiv : Nat.card (G ⧸ N) ∣ 2)
    (hQ : CosetIndexRepetition (G ⧸ N)) :
    CosetIndexRepetition G := by
  haveI : IsSimpleGroup (POmega Q 3) := MulEquiv.isSimpleGroup e.symm
  have hi : ∀ H : Subgroup N, H ≠ ⊤ → 37 ≤ H.index :=
    index_bound_of_equiv e (minus_eight_index (Q := Q) h hs hK)
  have hcard : Nat.card N ∣ total 2 2 3 := by
    have h0 := project_order_dvd Q h hs (by decide) (by intro h; omega) 3
    rw [hK] at h0
    rwa [Nat.card_congr e.toEquiv]
  have hk : minusRow.key = (3, 2, 2) := rfl
  have hmass := CutRow.apply (X := N) hcard minusRow minusRow_valid hk hi
  exact normal_extension N (by decide) hDiv hQ hmass

/-- Repetition for every self-centralizing extension with the split
eight-dimensional socle over the binary field, given the proper-index bound
51 and quotient order dividing six. -/
theorem exception_plus_extension {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [IsSimpleGroup N]
    {K E : Type} [Field K] [AddCommGroup E] [Module K E] [Finite K] [Finite E]
    (Q : QuadraticForm K E)
    (h : Q.Anisotropic) (hs : Module.finrank K E = 0) (hK : Nat.card K = 2)
    (e : N ≃* POmega Q 4)
    (hDiv : Nat.card (G ⧸ N) ∣ 6)
    (hQ : CosetIndexRepetition (G ⧸ N)) :
    CosetIndexRepetition G := by
  haveI : IsSimpleGroup (POmega Q 4) := MulEquiv.isSimpleGroup e.symm
  have hi : ∀ H : Subgroup N, H ≠ ⊤ → 51 ≤ H.index :=
    index_bound_of_equiv e (plus_eight_index (Q := Q) h hs hK)
  have hcard : Nat.card N ∣ total 2 0 4 := by
    have h0 := project_order_dvd Q h hs (by decide) (by intro h; omega) 4
    rw [hK] at h0
    rwa [Nat.card_congr e.toEquiv]
  have hk : plusRow.key = (4, 2, 0) := rfl
  have hmass := CutRow.apply (X := N) hcard plusRow plusRow_valid hk hi
  exact normal_extension N (by decide) hDiv hQ hmass

#print axioms CutRow.apply
#print axioms minusRow_valid
#print axioms plusRow_valid
#print axioms exception_minus_extension
#print axioms exception_plus_extension

end
end HS.AlmostSimple.Quadratic
