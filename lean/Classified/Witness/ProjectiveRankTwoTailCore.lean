module

public import Witness.ProjectivePrimePowerExtensions
public import Witness.ProjectiveRankTwoIndexBound
public import Witness.ProjectiveRankTwoOuterAbelian
public import Witness.ClassicalLog

set_option backward.privateInPublic true

@[expose] public section

open scoped MatrixGroups BigOperators

namespace HS.AlmostSimple.RankTwo

/-- An upper bound for the number of distinct products of prime powers.
This computes just the product of exponent counts, not the divisor list. -/
def factorDivisorCount : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (_,e)::fs => (e+1)*factorDivisorCount fs

theorem factorDivisors_card_le (fs : List (ℕ × ℕ)) :
    (factorDivisors fs).card ≤ factorDivisorCount fs := by
  induction fs with
  | nil => simp [factorDivisors,factorDivisorCount]
  | cons pe fs ih =>
    rcases pe with ⟨p,e⟩
    let A := (Finset.range (e+1)).image (p^·)
    change (A.biUnion (fun d => (factorDivisors fs).image (d*·))).card ≤ (e+1)*factorDivisorCount fs
    have hA : A.card ≤ e+1 := Finset.card_image_le.trans_eq (Finset.card_range (e+1))
    exact (Finset.card_biUnion_le_card_mul A _ _ (fun _ _ => Finset.card_image_le)).trans
      (Nat.mul_le_mul hA ih)

/-- The distinct proper indices divide the group order; if each such
index is at least b, their reciprocal sum is at most τ(|G|)/b. -/
private theorem kernelMass_le_divisor_count {X : Type} [Group X] [Finite X]
    (b : ℕ) (hb : 0 < b) (hIndex : ∀ H : Subgroup X, H ≠ ⊤ → b ≤ H.index) :
    kernelMass X ≤ ((Nat.card X).divisors.card:ℚ)/b := by
  have hCount : (properIndices X).card ≤ (Nat.card X).divisors.card := by
    apply Finset.card_le_card
    intro i hi
    obtain ⟨_,H,rfl⟩ := (mem_properIndices X i).mp hi
    exact Nat.mem_divisors.mpr ⟨H.index_dvd_card,Nat.card_pos.ne'⟩
  unfold kernelMass
  calc
    _ ≤ ∑ _ ∈ properIndices X, (1:ℚ)/b := by
      apply Finset.sum_le_sum
      intro i hi
      obtain ⟨hp,H,rfl⟩ := (mem_properIndices X i).mp hi
      have hh := hIndex H (fun he => (ne_of_gt hp) (Subgroup.index_eq_one.mpr he))
      exact div_le_div_of_nonneg_left (by norm_num) (by exact_mod_cast hb) (by exact_mod_cast hh)
    _ = ((properIndices X).card:ℚ)/b := by
      rw [Finset.sum_const,nsmul_eq_mul,mul_one_div]
    _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast hCount) (by positivity)

namespace ProjectivePowerRow

def rankTwoIndex (r : ProjectivePowerRow) : ℕ :=
  (r.fieldOrder-1)/(2:ℕ).gcd (r.fieldOrder-1)+1

def divisorCountScore (r : ProjectivePowerRow) : ℚ :=
  (factorDivisorCount r.orderFactors:ℚ)/r.indexLower*quotientMassBound r.outer

def ScaledCheck (r : ProjectivePowerRow) : Prop :=
  r.prime.Prime ∧ r.exponent ≠ 0 ∧ 0 < r.indexLower ∧ r.indexLower ≤ r.rankTwoIndex ∧
  factorValue r.orderFactors = r.size ∧
  (r.orderFactors.all (fun pe => decide pe.1.Prime)) = true ∧
  r.divisorCountScore ≤ 13/16

instance (r : ProjectivePowerRow) : Decidable r.ScaledCheck := by
  unfold ScaledCheck
  infer_instance

/-- Apply a divisor-count certificate using the universal scaled index
bound. The quotient premise is supplied by the actual abelian outer group. -/
theorem extension_of_scaled_check (r : ProjectivePowerRow) (hr : r.ScaledCheck)
    {K : Type} [Field K] [Finite K] [CharP K r.prime] (hK : Nat.card K = r.fieldOrder)
    {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal] (e : N ≃* PSL(2,K))
    (hC : ∀ g : G, (∀ n : N, Commute g (n:G)) → g = 1) : CosetIndexRepetition G := by
  obtain ⟨hp,hf,hb,hIndex,hfactor,hfactors,hscore⟩ := hr
  letI : Fact r.prime.Prime := ⟨hp⟩
  have hI (H : Subgroup N) (hH : H ≠ ⊤) : r.indexLower ≤ H.index := by
    let H' := H.map e.toMonoidHom
    have he : H'.index = H.index := Subgroup.index_map_equiv H e
    have hh : H' ≠ ⊤ := fun hh =>
      hH (Subgroup.index_eq_one.mp (he.symm.trans (Subgroup.index_eq_one.mpr hh)))
    have hi := pslTwo_index_lower_scaled (p:=r.prime) (f:=r.exponent) hK H' hh
    rw [he,hK] at hi
    apply hIndex.trans
    apply Nat.succ_le_of_lt
    apply (Nat.div_lt_iff_lt_mul (Nat.gcd_pos_of_pos_left _ (by decide : 0 < 2))).mpr
    simpa only [mul_comm H.index] using hi
  have hpCard := pslTwo_card_of_card_pow (p:=r.prime) (f:=r.exponent) hK
  rw [hK] at hpCard
  have hCard : Nat.card N = r.size := (Nat.card_congr e.toEquiv).trans hpCard
  have hF : ∀ pe ∈ r.orderFactors, pe.1.Prime := by
    simpa only [List.all_eq_true,decide_eq_true_eq] using hfactors
  have hDiv : r.size.divisors.card ≤ factorDivisorCount r.orderFactors := by
    rw [← hfactor,← factorDivisors_correct hF]
    exact factorDivisors_card_le r.orderFactors
  have hMass := kernelMass_le_divisor_count r.indexLower hb hI
  rw [hCard] at hMass
  have hDivQ : (r.size.divisors.card:ℚ) ≤ (factorDivisorCount r.orderFactors:ℚ) := by
    exact_mod_cast hDiv
  have hMass' := hMass.trans (div_le_div_of_nonneg_right hDivQ (by positivity))
  have hS : kernelMass N * quotientMassBound r.outer < 1 :=
    (mul_le_mul_of_nonneg_right hMass' (quotientMass_nonneg r.outer)).trans_lt
      (hscore.trans_lt (by norm_num : (13:ℚ)/16 < 1))
  have hOuter := pslTwo_outer_card_of_card_pow (p:=r.prime) (f:=r.exponent) hK
  rw [hK] at hOuter
  change Nat.card (OuterAut (PSL(2,K))) = r.outer at hOuter
  have hO := quotient_card_dvd_outer N hC
  rw [(Nat.card_congr (outerAutCongr e).toEquiv).trans hOuter] at hO
  have ht : r.outer ≠ 0 :=
    (Nat.mul_pos (Nat.gcd_pos_of_pos_left _ (by decide : 0<2)) (Nat.pos_of_ne_zero hf)).ne'
  exact normal_extension N ht hO (pslTwo_socle_quotient_repetition r.prime N e hC) hS

end ProjectivePowerRow

#print axioms ProjectivePowerRow.extension_of_scaled_check

end HS.AlmostSimple.RankTwo
