module

public import Witness.ProjectiveFieldLarge
public import Witness.SolvableQuotient

set_option backward.privateInPublic true

@[expose] public section

open Real Finset
open scoped MatrixGroups
namespace HS.AlmostSimple.FieldRankOne

open BinaryMass

private theorem room {x : ℝ} (hx : 100≤x) :
    21*log 2 + 25/24 * (√(1024+x*(x+1)/10)-32) + log (2*x) < (x-1)*log 2 / 2 := by
  have hpos : 0 < x := by linarith
  have ht := Real.log_le_sub_one_of_pos (show 0 < x/128 by positivity)
  rw [Real.log_div hpos.ne' (by norm_num),show (128:ℝ)=2^7 by norm_num,Real.log_pow] at ht
  push_cast at ht
  have hs : √(1024+x*(x+1)/10) < 32+24/25*((x-59)*69/200-x/128+1) := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith [sq_nonneg (x-100)]
  have hl : 69/100 < log 2 := by linarith [Real.log_two_gt_d9]
  rw [Real.log_mul (by norm_num) hpos.ne']
  linarith [mul_lt_mul_of_pos_left hl (show 0<x-59 by linarith)]

variable {K : Type} [Field K] [Finite K] {n : ℕ}

/-- Binary length of the proved index lower bound. -/
def bits (q n : ℕ) := (q^(n-1)).log2+1

theorem solvable_degree_extension {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [Group.IsSolvable (G ⧸ N)] {r m : ℕ}
    (hI : ∀ H : Subgroup N, H≠⊤ → r ≤ H.index)
    (hm : 100 ≤ m) (hlow : 2^(m-1) ≤ r)
    (hc : 20*(largePrimes (Nat.card N)).card ≤ m*(m+1))
    (hquot : Nat.card (G ⧸ N) ≤ m^2) : CosetIndexRepetition G := by
  have hm' : (100:ℝ) ≤ m := by exact_mod_cast hm
  have hw : 0 < 2*(m:ℝ) := by linarith
  have hh := weighted_prime_product (Nat.card N) m 21 (by omega) hw
    (by push_cast; exact room hm') hc (small_general _)
  let t := Nat.card (G ⧸ N)
  have hmass : (quotientMassBound t:ℝ) ≤ 2*m := by
    refine (rat_quotientMassBound_le_real_sqrt t).trans ?_
    have hq' : (t:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast hquot
    exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hq').trans_eq
      (Real.sqrt_sq (by positivity))) (by norm_num)
  apply normal_extension_of_real_screen N (t:=t) Nat.card_pos.ne' (dvd_refl _)
    (cosetIndexRepetition_of_solvable _)
  have hnon : 0 ≤ (kernelMass N:ℝ) := by exact_mod_cast kernelMass_nonneg N
  refine (mul_le_mul_of_nonneg_left hmass hnon).trans_lt ?_
  apply lt_of_mul_lt_mul_right _ (sqrt_nonneg ((r:ℕ):ℝ))
  rw [one_mul,mul_right_comm]
  exact (mul_le_mul_of_nonneg_right (kernel_bound _ hI) hw.le).trans_lt
    (hh.trans_le (Real.sqrt_le_sqrt (by exact_mod_cast hlow)))

theorem repetition_degree_extension {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (hQ : CosetIndexRepetition (G ⧸ N)) {r m : ℕ}
    (hI : ∀ H : Subgroup N, H≠⊤ → r ≤ H.index)
    (hm : 100 ≤ m) (hlow : 2^(m-1) ≤ r)
    (hc : 20*(largePrimes (Nat.card N)).card ≤ m*(m+1))
    (hquot : Nat.card (G ⧸ N) ≤ m^2) : CosetIndexRepetition G := by
  have hm' : (100:ℝ) ≤ m := by exact_mod_cast hm
  have hw : 0 < 2*(m:ℝ) := by linarith
  have hh := weighted_prime_product (Nat.card N) m 21 (by omega) hw
    (by push_cast; exact room hm') hc (small_general _)
  let t := Nat.card (G ⧸ N)
  have hmass : (quotientMassBound t:ℝ) ≤ 2*m := by
    refine (rat_quotientMassBound_le_real_sqrt t).trans ?_
    have hq' : (t:ℝ) ≤ (m:ℝ)^2 := by exact_mod_cast hquot
    exact mul_le_mul_of_nonneg_left ((Real.sqrt_le_sqrt hq').trans_eq
      (Real.sqrt_sq (by positivity))) (by norm_num)
  apply normal_extension_of_real_screen N (t:=t) Nat.card_pos.ne' (dvd_refl _) hQ
  have hnon : 0 ≤ (kernelMass N:ℝ) := by exact_mod_cast kernelMass_nonneg N
  refine (mul_le_mul_of_nonneg_left hmass hnon).trans_lt ?_
  apply lt_of_mul_lt_mul_right _ (sqrt_nonneg ((r:ℕ):ℝ))
  rw [one_mul,mul_right_comm]
  exact (mul_le_mul_of_nonneg_right (kernel_bound _ hI) hw.le).trans_lt
    (hh.trans_le (Real.sqrt_le_sqrt (by exact_mod_cast hlow)))

theorem solvable_projective_extension {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] [Group.IsSolvable (G ⧸ N)]
    (e : N ≃* PSL(n,K)) (hn : 3≤n) (hq : 3≤Nat.card K)
    (hsize : 2^99 ≤ Nat.card K^(n-1))
    (hquot : Nat.card (G ⧸ N) ≤ bits (Nat.card K) n ^ 2) :
    CosetIndexRepetition G := by
  obtain ⟨hI,hN⟩ := projective_data e hn
  let m := bits (Nat.card K) n
  have hpos : Nat.card K^(n-1) ≠ 0 := pow_ne_zero _ (by omega)
  have hm : 100 ≤ m := Nat.succ_le_succ ((Nat.le_log2 hpos).mpr hsize)
  have hu : Nat.card K^(n-1)<2^m := Nat.lt_log2_self
  have hlow : 2^(m-1) ≤ Nat.card K^(n-1) := Nat.log2_self_le hpos
  have hc := projective_count hn hq hN (by omega : 65 ≤ m) hu
  exact solvable_degree_extension N hI hm hlow hc hquot

#print axioms solvable_degree_extension
#print axioms repetition_degree_extension
#print axioms solvable_projective_extension
end HS.AlmostSimple.FieldRankOne
