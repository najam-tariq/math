module

public import Witness.BinaryUniformExtension

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise
namespace HS.AlmostSimple.BinaryGeometry

open BinaryRankOne
variable {n : ℕ}

/-- A balanced sum of complementary divisors. Depth k visits 2^k indices. -/
def prefixSum (s : ℕ) : ℕ → ℕ → ℕ
  | 0, a => if a ∣ s then s/a else 0
  | k+1, a => prefixSum s k a + prefixSum s k (a+2^k)

theorem prefixSum_eq (s k a : ℕ) :
    prefixSum s k a = ∑ i ∈ Finset.range (2^k), if a+i ∣ s then s/(a+i) else 0 := by
  induction k generalizing a with
  | zero => simp [prefixSum]
  | succ k ih =>
    rw [prefixSum,ih,ih,pow_succ,mul_two,Finset.sum_range_add]
    simp only [add_assoc]

/-- A small initial segment suffices: the remaining omitted terms are positive. -/
theorem complement_le (s m k : ℕ) (hs : 0<s) (hk : 2^k ≤ m) :
    (s.divisors.filter (fun d => d*m ≤ s)).sum id + prefixSum s k 0 ≤ s.divisors.sum id := by
  let D := (Finset.range (2^k)).filter (fun i => i ∣ s)
  let E := s.divisors.filter (fun d => ¬ d*m ≤ s)
  have dv (i) (hi : i∈D) : i ∣ s := (Finset.mem_filter.mp hi).2
  have pos (i) (hi : i∈D) : 0 < s/i := by
    have he := Nat.div_mul_cancel (dv i hi)
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,zero_mul] at he
    omega
  have hi : Set.InjOn (fun i => s/i) (↑D : Set ℕ) := by
    intro i h j h' he
    have h1 := Nat.div_mul_cancel (dv i h)
    change s/i=s/j at he
    rw [he] at h1
    exact Nat.eq_of_mul_eq_mul_left (pos j h') (h1.trans (Nat.div_mul_cancel (dv j h')).symm)
  have hx : D.image (fun i => s/i) ⊆ E := by
    intro d hd
    obtain ⟨i,h,rfl⟩ := Finset.mem_image.mp hd
    have hlt := (Finset.mem_range.mp (Finset.mem_filter.mp h).1).trans_le hk
    exact Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (dv i h),hs.ne'⟩,
      not_le.mpr ((Nat.div_mul_cancel (dv i h)).symm.trans_lt (Nat.mul_lt_mul_of_pos_left hlt (pos i h)))⟩
  have hb : prefixSum s k 0 ≤ E.sum id := by
    rw [prefixSum_eq]
    simp only [zero_add,←Finset.sum_filter]
    have hl := Finset.sum_le_sum_of_subset (f:=id) hx
    rw [Finset.sum_image hi] at hl
    exact hl
  exact (Nat.add_le_add_left hb _).trans_eq (Finset.sum_filter_add_sum_filter_not _ _ _)

def fastSigma : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p,e)::fs => ((p^(e+1)-1)/(p-1)) * fastSigma fs

theorem sigma_eq {fs : List (ℕ × ℕ)} (hp : ∀ f∈fs, f.1.Prime) :
    factorSigma fs = fastSigma fs := by
  induction fs with
  | nil => rfl
  | cons pe fs ih =>
    obtain ⟨p,e⟩ := pe
    have ht : p.Prime := hp (p,e) (by simp)
    rw [factorSigma,fastSigma,ih (fun f hf => hp f (List.mem_cons_of_mem _ hf)),
      ←geom_sum_mul_of_one_le ht.one_le, Nat.mul_div_cancel _ (Nat.sub_pos_of_lt ht.one_lt)]

def trialBlock (p : ℕ) : ℕ → ℕ → Bool
  | 0, a => decide (a > Nat.sqrt p ∨ ¬ a ∣ p)
  | k+1, a => trialBlock p k a && trialBlock p k (a+2^k)

theorem trialBlock_spec (p k a : ℕ) (h : trialBlock p k a = true)
    (m : ℕ) (hl : a ≤ m) (hr : m < a+2^k) (hm : m ≤ Nat.sqrt p) : ¬ m ∣ p := by
  induction k generalizing a with
  | zero =>
    rw [pow_zero] at hr
    obtain rfl : a=m := by omega
    exact (of_decide_eq_true h : a > Nat.sqrt p ∨ ¬ a ∣ p).resolve_left (not_lt.mpr hm)
  | succ k ih =>
    rw [trialBlock,Bool.and_eq_true] at h
    rw [pow_succ,mul_two] at hr
    rcases lt_or_ge m (a+2^k) with h'|h'
    · exact ih a h.1 hl h'
    · exact ih _ h.2 h' (by omega)

def fastPrime (p : ℕ) : Bool :=
  decide (2≤p) && trialBlock p ((Nat.sqrt p).log2+1) 2

theorem fastPrime_sound (p : ℕ) (h : fastPrime p=true) : p.Prime := by
  rw [fastPrime,Bool.and_eq_true] at h
  obtain ⟨h1,h2⟩ := h
  refine Nat.prime_def_le_sqrt.mpr ⟨of_decide_eq_true h1,fun m hl hu =>
    trialBlock_spec _ _ _ h2 m hl ?_ hu⟩
  have := Nat.lt_log2_self (n:=Nat.sqrt p)
  omega

def PrefixCheck (n k : ℕ) (fs : List (ℕ × ℕ)) : Prop :=
  (fs.all (fun pe => fastPrime pe.1) = true) ∧
  (∏ i : Fin n, ((2:ℕ)^n-2^i.val)) = factorValue fs ∧
  2^k ≤ 2^(n-1) ∧ 3*fastSigma fs < 2*factorValue fs + 3*prefixSum (factorValue fs) k 0

instance (n k : ℕ) (fs : List (ℕ × ℕ)) : Decidable (PrefixCheck n k fs) := by
  unfold PrefixCheck
  infer_instance

theorem prefix_extension {G : Type} [Group G] [Finite G] (N : Subgroup G) [N.Normal]
    (hn : 3≤n) (e : N ≃* PSL(n,ZMod 2))
    (hC : ∀ g : G, (∀ a : N, Commute g (a:G)) → g=1)
    {k : ℕ} {fs : List (ℕ × ℕ)} (h : PrefixCheck n k fs) : CosetIndexRepetition G := by
  obtain ⟨hp,ho,hk,ht⟩ := h
  have hprime : ∀ pe∈fs, pe.1.Prime := fun pe he => fastPrime_sound _ (List.all_eq_true.mp hp pe he)
  have hcard : Nat.card N = factorValue fs := by
    rw [Nat.card_congr (e.trans (binaryPslEquivSL (by omega))).toEquiv,binarySl_card,ho]
  have hs := factorValue_pos hprime
  have hb := complement_le _ _ _ hs hk
  have hu := factorDivisors_sum_le fs
  rw [factorDivisors_correct hprime,sigma_eq hprime] at hu
  have hl : 3*((factorValue fs).divisors.filter (fun d => d*2^(n-1) ≤ factorValue fs)).sum id
      < 2*factorValue fs := by omega
  have hm := kernelMass_le_divisor_tail (X:=N) _ (proper_index N hn e)
  rw [hcard,←Nat.cast_sum] at hm
  have hd := quotient_dvd_two N hn e hC
  have hQ : CosetIndexRepetition (G ⧸ N) :=
    cosetIndexRepetition_of_card_dvd_prime_power Nat.prime_two (k:=1) (by simpa using hd)
  apply normal_extension N (t:=2) (by decide) hd hQ
  rw [show quotientMassBound 2 = 3/2 by decide +kernel]
  apply (mul_le_mul_of_nonneg_right hm (by norm_num : (0:ℚ) ≤ 3/2)).trans_lt
  rw [div_mul_eq_mul_div,div_lt_one (by exact_mod_cast hs),←mul_div_assoc,div_lt_iff₀ (by norm_num)]
  rw [mul_comm _ (3:ℚ),mul_comm _ (2:ℚ)]
  exact_mod_cast hl

#print axioms prefix_extension
#print axioms complement_le

end HS.AlmostSimple.BinaryGeometry
