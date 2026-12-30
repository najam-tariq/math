module

public import Witness.ProjectiveFieldOrder
public import Witness.BinaryMassAll

set_option backward.privateInPublic true

@[expose] public section

open Matrix Finset
open scoped MatrixGroups
namespace HS.AlmostSimple.FieldRankOne

open BinaryMass
variable {n p k : ℕ}

theorem prime_power_rating (hp : p.Prime) (k : ℕ) : quotientMassBound (p^k) ≤ 2 := by
  have ht := pow_ne_zero k hp.ne_zero
  rw [quotientMassBound,dif_neg ht]
  apply (sup'_le_iff _ _).mpr
  intro v hv
  obtain ⟨i,hik,rfl⟩ := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mem_divisors hv)
  have hs : smallDivisors (p^k) (p^i) ⊆ (p^i).divisors := by
    intro d hd
    obtain ⟨hd,hl⟩ := mem_filter.mp hd
    obtain ⟨j,_,rfl⟩ := (Nat.dvd_prime_pow hp).mp (Nat.dvd_of_mem_divisors hd)
    exact Nat.mem_divisors.mpr ⟨pow_dvd_pow p ((Nat.pow_le_pow_iff_right hp.one_lt).mp hl),
      pow_ne_zero i hp.ne_zero⟩
  have hm : (∑ j ∈ range (i+1), p^j) ≤ 2*p^i := by
    clear hs hv hik
    induction i with
    | zero => simp
    | succ i ih =>
      rw [sum_range_succ,pow_succ]
      nlinarith [hp.two_le, Nat.mul_le_mul_left (p^i) hp.two_le]
  have hb : (smallDivisors (p^k) (p^i)).sum id ≤ 2*p^i := by
    refine (Finset.sum_le_sum_of_subset hs).trans ?_
    rw [Nat.sum_divisors_prime_pow hp]
    exact hm
  unfold divisorRating divisorSum
  apply (div_le_iff₀ (by exact_mod_cast pow_pos hp.pos i)).mpr
  exact_mod_cast hb

private theorem large_envelope {q r : ℕ} (hn : 3≤n) (hq : 3≤q)
    (hr : r ∣ linearSize q n) (hsize : 2^64 ≤ q^(n-1)) :
    (∏ p∈r.primeFactors, factor p) * 2 < Real.sqrt ((q^(n-1):ℕ):ℝ) := by
  let m := (q^(n-1)).log2+1
  have hpos : q^(n-1) ≠ 0 := pow_ne_zero _ (by omega)
  have hm : 65 ≤ m := Nat.succ_le_succ ((Nat.le_log2 hpos).mpr hsize)
  have hu : q^(n-1)<2^m := Nat.lt_log2_self
  have hlow : 2^(m-1) ≤ q^(n-1) := Nat.log2_self_le hpos
  have hh : (65:ℝ) ≤ m := by exact_mod_cast hm
  have hc := projective_count hn hq hr hm hu
  refine (prime_product_bound r m 21 (by omega) (Or.inr ⟨hh,by norm_num⟩)
    hc (small_general r)).trans_le ?_
  apply Real.sqrt_le_sqrt
  exact_mod_cast hlow

variable {K : Type} [Field K] [Finite K]

theorem projective_data {X : Type} [Group X] (e : X ≃* PSL(n,K)) (hn : 3≤n) :
    (∀ H : Subgroup X, H≠⊤ → Nat.card K^(n-1) ≤ H.index) ∧
      Nat.card X ∣ linearSize (Nat.card K) n := by
  have hI (H : Subgroup X) (hH : H≠⊤) : Nat.card K^(n-1) ≤ H.index := by
    have he := H.index_map_equiv e
    have h' : H.map e.toMonoidHom≠⊤ := by
      intro hh
      exact hH (Subgroup.index_eq_one.mp (he.symm.trans (Subgroup.index_eq_one.mpr hh)))
    rw [←he]
    exact projective_index hn _ h'
  have hN : Nat.card X ∣ linearSize (Nat.card K) n := by
    rw [Nat.card_congr e.toEquiv]
    exact projective_card_dvd K n
  exact ⟨hI,hN⟩

theorem large_projective_extension {G : Type} [Group G] [Finite G]
    (N : Subgroup G) [N.Normal] (e : N ≃* PSL(n,K)) (hn : 3≤n) (hq : 3≤Nat.card K)
    (hsize : 2^64 ≤ Nat.card K^(n-1)) (hp : p.Prime) (hd : Nat.card (G ⧸ N) ∣ p^k) :
    CosetIndexRepetition G := by
  obtain ⟨hI,hN⟩ := projective_data e hn
  have hu := large_envelope hn hq hN hsize
  have hb := kernel_bound _ hI
  have ht : (kernelMass N:ℝ)*2<1 := by
    apply lt_of_mul_lt_mul_right _ (Real.sqrt_nonneg (((Nat.card K)^(n-1):ℕ):ℝ))
    rw [one_mul,mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hb (by norm_num : (0:ℝ)≤2)).trans_lt hu
  refine normal_extension N (pow_ne_zero k hp.ne_zero) hd
    (cosetIndexRepetition_of_card_dvd_prime_power hp hd) ?_
  exact (mul_le_mul_of_nonneg_left (prime_power_rating hp k) (kernelMass_nonneg N)).trans_lt
    (by exact_mod_cast ht)

theorem large_projective_repetition (hn : 3≤n) (hq : 3≤Nat.card K)
    (hsize : 2^64 ≤ Nat.card K^(n-1)) : CosetIndexRepetition (PSL(n,K)) :=
  large_projective_extension (k:=0) ⊤ Subgroup.topEquiv hn hq hsize Nat.prime_two (by
    change (⊤ : Subgroup (PSL(n,K))).index ∣ 2^0
    rw [Subgroup.index_eq_one.mpr rfl]
    exact one_dvd _)

#print axioms prime_power_rating
#print axioms large_projective_extension
#print axioms large_projective_repetition
end HS.AlmostSimple.FieldRankOne
