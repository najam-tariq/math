module

public import Witness.BinaryMassSmall
public import Witness.BinaryMassLarge
public import Witness.BinaryRange

set_option backward.privateInPublic true

@[expose] public section

open Real Finset
open scoped BigOperators MatrixGroups
namespace HS.AlmostSimple.BinaryMass
noncomputable section

private theorem margin {x e : ℝ}
    (h : (33≤x ∧ e=12) ∨ (65≤x ∧ e=21)) :
    e*log 2 + 25/24 * (√(1024+x*(x+1)/10)-32) + log 2 < (x-1)*log 2 / 2 := by
  have hpos : 0 < x-3-2*e := by rcases h with h|h <;> linarith
  have hs : √(1024+x*(x+1)/10) < 32+(x-3-2*e)*207/625 := by
    rw [Real.sqrt_lt' (by linarith)]
    rcases h with ⟨hx,rfl⟩|⟨hx,rfl⟩
    · nlinarith [sq_nonneg (x-33)]
    · nlinarith [sq_nonneg (x-65)]
  have hl : 69/100 < log 2 := by linarith [Real.log_two_gt_d9]
  linarith [mul_lt_mul_of_pos_left hl hpos]

theorem weighted_prime_product (r n e : ℕ) (hn : 1≤n)
    {w : ℝ} (hw : 0<w)
    (hmargin : (e:ℝ)*log 2 + 25/24 * (√(1024+n*((n:ℝ)+1)/10)-32) + log w <
      ((n:ℝ)-1)*log 2 / 2)
    (hc : 20*(largePrimes r).card ≤ n*(n+1))
    (hu : (∏ p∈smallPrimes r, factor p) ≤ (2:ℝ)^e) :
    (∏ p∈r.primeFactors, factor p) * w < √((2:ℝ)^(n-1)) := by
  have fp (p) (hp : p∈r.primeFactors) : 0 < factor p :=
    zero_lt_one.trans_le (one_le_factor (Nat.mem_primeFactors.mp hp).1.two_le)
  have hp : 0 < ∏ p∈r.primeFactors, factor p := prod_pos fp
  have hs : 0 < ∏ p∈smallPrimes r, factor p := prod_pos fun p h => fp p (mem_filter.mp h).1
  have hb : 0 < ∏ p∈largePrimes r, factor p := prod_pos fun p h => fp p (mem_filter.mp h).1
  have he : (∏ p∈r.primeFactors, factor p) =
      (∏ p∈smallPrimes r, factor p) * (∏ p∈largePrimes r, factor p) := by
    rw [mul_comm]
    exact (prod_filter_mul_prod_filter_not r.primeFactors (fun p => 1024≤p) factor).symm
  have hsmall : log (∏ p∈smallPrimes r, factor p) ≤ e * log 2 := by
    rw [←Real.log_pow]
    exact Real.log_le_log hs hu
  apply (Real.log_lt_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul hp.ne' hw.ne',he,Real.log_mul hs.ne' hb.ne',
    Real.log_sqrt (by positivity),Real.log_pow,Nat.cast_sub (by omega : 1≤n),Nat.cast_one]
  exact (add_le_add_left (add_le_add hsmall (count_log r n hc)) _).trans_lt hmargin

theorem prime_product_bound (r n e : ℕ) (hn : 1≤n)
    (hh : (33≤(n:ℝ) ∧ (e:ℝ)=12) ∨ (65≤(n:ℝ) ∧ (e:ℝ)=21))
    (hc : 20*(largePrimes r).card ≤ n*(n+1))
    (hu : (∏ p∈smallPrimes r, factor p) ≤ (2:ℝ)^e) :
    (∏ p∈r.primeFactors, factor p) * 2 < √((2:ℝ)^(n-1)) :=
  weighted_prime_product r n e hn (by norm_num) (margin hh) hc hu

theorem strict_product (n : ℕ) (hn : 33≤n) :
    (∏ p∈(size n).primeFactors, factor p) * 2 < √((2:ℝ)^(n-1)) := by
  let e : ℕ := if n≤64 then 12 else 21
  have hh : (33≤(n:ℝ) ∧ (e:ℝ)=12) ∨ (65≤(n:ℝ) ∧ (e:ℝ)=21) := by
    unfold e
    split
    · left; exact ⟨by exact_mod_cast hn, by norm_num⟩
    · right; exact ⟨by exact_mod_cast (show 65≤n by omega), by norm_num⟩
  exact prime_product_bound _ n e (by omega) hh (big_count n) (small_le n)

theorem high_extension {G : Type} [Group G] [Finite G] {n : ℕ} (N : Subgroup G) [N.Normal]
    (hn : 33≤n) (e : N ≃* PSL(n,ZMod 2))
    (hC : ∀ g : G, (∀ a : N, Commute g (a:G)) → g=1) : CosetIndexRepetition G := by
  have h3 : 3≤n := by omega
  have hcard : Nat.card N = size n := by
    rw [Nat.card_congr (e.trans (binaryPslEquivSL (by omega))).toEquiv,binarySl_card]
    rfl
  have hb := kernel_bound _ (BinaryGeometry.proper_index N h3 e)
  rw [hcard,Nat.cast_pow,Nat.cast_ofNat] at hb
  have hprod := strict_product n hn
  have hhalf : (kernelMass N:ℝ)*2<1 := by
    apply lt_of_mul_lt_mul_right _ (by positivity : 0 ≤ √((2:ℝ)^(n-1)))
    rw [one_mul,mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hb (by norm_num : (0:ℝ)≤2)).trans_lt hprod
  have hd := BinaryGeometry.quotient_dvd_two N h3 e hC
  have hQ : CosetIndexRepetition (G ⧸ N) :=
    cosetIndexRepetition_of_card_dvd_prime_power Nat.prime_two (k:=1) (by simpa using hd)
  apply normal_extension_of_real_screen N (t:=2) (by decide) hd hQ
  rw [show quotientMassBound 2=3/2 by decide +kernel]
  push_cast
  linarith

/-- Every self-centralizing extension with binary projective linear
socle in dimension at least three has index repetition. -/
theorem binary_all {G : Type} [Group G] [Finite G] {n : ℕ} (N : Subgroup G) [N.Normal]
    (hn : 3≤n) (e : N ≃* PSL(n,ZMod 2))
    (hC : ∀ g : G, (∀ a : N, Commute g (a:G)) → g=1) : CosetIndexRepetition G := by
  rcases le_or_gt n 32 with h|h
  · exact BinaryGeometry.binary_three_to_thirty_two N hn h e hC
  · exact high_extension N h e hC

#print axioms strict_product
#print axioms high_extension
#print axioms binary_all

end
end HS.AlmostSimple.BinaryMass
