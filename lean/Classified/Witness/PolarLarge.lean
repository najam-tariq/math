module

public import Witness.PolarCoverage

set_option backward.privateInPublic true

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Polar
noncomputable section

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : Form K V)

open BinaryMass FieldRankOne FieldGeometry Real Finset

private theorem allowance {x : ℝ} (hx : 100≤x) :
    21*log 2 + 25/24 * (√(1024+x*(x+1)/10)-32) + log (2*√x) < (x-1)*log 2 / 2 := by
  have hpos : 0 < x := by linarith
  have ht := Real.log_le_sub_one_of_pos (show 0 < x/128 by positivity)
  rw [Real.log_div hpos.ne' (by norm_num),show (128:ℝ)=2^7 by norm_num,Real.log_pow] at ht
  push_cast at ht
  have hs : √(1024+x*(x+1)/10) < 32+24/25*((x-52)*69/200-x/256) := by
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith [sq_nonneg (x-100)]
  have hl : 69/100 < log 2 := by linarith [Real.log_two_gt_d9]
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_sqrt hpos.le]
  linarith [mul_lt_mul_of_pos_left hl (show 0<x-52 by linarith)]

variable {q n m r d p f : ℕ} {X : Type} [Group X] [Finite X]

private theorem count (hn : 4≤n) (hq : 3≤q) (hr : r ∣ linearSize q n)
    (hm : 100 ≤ m) (hu : q^(n-2)<2^m) :
    20*(largePrimes r).card ≤ m*(m+1) := by
  have he : 3*(n-2) ≤ m*2 := by
    apply (Nat.pow_le_pow_iff_right (by decide : (1:ℕ)<2)).mp
    calc
      _ = ((2:ℕ)^3)^(n-2) := pow_mul _ _ _
      _ ≤ (q^2)^(n-2) := Nat.pow_le_pow_left
        ((by decide : (2:ℕ)^3 ≤ 3^2).trans (Nat.pow_le_pow_left hq _)) _
      _ = (q^(n-2))^2 := by rw [←pow_mul,←pow_mul,mul_comm 2]
      _ ≤ (2^m)^2 := Nat.pow_le_pow_left hu.le _
      _ = _ := (pow_mul _ _ _).symm
  have hnm : n+8 ≤ m := by omega
  have hx : n*(n+1)+2 ≤ (n-2)*(m+1) := by
    refine le_trans ?_ (Nat.mul_le_mul_left (n-2) (show n+9 ≤ m+1 by omega))
    rw [Nat.sub_mul]
    exact Nat.le_sub_of_add_le (by nlinarith)
  apply (Nat.pow_le_pow_iff_right (by decide : (1:ℕ)<2)).mp
  calc
    _ ≤ q^(n*(n+1)+2) := large_power (by omega) hr
    _ ≤ q^((n-2)*(m+1)) := Nat.pow_le_pow_right (by omega) hx
    _ ≤ (2^m)^(m+1) := by rw [pow_mul]; exact Nat.pow_le_pow_left hu.le _
    _ = _ := (pow_mul _ _ _).symm

theorem large_weight {w : ℕ} (hw : 0<w) (ho : Nat.card X ∣ Polar.size q d) (hi : IndexBound X d q w)
    (hd : 2≤d) (hp : p.Prime) (hfield : 3≤q) (hq : q=p^f)
    (hs : 2^99 ≤ q^(2*d-2)) : kernelMass X * quotientMassBound (2*f) < 1 := by
  let m := (q^(2*d-2)).log2+1
  have hn : q^(2*d-2)≠0 := pow_ne_zero _ (by omega)
  have hm : 100 ≤ m := Nat.succ_le_succ ((Nat.le_log2 hn).mpr hs)
  have hm' : (100:ℝ) ≤ m := by exact_mod_cast hm
  have hf : 2*f ≤ m := by
    have hh : f*(2*d-2) ≤ (q^(2*d-2)).log2 := by
      apply (Nat.le_log2 hn).mpr
      rw [hq,←pow_mul]; exact Nat.pow_le_pow_left hp.two_le _
    have := Nat.mul_le_mul_left f (by omega : 2 ≤ 2*d-2)
    unfold m
    omega
  have hl : 2^(m-1) ≤ q^(2*d-2)*w :=
    (Nat.log2_self_le hn).trans (Nat.le_mul_of_pos_right _ hw)
  have hc := count (by omega : 4≤2*d) hfield (ho.trans (size_dvd_linear q d)) hm Nat.lt_log2_self
  have wh : (0:ℝ)<2*√(m:ℝ) := by
    have : (0:ℝ) < m := by linarith
    positivity
  have hw := weighted_prime_product (Nat.card X) m 21 (by omega) wh
    (by push_cast; exact allowance hm') hc (small_general _)
  apply from_estimate hi wh.le
  · exact (rat_quotientMassBound_le_real_sqrt _).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hf)) (by norm_num))
  exact hw.trans_le (Real.sqrt_le_sqrt (by exact_mod_cast hl))

theorem large (ho : Nat.card X ∣ Polar.size q d) (hi : IndexBound X d q p)
    (hd : 2≤d) (hp : p.Prime) (hfield : 3≤q) (hq : q=p^f)
    (hs : 2^99 ≤ q^(2*d-2)) : kernelMass X * quotientMassBound (2*f) < 1 :=
  large_weight hp.pos ho hi hd hp hfield hq hs

#print axioms large

end
end HS.AlmostSimple.Polar
