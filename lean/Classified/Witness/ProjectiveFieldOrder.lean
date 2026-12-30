module

public import Witness.BinaryMassOrder
public import Witness.ProjectiveFieldIndex

@[expose] public section

open Matrix Finset
open scoped MatrixGroups
namespace HS.AlmostSimple.FieldRankOne

open BinaryMass
variable {n q r : ℕ}

/-- The group order divides that of the ambient general linear group. -/
theorem projective_card_dvd (K : Type*) [Field K] [Finite K] (n : ℕ) :
    Nat.card (PSL(n,K)) ∣ linearSize (Nat.card K) n := by
  classical
  letI := Fintype.ofFinite K
  have h : Nat.card (SL(n,K)) ∣ Nat.card (GL (Fin n) K) :=
    Subgroup.card_dvd_of_injective SpecialLinearGroup.toGL SpecialLinearGroup.toGL_injective
  rw [Matrix.card_GL_field,←Nat.card_eq_fintype_card] at h
  exact (Subgroup.center (SL(n,K))).card_quotient_dvd_card.trans h

theorem large_power (hq : 1<q) (hr : r ∣ linearSize q n) :
    2^(20*(largePrimes r).card) ≤ q^(n*(n+1)+2) := by
  let b := q * part q n
  have hb : 0<b := Nat.mul_pos (by omega) (part_pos hq n)
  have hs : largePrimes r ⊆ b.primeFactors := by
    intro p hp
    obtain ⟨h,_⟩ := mem_filter.mp hp
    obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp h
    refine Nat.mem_primeFactors.mpr ⟨hpr,?_,hb.ne'⟩
    have ht := hd.trans hr
    rw [linearSize_eq] at ht
    rcases hpr.dvd_mul.mp ht with hx|hx
    · exact dvd_mul_of_dvd_left (hpr.dvd_of_dvd_pow hx) _
    · exact dvd_mul_of_dvd_right hx _
  have hd : (∏ p ∈ largePrimes r, p) ∣ b :=
    (prod_dvd_prod_of_subset _ _ (fun i => i) hs).trans (Nat.prod_primeFactors_dvd _)
  have hu : 1024^(largePrimes r).card ≤ b := by
    refine le_trans ?_ (Nat.le_of_dvd hb hd)
    simpa only [prod_const] using (Finset.prod_le_prod' (s:=largePrimes r)
      (f:=fun _ => 1024) (g:=fun p => p) (fun _ h => (big_spec h).1))
  rw [show 20*(largePrimes r).card=10*(largePrimes r).card*2 by ring,pow_mul,pow_mul]
  refine (Nat.pow_le_pow_left hu 2).trans ?_
  rw [show b=q*part q n from rfl,mul_pow,pow_add,mul_comm]
  exact Nat.mul_le_mul_right _ (part_sq q n)

private theorem scale_dimension {m : ℕ} (hn : 3≤n) (hq : 3≤q) (hm : 65 ≤ m)
    (hu : q^(n-1)<2^m) : n*(n+1)+2 ≤ (n-1)*(m+1) := by
  have he : 3*(n-1) ≤ m*2 := by
    apply (Nat.pow_le_pow_iff_right (by decide : (1:ℕ)<2)).mp
    calc
      _ = ((2:ℕ)^3)^(n-1) := pow_mul _ _ _
      _ ≤ (q^2)^(n-1) := Nat.pow_le_pow_left
        ((by decide : (2:ℕ)^3 ≤ 3^2).trans (Nat.pow_le_pow_left hq _)) _
      _ = (q^(n-1))^2 := by rw [←pow_mul,←pow_mul,mul_comm 2]
      _ ≤ (2^m)^2 := Nat.pow_le_pow_left hu.le _
      _ = _ := (pow_mul _ _ _).symm
  have hnm : n+5 ≤ m := by omega
  rw [Nat.sub_mul,one_mul]
  exact Nat.le_sub_of_add_le (by nlinarith)

theorem projective_count (hn : 3≤n) (hq : 3≤q)
    (hr : r ∣ linearSize q n) {m : ℕ} (hm : 65 ≤ m) (hu : q^(n-1)<2^m) :
    20*(largePrimes r).card ≤ m*(m+1) := by
  apply (Nat.pow_le_pow_iff_right (by decide : (1:ℕ)<2)).mp
  calc
    _ ≤ q^(n*(n+1)+2) := large_power (by omega) hr
    _ ≤ q^((n-1)*(m+1)) := Nat.pow_le_pow_right (by omega) (scale_dimension hn hq hm hu)
    _ ≤ (2^m)^(m+1) := by rw [pow_mul]; exact Nat.pow_le_pow_left hu.le _
    _ = _ := (pow_mul _ _ _).symm

#print axioms projective_card_dvd
#print axioms projective_count
end HS.AlmostSimple.FieldRankOne
