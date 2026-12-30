module

public import Witness.BinaryMassEuler

@[expose] public section

open Real Finset
open scoped BigOperators MatrixGroups
namespace HS.AlmostSimple.BinaryMass
noncomputable section

def part (q : ℕ) : ℕ → ℕ
  | 0 => 1
  | n+1 => part q n * (q^(n+1)-1)

theorem part_pos {q : ℕ} (hq : 1<q) (n : ℕ) : 0 < part q n := by
  induction n with
  | zero => exact Nat.one_pos
  | succ n ih =>
    rw [part]
    exact Nat.mul_pos ih (Nat.sub_pos_of_lt (one_lt_pow₀ hq (by omega)))

theorem part_dvd (q : ℕ) {n m : ℕ} (h : n ≤ m) : part q n ∣ part q m := by
  induction m, h using Nat.le_induction with
  | base => exact dvd_refl _
  | succ m _ ih => rw [part]; exact dvd_mul_of_dvd_left ih _

theorem part_sq (q : ℕ) (n : ℕ) : part q n ^ 2 ≤ q^(n*(n+1)) := by
  induction n with
  | zero => simp [part]
  | succ n ih =>
    rw [part,mul_pow,show (n+1)*(n+1+1)=n*(n+1)+(n+1)*2 by ring,pow_add _ (n*(n+1)),pow_mul _ (n+1)]
    exact Nat.mul_le_mul ih (Nat.pow_le_pow_left (Nat.sub_le _ _) _)

def linearSize (q n : ℕ) := ∏ i : Fin n, (q^n-q^i.val)

theorem linearSize_eq (q n : ℕ) : linearSize q n = (q^(∑ i ∈ range n, i)) * part q n := by
  unfold linearSize
  rw [Fin.prod_univ_eq_prod_range (fun i => q^n-q^i)]
  induction n with
  | zero => simp [part]
  | succ n ih =>
    rw [Finset.prod_range_succ',Finset.sum_range_succ,part,pow_add _ (∑ i ∈ range n, i)]
    have he (i : ℕ) : q^(n+1)-q^(i+1)=(q^n-q^i)*q := by
      rw [pow_succ,pow_succ,Nat.sub_mul]
    simp_rw [he]
    rw [prod_mul_distrib,ih,prod_const,card_range,pow_zero]
    ring

abbrev oddPart := part 2
abbrev size := linearSize 2

theorem size_eq (n : ℕ) : size n = (2^(∑ i ∈ range n, i)) * oddPart n :=
  linearSize_eq 2 n

theorem oddPart_dvd {n m : ℕ} (h : n ≤ m) : oddPart n ∣ oddPart m := part_dvd 2 h

theorem prime_cases {n p : ℕ} (hp : p∈(size n).primeFactors) :
    p=2 ∨ p ∣ oddPart n := by
  obtain ⟨h,hd,_⟩ := Nat.mem_primeFactors.mp hp
  rw [size_eq] at hd
  exact (h.dvd_mul.mp hd).imp_left (fun he =>
    (Nat.prime_dvd_prime_iff_eq h Nat.prime_two).mp (h.dvd_of_dvd_pow he))

def largePrimes (r : ℕ) := r.primeFactors.filter (fun p => 1024≤p)
abbrev big (n : ℕ) := largePrimes (size n)
def smallPrimes (r : ℕ) := r.primeFactors.filter (fun p => ¬1024≤p)
abbrev small (n : ℕ) := smallPrimes (size n)

theorem big_spec {p n : ℕ} (hp : p∈largePrimes n) : 1024 ≤ p ∧ p%2=1 := by
  obtain ⟨h,hp⟩ := mem_filter.mp hp
  have hh := (Nat.mem_primeFactors.mp h).1
  have := hh.eq_two_or_odd
  exact ⟨hp,by omega⟩

theorem big_count (n : ℕ) : 20*(big n).card ≤ n*(n+1) := by
  have hs : big n ⊆ (oddPart n).primeFactors := by
    intro p hp
    obtain ⟨h,hp⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(Nat.mem_primeFactors.mp h).1,
      (prime_cases h).resolve_left (by omega),(part_pos (q:=2) (by decide) _).ne'⟩
  have hd : (∏ p ∈ big n, p) ∣ oddPart n :=
    (prod_dvd_prod_of_subset _ _ (fun i => i) hs).trans (Nat.prod_primeFactors_dvd _)
  have hb : 1024^(big n).card ≤ oddPart n := by
    refine le_trans ?_ (Nat.le_of_dvd (part_pos (q:=2) (by decide) n) hd)
    simpa only [prod_const] using (Finset.prod_le_prod' (s:=big n)
      (f:=fun _ => 1024) (g:=fun p => p) (fun _ h => (big_spec h).1))
  apply (Nat.pow_le_pow_iff_right (by decide : (1:ℕ)<2)).mp
  rw [show 20*(big n).card=10*(big n).card*2 by ring,pow_mul,pow_mul]
  exact (Nat.pow_le_pow_left hb 2).trans (part_sq 2 n)

#print axioms size_eq
#print axioms big_count

end
end HS.AlmostSimple.BinaryMass
