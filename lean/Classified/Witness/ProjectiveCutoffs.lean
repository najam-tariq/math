module

public import Witness.ProjectiveResidual

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators Pointwise commutatorElement
namespace HS.AlmostSimple.FieldGeometry

open FieldRankOne
variable {K : Type} [Field K] {n : ℕ}

open BinaryMass
def floorQ (n : ℕ) : ℕ :=
  match n with
  | 3 => 3200
  | 4 => 240
  | 5 => 70
  | 6 => 34
  | 7 => 21
  | 8 => 15
  | 9 => 12
  | 10 => 10
  | 11 => 9
  | 12 => 8
  | 13 => 7
  | 14 => 6
  | 15 | 16 => 5
  | _ => if n<23 then 4 else 3

set_option maxRecDepth 8000 in
theorem cut_checks : ∀ i : Fin 64, 3 ≤ i.val →
    (Test i.val (floorQ i.val) 6 32 208 ∨ Test i.val (floorQ i.val) 6 96 962) := by
  decide +kernel

theorem cut_prime : Test 3 780 2 32 208 := by decide +kernel

theorem small_dimension {q : ℕ} (hq : 3≤q) (hs : q^(n-1)<2^99) : n<64 := by
  by_contra! h
  have hb : 2^99 ≤ (3:ℕ)^63 := by decide +kernel
  exact hs.not_ge (hb.trans ((Nat.pow_le_pow_left hq 63).trans
    (Nat.pow_le_pow_right (by omega) (by omega))))

theorem cover_outer {q p f : ℕ} (hn : 3≤n) (hp : p.Prime)
    (hq : q=p^f) (hs : q^(n-1)<2^99) :
    Nat.gcd n (q-1)*f < 148 := by
  have hm : f*(n-1)<99 := by
    apply (Nat.pow_lt_pow_iff_right (by decide : (1:ℕ)<2)).mp
    rw [hq,←pow_mul] at hs
    exact lt_of_le_of_lt (Nat.pow_le_pow_left hp.two_le _) hs
  have hf := Nat.mul_le_mul_left f hn
  have hle := Nat.mul_le_mul_right f (Nat.gcd_le_left (q-1) (show 0<n by omega))
  rw [Nat.mul_sub,mul_one] at hm
  rw [mul_comm n f] at hle
  omega

variable [Finite K] {G : Type} [Group G] [Finite G] {p f : ℕ} [Fact p.Prime] [CharP K p]

theorem priced_extension {D k c w : ℕ} (N : Subgroup G) [N.Normal]
    (e : N ≃* PSL(n,K)) (hn : 3≤n) (hq : Nat.card K=p^f) (hf : 0<f)
    (hC : ∀ g : G, (∀ a : N, Commute g (a:G)) → g=1)
    (hc : Accept D k c) (hk : k≤10) (hw : 0<w)
    (hcap : quotientMassBound (outerSize n (Nat.card K) f) ≤ w)
    (ht : Test n (Nat.card K) w D c) : CosetIndexRepetition G := by
  let t := outerSize n (Nat.card K) f
  have ht0 : 0<t := Nat.mul_pos (Nat.mul_pos (by decide) (Nat.gcd_pos_of_pos_left _ (by omega))) hf
  letI := socle_solvable N e hn hC
  have hd := quotient_card_dvd_outer N hC
  rw [Nat.card_congr (outerAutCongr e).toEquiv,outer_exact hn hq] at hd
  obtain ⟨hi,ho⟩ := projective_data e hn
  have hb := kernel_bound _ hi
  have hu := envelope hc hk (Finite.one_lt_card_iff_nontrivial.mpr inferInstance) ho hw ht
  apply normal_extension_of_real_screen N (t:=t) ht0.ne' hd (cosetIndexRepetition_of_solvable _)
  have hnon : 0 ≤ (kernelMass N:ℝ) := by exact_mod_cast kernelMass_nonneg N
  refine (mul_le_mul_of_nonneg_left (show (quotientMassBound t:ℝ) ≤ w by exact_mod_cast hcap)
    hnon).trans_lt ?_
  apply lt_of_mul_lt_mul_right _ (Real.sqrt_nonneg ((Nat.card K^(n-1):ℕ):ℝ))
  rw [one_mul,mul_right_comm]
  exact (mul_le_mul_of_nonneg_right hb (by positivity)).trans_lt hu

theorem above_cut (N : Subgroup G) [N.Normal] (e : N ≃* PSL(n,K)) (hn : 3≤n)
    (hq : Nat.card K=p^f) (hf : 0<f) (hfield : 3≤Nat.card K)
    (hC : ∀ g : G, (∀ a : N, Commute g (a:G)) → g=1)
    (hs : Nat.card K^(n-1)<2^99) (h : floorQ n ≤ Nat.card K) : CosetIndexRepetition G := by
  have hcap : quotientMassBound (outerSize n (Nat.card K) f) ≤ (↑(6:ℕ):ℚ) := by
    rw [outerSize,mul_assoc,Nat.cast_ofNat]
    exact cap_six ⟨_,cover_outer hn Fact.out hq hs⟩
  rcases cut_checks ⟨n,small_dimension hfield hs⟩ hn with h1|h2
  · exact priced_extension N e hn hq hf hC price32 (by decide) (by decide) hcap (h1.mono h)
  · exact priced_extension N e hn hq hf hC price96 (by decide) (by decide) hcap (h2.mono h)

theorem above_prime_cut (N : Subgroup G) [N.Normal] (e : N ≃* PSL(3,K))
    (hq : Nat.card K=p^1) (h : 780≤Nat.card K)
    (hC : ∀ g : G, (∀ a : N, Commute g (a:G)) → g=1) : CosetIndexRepetition G := by
  have hcap : quotientMassBound (outerSize 3 (Nat.card K) 1) ≤ (↑(2:ℕ):ℚ) := by
    rw [outerSize,mul_one,Nat.cast_ofNat]
    exact cap_two _ (by have := Nat.gcd_le_left (Nat.card K-1) (by decide : 0<3); omega)
  exact priced_extension N e (by decide) hq (by decide) hC price32 (by decide)
    (by decide) hcap (cut_prime.mono h)

#print axioms cut_checks
#print axioms above_cut
#print axioms above_prime_cut

end HS.AlmostSimple.FieldGeometry
