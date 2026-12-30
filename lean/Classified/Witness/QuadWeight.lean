module

public import Witness.QuadMiddle
public import Witness.ProjectiveEnvelope

set_option backward.privateInPublic true

@[expose] public section

open Matrix
open scoped MatrixGroups BigOperators commutatorElement
namespace HS.AlmostSimple.Quadratic
noncomputable section

open FieldGeometry BinaryMass Finset Real

/-- The number of divisors of `t` is at most twice its integer square
root. -/
theorem card_divisors_le_two_mul_sqrt (t : Nat) :
    t.divisors.card ≤ 2 * Nat.sqrt t := by
  classical
  by_cases ht : t = 0
  · subst t
    simp
  set s := Nat.sqrt t with hs
  have hle : s * s ≤ t := Nat.sqrt_le t
  have hlt : t < (s + 1) * (s + 1) := Nat.lt_succ_sqrt t
  let A := t.divisors.filter (fun d => d ≤ s)
  let B := t.divisors.filter (fun d => s < d)
  have hsplit : t.divisors.card = A.card + B.card := by
    rw [← Finset.card_filter_add_card_filter_not (s := t.divisors) (p := fun d => d ≤ s)]
    congr 2
    ext d; simp only [B, Finset.mem_filter, not_le]
  have hA : A.card ≤ s := by
    have hsub : A ⊆ Finset.Icc 1 s := by
      intro d hd
      obtain ⟨hdiv, hds⟩ := Finset.mem_filter.mp hd
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hdiv) (Nat.pos_of_ne_zero ht)
      exact Finset.mem_Icc.mpr ⟨hdpos, hds⟩
    calc A.card ≤ (Finset.Icc 1 s).card := Finset.card_le_card hsub
      _ = s := by simp
  have hB : B.card ≤ s := by
    let f : Nat → Nat := fun d => t / d
    have hmaps : ∀ d ∈ B, f d ∈ Finset.Icc 1 s := by
      intro d hd
      obtain ⟨hdiv, hsd⟩ := Finset.mem_filter.mp hd
      have hdvd : d ∣ t := Nat.dvd_of_mem_divisors hdiv
      have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero ht)
      have hdle : d ≤ t := Nat.le_of_dvd (Nat.pos_of_ne_zero ht) hdvd
      have h1 : 1 ≤ t / d := Nat.div_pos hdle hdpos
      have h2 : t / d ≤ s := by
        by_contra hgt
        have hge : s + 1 ≤ t / d := by omega
        have hmul : d * (s + 1) ≤ d * (t / d) := Nat.mul_le_mul_left d hge
        rw [Nat.mul_div_cancel' hdvd] at hmul
        have hmm : (s + 1) * (s + 1) ≤ d * (s + 1) := by
          have hle' : s + 1 ≤ d := by omega
          have := Nat.mul_le_mul_right (s + 1) hle'
          simpa [mul_comm] using this
        omega
      exact Finset.mem_Icc.mpr ⟨h1, h2⟩
    have hinj : Set.InjOn f (↑B : Set Nat) := by
      intro d1 hd1 d2 hd2 he
      obtain ⟨hdiv1, _⟩ := Finset.mem_filter.mp hd1
      obtain ⟨hdiv2, _⟩ := Finset.mem_filter.mp hd2
      have hd1' : d1 ∣ t := Nat.dvd_of_mem_divisors hdiv1
      have hd2' : d2 ∣ t := Nat.dvd_of_mem_divisors hdiv2
      change t / d1 = t / d2 at he
      calc d1 = t / (t / d1) := (Nat.div_div_self hd1' ht).symm
        _ = t / (t / d2) := by rw [he]
        _ = d2 := Nat.div_div_self hd2' ht
    have hc := Finset.card_le_card_of_injOn f hmaps hinj
    calc B.card ≤ (Finset.Icc 1 s).card := hc
      _ = s := by simp
  omega

/-- The quotient mass of any order multiple is bounded by twice its square
root. -/
theorem quotientMassBound_le_two_sqrt (t : Nat) :
    (quotientMassBound t : ℝ) ≤ 2 * Real.sqrt (t : ℝ) := by
  by_cases ht : t = 0
  · subst t
    simp [quotientMassBound]
  have htpos : 0 < t := Nat.pos_of_ne_zero ht
  have hcard : quotientMassBound t ≤ (t.divisors.card : ℚ) := by
    unfold quotientMassBound
    rw [dif_neg ht]
    apply Finset.sup'_le
    intro v hv
    have hvpos : 0 < v := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hv) htpos
    have hsumN : (smallDivisors t v).sum id ≤ v * (smallDivisors t v).card := by
      calc (smallDivisors t v).sum id
          ≤ (smallDivisors t v).sum (fun _ => v) := by
            apply Finset.sum_le_sum
            intro d hd
            exact (Finset.mem_filter.mp hd).2
        _ = v * (smallDivisors t v).card := by
            rw [Finset.sum_const, smul_eq_mul, Nat.mul_comm]
    have hsum : (divisorSum t v) ≤ (v : ℚ) * ((smallDivisors t v).card : ℚ) := by
      unfold divisorSum
      exact_mod_cast hsumN
    have hfl : (smallDivisors t v).card ≤ t.divisors.card := Finset.card_filter_le _ _
    have hvq : (0 : ℚ) < v := by exact_mod_cast hvpos
    unfold divisorRating
    calc divisorSum t v / v
        ≤ ((v : ℚ) * ((smallDivisors t v).card : ℚ)) / v := by gcongr
      _ = ((smallDivisors t v).card : ℚ) := by field_simp
      _ ≤ (t.divisors.card : ℚ) := by exact_mod_cast hfl
  have h1 : (quotientMassBound t : ℝ) ≤ (t.divisors.card : ℝ) := by exact_mod_cast hcard
  have h2 : (t.divisors.card : ℝ) ≤ 2 * Real.sqrt (t : ℝ) := by
    have hc := card_divisors_le_two_mul_sqrt t
    have hcR : (t.divisors.card : ℝ) ≤ 2 * (Nat.sqrt t : ℝ) := by exact_mod_cast hc
    have hsqrt : (Nat.sqrt t : ℝ) ≤ Real.sqrt (t : ℝ) := by
      rw [← Real.sqrt_sq (Nat.cast_nonneg (Nat.sqrt t))]
      apply Real.sqrt_le_sqrt
      have h := Nat.sqrt_le t
      have hpow : (Nat.sqrt t) ^ 2 ≤ t := by simpa [pow_two] using h
      exact_mod_cast hpow
    linarith
  exact h1.trans h2

#print axioms card_divisors_le_two_mul_sqrt
#print axioms quotientMassBound_le_two_sqrt


/-! Weighted medium-field estimate. -/

/-- Weighted version of the prime-product test: the sibling of `Fits`
carrying the common factor bound `W` for the quotient mass. -/
def FitsW (n q D c W : Nat) : Prop :=
  charge n <= (n - 4) * D ∧
    (2^c)^2 * W^(2*D) < 2^D * q^((n - 4) * D - charge n)

instance (n q D c W : Nat) : Decidable (FitsW n q D c W) := by
  unfold FitsW; infer_instance

/-- Weighted field cutoff below which the weighted prime-product test does
not yet apply.  The split six-space parameter has no weighted gap because it
is handled by the Klein correspondence instead. -/
def wcutoff : Nat → Nat
  | 7 => 793
  | 8 => 125
  | 9 => 51
  | 10 => 26
  | 11 => 17
  | 12 => 12
  | 13 => 10
  | 14 => 8
  | 15 => 7
  | 16 | 17 => 6
  | 18 | 19 => 5
  | 20 | 21 | 22 | 23 | 24 => 4
  | 25 | 26 | 27 | 28 | 29 | 30 | 31 | 32 | 33 | 34 | 35 | 36 | 37 | 38
  | 39 | 40 | 41 | 42 => 3
  | _ => 2

set_option maxHeartbeats 18000000 in
set_option maxRecDepth 18000 in
theorem checksW : ∀ i : Fin 103, 7 <= i.val →
    FitsW i.val (wcutoff i.val) 64 543 8 ∨
    FitsW i.val (wcutoff i.val) 96 962 8 ∨
    FitsW i.val (wcutoff i.val) 128 1447 8 := by
  decide +kernel

theorem FitsW.expand {n q Q D c W : Nat} (h : FitsW n Q D c W)
    (hq : 1<q) (hc : Q<=q) :
    (2^c)^2 * W^(2*D) * q^charge n < (2*q^(n-4))^D := by
  obtain ⟨he,ht⟩ := h
  rw [mul_pow,←pow_mul q,←Nat.sub_add_cancel he,pow_add q (_-_),←mul_assoc]
  apply Nat.mul_lt_mul_of_pos_right _ (pow_pos (by omega) _)
  exact ht.trans_le (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hc _))

private theorem qmass_nonneg_local (t : Nat) : 0 <= quotientMassBound t := by
  unfold quotientMassBound
  by_cases ht : t = 0
  · simp [ht]
  · rw [dif_neg ht]
    have h1 : 0 <= divisorRating t 1 := by
      unfold divisorRating divisorSum
      exact div_nonneg (Nat.cast_nonneg _) (by norm_num)
    exact h1.trans (Finset.le_sup' (divisorRating t) (Nat.one_mem_divisors.mpr ht))

set_option maxHeartbeats 8000000 in
theorem mass_le_eight {t : Nat} (ht : t <= 1176) : quotientMassBound t <= 8 := by
  interval_cases t <;> decide +kernel

theorem small_product_weighted {n q D c k r t : Nat}
    (hp : Accept D k c) (hk : k<=10) (hq : 1<q)
    (hr : r ∣ linearSize q n) (hc : wcutoff n <= q)
    (ht : FitsW n (wcutoff n) D c 8)
    (hQ : quotientMassBound t <= 8) :
    (∏ p∈r.primeFactors, BinaryMass.factor p) * quotientMassBound t <
      √((2*q^(n-4):Nat):Real) := by
  let R := ∏ p∈r.primeFactors,p
  have hnum : (2^c)^2 * 8^(2*D) * R^2 < (2*q^(n-4))^D :=
    (Nat.mul_le_mul_left _ (radical hq hr)).trans_lt (ht.expand hq hc)
  have hnum' : ((2:Real)^c)^2*(8:Real)^(2*D)*(R:Real)^2 <
      ((2*q^(n-4):Nat):Real)^D := by exact_mod_cast hnum
  have hQ0 : 0 <= (quotientMassBound t : Real) := by
    exact_mod_cast qmass_nonneg_local t
  by_contra! h
  have hpow : ((√((2*q^(n-4):Nat):Real))^D) <=
      (∏ p∈r.primeFactors, BinaryMass.factor p)^D * (quotientMassBound t : Real)^D := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) h D
  have hwb := weighted_bound (r:=r) hp hk
  have hQ8 : (quotientMassBound t : Real)^D <= (8:Real)^D :=
    pow_le_pow_left₀ hQ0 (by exact_mod_cast hQ) D
  have hmul : (∏ p∈r.primeFactors, BinaryMass.factor p)^D * (quotientMassBound t : Real)^D <=
      (2:Real)^c * (R:Real) * (8:Real)^D := by
    have h1 := mul_le_mul hwb hQ8 (pow_nonneg hQ0 D)
      (mul_nonneg (by positivity) (Nat.cast_nonneg R))
    exact h1
  have he := hpow.trans hmul
  have hz := pow_le_pow_left₀ (by positivity) he 2
  rw [←pow_mul, mul_comm D 2, pow_mul, Real.sq_sqrt (by positivity)] at hz
  have h8 : ((8:Real)^D)^2 = (8:Real)^(2*D) := by
    rw [← pow_mul, mul_comm D 2]
  simp only [mul_pow] at hz
  rw [h8] at hz
  have hz' : ((2*q^(n-4):Nat):Real)^D <=
      ((2:Real)^c)^2 * (8:Real)^(2*D) * (R:Real)^2 := by
    refine hz.trans_eq ?_
    ring
  exact hnum'.not_ge hz'

theorem mid_mass_weighted {X : Type} [Group X] [Finite X]
    (hn : 7<=n) (hu : n<=102)
    (hq : 1<q) (hc : wcutoff n <= q) (ho : Nat.card X ∣ linearSize q n)
    (hi : ∀ H : Subgroup X, H≠⊤ → 2*q^(n-4) <= H.index)
    {t : Nat} (ht : quotientMassBound t <= 8) :
    kernelMass X * quotientMassBound t < 1 := by
  have key : (∏ p∈(Nat.card X).primeFactors, BinaryMass.factor p) * quotientMassBound t <
      √((2*q^(n-4):Nat):Real) := by
    rcases checksW ⟨n, by omega⟩ hn with h | h | h
    · exact small_product_weighted (r:=Nat.card X) Hermitian.price64 (by decide) hq ho hc h ht
    · exact small_product_weighted (r:=Nat.card X) price96 (by decide) hq ho hc h ht
    · exact small_product_weighted (r:=Nat.card X) Hermitian.price128 (by decide) hq ho hc h ht
  have hQ0 : 0 <= (quotientMassBound t : Real) := by
    exact_mod_cast qmass_nonneg_local t
  have hmul := mul_le_mul_of_nonneg_right (kernel_bound (X := X) (2*q^(n-4)) hi) hQ0
  have hlt : (kernelMass X : Real) * (quotientMassBound t : Real) *
      √((2*q^(n-4):Nat):Real) < √((2*q^(n-4):Nat):Real) := by
    calc _ = (kernelMass X : Real) * √((2*q^(n-4):Nat):Real) *
          (quotientMassBound t : Real) := by ring
      _ <= (∏ p∈(Nat.card X).primeFactors, BinaryMass.factor p) * quotientMassBound t := hmul
      _ < √((2*q^(n-4):Nat):Real) := key
  have hh : (kernelMass X : Real) * (quotientMassBound t : Real) < 1 :=
    lt_of_mul_lt_mul_right (by rw [one_mul]; exact hlt) (Real.sqrt_nonneg _)
  exact_mod_cast hh

theorem mid_mass_weighted_le {X : Type} [Group X] [Finite X]
    (hn : 7<=n) (hu : n<=102)
    (hq : 1<q) (hc : wcutoff n <= q) (ho : Nat.card X ∣ linearSize q n)
    (hi : ∀ H : Subgroup X, H≠⊤ → 2*q^(n-4) <= H.index)
    {t : Nat} (ht : t <= 1176) :
    kernelMass X * quotientMassBound t < 1 :=
  mid_mass_weighted hn hu hq hc ho hi (mass_le_eight ht)

#print axioms FitsW.expand
#print axioms checksW
#print axioms mass_le_eight
#print axioms small_product_weighted
#print axioms mid_mass_weighted
#print axioms mid_mass_weighted_le

end
end HS.AlmostSimple.Quadratic
