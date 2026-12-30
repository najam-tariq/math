module

public import Witness.ClassicalLog

@[expose] public section

namespace HS.AlmostSimple
namespace ClassicalCase

theorem outer_pos (c : ClassicalCase) (h : c.Valid) : 0 < c.outer := by
  rcases c with ⟨T,n,q,p,f⟩
  have hf : 0 < f := h.2.2.1
  have hd := h.1.1
  cases T <;> simp only [ClassicalFamily.allowedDimension, outer] at hd ⊢
  all_goals
    repeat' first
    | apply Nat.mul_pos
    | apply Nat.gcd_pos_of_pos_left
    | split
    | exact hf
    | omega

theorem outer_le (c : ClassicalCase) (h : c.Allowed) : c.outer ≤ 24*c.exponent := by
  rcases c with ⟨T,n,q,p,f⟩
  have hd := h.1
  have hn : n ≤ 12 := h.2.1
  have hp : 0 < n := by cases T <;> simp [ClassicalFamily.allowedDimension] at hd <;> omega
  cases T <;> simp only [outer]
  · refine Nat.mul_le_mul_right f ?_
    exact (Nat.mul_le_mul (by split <;> decide : (if n=2 then 1 else 2) ≤ 2)
      (Nat.gcd_le_left _ hp)).trans (by omega)
  · exact Nat.mul_le_mul_right f ((Nat.mul_le_mul_left 2 (Nat.gcd_le_left _ hp)).trans (by omega))
  · apply Nat.mul_le_mul_right f
    split
    · decide
    · exact (Nat.gcd_le_left _ (by decide : 0 < 2)).trans (by decide)
  · exact Nat.mul_le_mul_right f (by decide)
  · exact Nat.mul_le_mul_right f ((Nat.mul_le_mul
      (by split <;> decide : (if n=8 then 6 else 2) ≤ 6)
      (Nat.gcd_le_left _ (by decide : 0 < 4))).trans (by decide))
  · exact Nat.mul_le_mul_right f
      ((Nat.mul_le_mul_left 2 (Nat.gcd_le_left _ (by decide : 0 < 4))).trans (by decide))

theorem dimensionTwo_data (c : ClassicalCase) (h : c.dimensionTwoLinear) :
    c.minimum = c.field ∧ c.ell = 5 + c.exponent.primeFactors.card ∧
      c.outer ≤ 2*c.exponent ∧ c.dimension = 2 := by
  rcases c with ⟨T,n,q,p,f⟩
  rcases h with ⟨hT,hn⟩
  change T = .L at hT
  change n = 2 at hn
  subst T
  subst n
  refine ⟨rfl,rfl,?_,rfl⟩
  simpa [outer] using Nat.mul_le_mul_right f (Nat.gcd_le_left (q-1) (by decide : 0 < 2))

theorem ell_le (c : ClassicalCase) (h : c.Valid) (hq : c.field < 4096) : c.ell ≤ 33 := by
  have hf : c.exponent < 12 := c.exponent_lt h hq
  have hf' : c.exponent.primeFactors.card ≤ 2 := by
    generalize hf0 : c.exponent = f at hf ⊢
    interval_cases f <;> decide +kernel
  have hn : c.dimension ≤ 12 := h.1.2.1
  have hc : c.family.constant c.dimension ≤ 31 := by
    generalize c.dimension = n at hn ⊢
    cases c.family <;> interval_cases n <;> decide +kernel
  unfold ell
  omega

theorem minimum_ge_sq (c : ClassicalCase) (h : c.Allowed) (hq : 256 ≤ c.field)
    (h2 : ¬ c.dimensionTwoLinear) : c.field^2 ≤ c.minimum := by
  rcases c with ⟨T,n,q,p,f⟩
  change 256 ≤ q at hq
  have hpos : 0 < q := by omega
  have hd := h.1
  cases T <;> simp only [ClassicalFamily.allowedDimension,minimum] at hd ⊢
  · have hn : n ≠ 2 := fun hn => h2 ⟨rfl,hn⟩
    rw [if_neg hn]
    exact Nat.pow_le_pow_right hpos (by omega)
  · split
    · refine (Nat.pow_le_pow_right hpos (by decide : 2 ≤ 3)).trans
        ((Nat.le_add_right (q^3) 1).trans ?_)
      exact Nat.le_mul_of_pos_left _ (by omega)
    · rw [if_neg (by omega : ¬(n=3 ∧ q=5))]
      apply (Nat.le_div_iff_mul_le (by omega : 0 < q+1)).mpr
      have hq' : q+1 ≤ q^2 := by
        have hh := Nat.mul_le_mul_left q (show 2 ≤ q by omega)
        rw [← pow_two] at hh
        omega
      calc
        _ ≤ q^2*q^2 := Nat.mul_le_mul_left _ hq'
        _ = q^4 := by ring
        _ ≤ _ := Nat.pow_le_pow_right hpos (by omega)
  · rw [if_neg (by omega : q ≠ 2)]
    exact Nat.pow_le_pow_right hpos (by omega)
  all_goals exact Nat.pow_le_pow_right hpos (by omega)

theorem mass_le_three {t : ℕ} (h : t ≤ 22) : quotientMassBound t ≤ 3 := by
  interval_cases t <;> decide +kernel

/-- For 256 ≤ q < 4096 the first logarithmic screen succeeds
uniformly. No enumeration of these fields or their divisors is needed. -/
theorem midfield (c : ClassicalCase) (h : c.Valid) (hq : 256 ≤ c.field) (hq' : c.field < 4096)
    {s : ℕ} (hs : 1 < s) (hSize : s ≤ c.field^c.dimension^2) {j : ℝ}
    (hj : j ≤ 3*c.ell*Real.log (Real.log (s:ℝ))/(c.minimum:ℝ)) :
    j * (quotientMassBound c.outer : ℝ) < 1 := by
  have hf : c.exponent < 12 := c.exponent_lt h hq'
  by_cases h2 : c.dimensionTwoLinear
  · obtain ⟨hm,hell,ht,hn⟩ := c.dimensionTwo_data h2
    have ht' : c.outer ≤ 22 := by omega
    have hM := mass_le_three ht'
    have hclog : Nat.clog 2 c.field ≤ 12 := Nat.clog_le_of_le_pow
      (hq'.le.trans (by decide : (4096:ℕ) ≤ 2^12))
    have hb : c.logTest 4 := by
      unfold logTest
      rw [hn]
      norm_num
      omega
    have hpf : c.exponent.primeFactors.card ≤ 2 := by
      generalize c.exponent = f at hf ⊢
      interval_cases f <;> decide +kernel
    have he : c.ell ≤ 7 := by omega
    have hqQ : (256:ℚ) ≤ c.minimum := by rw [hm]; exact_mod_cast hq
    apply c.mass_lt_one_of_test h hb (by omega : 0 < c.minimum) _ hs hSize hj
    have heQ : ((3*c.ell*4 : ℕ):ℚ) ≤ 84 := by
      exact_mod_cast (show 3*c.ell*4 ≤ 84 by omega)
    exact (mul_le_mul heQ hM (quotientMass_nonneg _) (by norm_num)).trans_lt
      (show (84:ℚ)*3 < c.minimum by linarith only [hqQ])
  · have hmin := c.minimum_ge_sq h.1 hq h2
    have hm : 65536 ≤ c.minimum := (Nat.pow_le_pow_left hq 2).trans hmin
    have hmQ : (65536:ℚ) ≤ c.minimum := by exact_mod_cast hm
    have ht := c.outer_le h.1
    have ht' : c.outer ≤ 264 := by omega
    have hSqrt : c.outer.sqrt ≤ 16 := by
      by_contra! hh
      have hp := Nat.pow_le_pow_left (show 17 ≤ c.outer.sqrt by omega) 2
      have hs' := Nat.sqrt_le' c.outer
      norm_num at hp
      omega
    have hM : quotientMassBound c.outer ≤ 32 :=
      (quotientMassBound_le_twice_natSqrt _).trans (by
        have h : (c.outer.sqrt : ℚ) ≤ 16 := by exact_mod_cast hSqrt
        linarith only [h])
    have he := c.ell_le h hq'
    have hb := c.logTest_eight h.1.2.1 hq'
    apply c.mass_lt_one_of_test h hb (by omega : 0 < c.minimum) _ hs hSize hj
    have heQ : ((3*c.ell*8 : ℕ):ℚ) ≤ 792 := by
      exact_mod_cast (show 3*c.ell*8 ≤ 792 by omega)
    exact (mul_le_mul heQ hM (quotientMass_nonneg _) (by norm_num)).trans_lt
      (show (792:ℚ)*32 < c.minimum by linarith only [hmQ])

#print axioms ClassicalCase.midfield
#print axioms ClassicalCase.minimum_ge_sq

end ClassicalCase
end HS.AlmostSimple
