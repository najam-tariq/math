module

public import Witness.UnitEnvelope

@[expose] public section

open scoped BigOperators
namespace HS.AlmostSimple.Hermitian
noncomputable section

variable {K : Type} [Field K] [StarRing K]

open FieldGeometry BinaryMass Finset Real
variable {n q p f : ℕ} {X : Type} [Group X] [Finite X]

def weight (n q f : ℕ) := 2*f*Nat.gcd (q+1) n

theorem middle_cap (hp : p.Prime) (he : q=p^f) (hf : 0<f)
    (hn : 6≤n) (hm : bits q n < 100) :
    quotientMassBound (weight n q f) ≤ if q=2 then 2 else 6 := by
  have hu : f*exponent n < 100 := by
    have hx : 2^(f*expBound n) ≤ q^expBound n := by rw [he,←pow_mul]; exact Nat.pow_le_pow_left hp.two_le _
    have hh : f*expBound n < bits q n := (Nat.pow_lt_pow_iff_right (by decide : 1<(2:ℕ))).mp
      (hx.trans_lt Nat.lt_log2_self)
    simpa only [expBound,if_pos hn] using hh.trans hm
  have hg := Nat.le_of_dvd (by omega : 0<n) (Nat.gcd_dvd_right (q+1) n)
  rw [weight]
  split
  · rename_i h2
    have hx : 2^f ≤ 2^1 := (Nat.pow_le_pow_left hp.two_le f).trans_eq (by rw [←he,h2,pow_one])
    have hf' := (Nat.pow_le_pow_iff_right (by decide : (1:ℕ)<2)).mp hx
    apply cap_two
    rw [h2,show f=1 by omega]
    have := Nat.le_of_dvd (by decide : 0<2+1) (Nat.gcd_dvd_left (2+1) n)
    omega
  have hle : 4*Nat.gcd (q+1) n ≤ 7*exponent n := by unfold exponent; omega
  have hl := Nat.mul_le_mul_left f hle
  have hk : f*Nat.gcd (q+1) n < 176 := by nlinarith
  rw [mul_assoc]
  exact cap ⟨_,hk⟩

theorem middle_mass [Finite K] (h : FieldSize K q) (hp : p.Prime) (he : q=p^f) (hf : 0<f)
    (hn : 6≤n) (hm : bits q n < 100) (hc : cutoff n ≤ q)
    (ho : Nat.card X=Nat.card (PSU K n))
    (hi : ∀ H : Subgroup X, H≠⊤ → q^exponent n ≤ H.index) :
    kernelMass X * quotientMassBound (weight n q f) < 1 := by
  have hq := h.two
  have ht : n<102 := by by_contra! hh; exact hm.not_ge (high_bits hq hh)
  let w : ℕ := if q=2 then 2 else 6
  have hw : 0<w := by unfold w; split <;> decide
  obtain ⟨Q,hl,ha⟩ : ∃ Q≤q, Accepted n Q w := by
    obtain ⟨a,b⟩ := checks ⟨n,ht⟩ hn
    by_cases h2 : q=2
    · exact ⟨2,hq,by rw [show w=2 by simp [w,h2]]; exact b (hc.trans_eq h2)⟩
    exact ⟨_,max_le (by omega : 3≤q) hc,by rw [show w=6 by simp [w,h2]]; exact a⟩
  have hr := unit_radical h (by omega : 3≤n)
  have he' : (∏ l∈(Nat.card X).primeFactors, factor l)*(w:ℝ)<√((q^exponent n:ℕ):ℝ) := by
    rw [ho]
    rcases ha with a|a|a|a
    · exact estimate price32 (by decide) hq hr a hw hl
    · exact estimate price64 (by decide) hq hr a hw hl
    · exact estimate price96 (by decide) hq hr a hw hl
    exact estimate price128 (by decide) hq hr a hw hl
  have hu : quotientMassBound (weight n q f) ≤ (w:ℚ) := by
    unfold w
    push_cast
    simpa only [Nat.cast_ite,Nat.cast_ofNat] using middle_cap hp he hf hn hm
  have hb : (kernelMass X:ℝ)*w<1 := by
    apply lt_of_mul_lt_mul_right _ (Real.sqrt_nonneg ((q^exponent n:ℕ):ℝ))
    rw [one_mul,mul_right_comm]
    exact (mul_le_mul_of_nonneg_right (kernel_bound _ hi) (Nat.cast_nonneg w)).trans_lt he'
  exact (mul_le_mul_of_nonneg_left hu (kernelMass_nonneg X)).trans_lt (by exact_mod_cast hb)

#print axioms middle_mass

end
end HS.AlmostSimple.Hermitian
