module

public import Witness.BinaryMassEuler

@[expose] public section

/-! Explicit integer certificates for the 24th moment of the inverse
square-root divisor sum. No floating point is used in the checks. -/
open Real Finset
namespace HS.AlmostSimple.Weighted
noncomputable section
open BinaryMass


def rates : ℕ → ℕ × ℕ
  | 2 => (7072, 26179)
  | 3 => (5774, 18440)
  | 5 => (4473, 14407)
  | 7 => (3780, 12933)
  | 11 => (3016, 11779)
  | 13 => (2774, 11480)
  | 17 => (2426, 11043)
  | 19 => (2295, 10876)
  | 23 => (2086, 10606)
  | 29 => (1857, 10305)
  | 31 => (1797, 10225)
  | 37 => (1644, 10018)
  | _ => (1600, 10000)

def numer (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | k+1 => numer a k * 10000 + a^(k+1)

def rowOK (p : ℕ) : Prop :=
  10000^2 ≤ p * (rates p).1^2 ∧ (rates p).1 ≤ 7100 ∧ 10000 ≤ (rates p).2 ∧
  ∀ k ∈ List.range 11, (numer (rates p).1 k * 10000)^24 ≤
    ((rates p).2 * 10000^k)^24 * p^k

instance (p : ℕ) : Decidable (rowOK p) := by unfold rowOK; infer_instance

set_option maxHeartbeats 2000000 in
theorem small_prices : ∀ p ∈ List.range 41, Nat.Prime p → rowOK p := by decide +kernel

#print axioms small_prices
def price (p : ℕ) : ℝ :=
  if p < 41 then ((rates p).2 : ℝ) / 10000 else 1

def geom (x : ℝ) (n : ℕ) : ℝ := ∑ i ∈ range (n+1), x^i

theorem geom_succ (x : ℝ) (n : ℕ) : geom x (n+1) = geom x n + x^(n+1) :=
  sum_range_succ _ _

theorem geom_one {x : ℝ} (hx : 0 ≤ x) (n : ℕ) : 1 ≤ geom x n := by
  induction n with
  | zero => simp [geom]
  | succ n ih =>
    rw [geom_succ]
    exact ih.trans (le_add_of_nonneg_right (by positivity))

theorem geom_scaled (a k : ℕ) :
    geom (a / 10000 : ℝ) k * 10000^k = (numer a k : ℝ) := by
  induction k with
  | zero => simp [geom,numer]
  | succ n ih =>
    rw [geom_succ,numer,add_mul,div_pow,div_mul_cancel₀ _ (by positivity),pow_succ,←mul_assoc,ih]
    push_cast
    ring

theorem term_upper {p a : ℕ} (hp : 0 < p) (h : 10000^2 ≤ p*a^2) :
    term p ≤ (a:ℝ) / 10000 := by
  have hh : (10000:ℝ)^2 ≤ p*(a:ℝ)^2 := by exact_mod_cast h
  have hn : (0:ℝ) < p := by exact_mod_cast hp
  rw [term,inv_le_iff_one_le_mul₀' (by positivity),←mul_div_assoc,le_div_iff₀ (by norm_num),
    one_mul]
  have ht : (10000:ℝ)^2 ≤ (√(p:ℝ) * a)^2 := by rw [mul_pow,sq_sqrt hn.le];exact hh
  nlinarith [sqrt_nonneg (p:ℝ),show (0:ℝ) ≤ √(p:ℝ)*a by positivity]

theorem small_moment {p : ℕ} (hp : p.Prime) (h : p < 41) {k : ℕ} (hk : k ≤ 10) :
    geom (term p) k ^ 24 ≤ price p ^ 24 * (p:ℝ)^k := by
  have hv := small_prices p (List.mem_range.mpr h) hp
  have hm := hv.2.2.2 k (List.mem_range.mpr (by omega))
  have hmul : ((numer (rates p).1 k:ℝ) * 10000)^24 ≤
      ((rates p).2 * (10000:ℝ)^k)^24 * (p:ℝ)^k := by exact_mod_cast hm
  have le : geom (term p) k ≤ geom ((rates p).1 / 10000 : ℝ) k :=
    sum_le_sum fun i _ => pow_le_pow_left₀ (term_nonneg p) (term_upper hp.pos hv.1) i
  refine (pow_le_pow_left₀ (zero_le_one.trans (geom_one (term_nonneg p) k)) le 24).trans ?_
  rw [price,if_pos h]
  rw [←geom_scaled] at hmul
  apply le_of_mul_le_mul_right _ (show 0 < ((10000:ℝ)^k * 10000)^24 by positivity)
  convert hmul using 1 <;> ring

#print axioms small_moment

theorem price_one {p : ℕ} (hp : p.Prime) : 1 ≤ price p := by
  by_cases h : p < 41
  · have h' := (small_prices p (List.mem_range.mpr h) hp).2.2.1
    rw [price,if_pos h,le_div_iff₀ (by norm_num),one_mul]
    exact_mod_cast h'
  · simp [price,h]

/-- After the checked part, growth in the reciprocal geometric sum
is paid for by the next power of the prime. -/
theorem growth {p k : ℕ} (hp : p.Prime) (long : 10 ≤ k ∨ 41 ≤ p) :
    (1 + term p ^ (k+1)) ^ 24 ≤ (p:ℝ) := by
  have h0 := term_nonneg p
  by_cases h : 41 ≤ p
  · have h1 : term p ≤ (1600:ℝ) / 10000 := term_upper (a:=1600) hp.pos (by omega)
    have h2 := (pow_le_pow_of_le_one h0 (h1.trans (by norm_num)) (by omega : 1 ≤ k+1))
    rw [pow_one] at h2
    refine (pow_le_pow_left₀ (by positivity) (add_le_add_right (h2.trans h1) (1:ℝ)) 24).trans ?_
    exact (show (1 + (1600:ℝ)/10000)^24 ≤ 41 by norm_num).trans (by exact_mod_cast h)
  · have h1 : term p ≤ (7100:ℝ)/10000 := term_upper (a:=7100) hp.pos (by have := hp.two_le; omega)
    have h2 := (pow_le_pow_of_le_one h0 (h1.trans (by norm_num)) (by omega : 11 ≤ k+1)).trans
      (pow_le_pow_left₀ h0 h1 11)
    refine (pow_le_pow_left₀ (by positivity) (add_le_add_right h2 (1:ℝ)) 24).trans ?_
    exact (show (1 + ((7100:ℝ)/10000)^11)^24 ≤ 2 by norm_num).trans (by exact_mod_cast hp.two_le)

#print axioms growth

theorem prime_moment {p : ℕ} (hp : p.Prime) (k : ℕ) :
    geom (term p) k ^ 24 ≤ price p ^ 24 * (p:ℝ)^k := by
  induction k with
  | zero =>
    simpa [geom] using (one_le_pow₀ (price_one hp) (n:=24))
  | succ k ih =>
    by_cases h : 10 ≤ k ∨ 41 ≤ p
    · have hn : 0 ≤ geom (term p) k := zero_le_one.trans (geom_one (term_nonneg p) k)
      have hs : geom (term p) (k+1) ≤ geom (term p) k * (1 + term p^(k+1)) := by
        rw [geom_succ,mul_add,mul_one]
        exact add_le_add_right (le_mul_of_one_le_left (pow_nonneg (term_nonneg p) _)
          (geom_one (term_nonneg p) k)) _
      refine (pow_le_pow_left₀ (zero_le_one.trans (geom_one (term_nonneg p) _)) hs 24).trans ?_
      rw [mul_pow,pow_succ (p:ℝ),←mul_assoc]
      exact mul_le_mul ih (growth hp h) (by positivity) ((pow_nonneg hn _).trans ih)
    exact small_moment hp (by omega) (by omega)

#print axioms prime_moment

end
end HS.AlmostSimple.Weighted
