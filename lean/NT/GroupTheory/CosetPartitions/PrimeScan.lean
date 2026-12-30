import NT.GroupTheory.CosetPartitions.PrimeSieve
import NT.GroupTheory.CosetPartitions.ManuscriptPackets

namespace HS.Packets

open scoped BigOperators

def primeScale : ℕ := 100000000000

private def primePoly (p : ℕ) : ℕ := p^4+p^3+p^2+p+1

private def primeFactor (p : ℕ) : ℚ :=
  ∑ e ∈ Finset.range 5, (↑(p^e : ℕ) : ℚ)⁻¹

private theorem primeFactor_nonneg (p : ℕ) : 0 ≤ primeFactor p := by
  unfold primeFactor
  exact Finset.sum_nonneg fun _ _ => by positivity

private theorem primeFactor_ratio {p : ℕ} (hp : 0 < p) :
    primeFactor p = (primePoly p : ℚ) / ((p : ℚ)^4) := by
  have h : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [primeFactor, primePoly, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.cast_pow, Nat.cast_add, Nat.cast_one, pow_zero, inv_one]
  field_simp
  ring

/-- The floored fixed-point iterate is a lower bound for multiplying
the previous value by the reciprocal factor. -/
private theorem rounded_product_step {p : ℕ} (hp : 0 < p) (v : ℕ) :
    (↑(v * primePoly p / p^4) : ℚ) / primeScale ≤
      ((v : ℚ) / primeScale) * primeFactor p := by
  have hq : (0 : ℚ) < p := by exact_mod_cast hp
  have h₄ : (0 : ℚ) < (p : ℚ)^4 := pow_pos hq _
  have hd : (↑(v * primePoly p / p^4) : ℚ) * (p : ℚ)^4 ≤ (v : ℚ) * primePoly p := by
    exact_mod_cast Nat.div_mul_le_self (v * primePoly p) (p^4)
  have hle : (↑(v * primePoly p / p^4) : ℚ) ≤ (v : ℚ) * primeFactor p := by
    rw [primeFactor_ratio hp, ← mul_div_assoc]
    exact (le_div_iff₀ h₄).2 hd
  calc
    _ ≤ ((v : ℚ)*primeFactor p) / primeScale :=
      div_le_div_of_nonneg_right hle (Nat.cast_nonneg _)
    _ = _ := by ring

private def fastOddPrime (p : ℕ) : Bool := fastPrime p && decide (p ≠ 2)

private theorem fastOddPrime_eq_true {p : ℕ} (h : p ≤ 524288) :
    fastOddPrime p = true ↔ p.Prime ∧ p ≠ 2 := by
  simp only [fastOddPrime, Bool.and_eq_true, fastPrime_eq_true_iff h, decide_eq_true_eq]

def primeStep (v : ℕ × ℕ) (p : ℕ) : ℕ × ℕ :=
  if fastOddPrime p then (v.1 + 4*Nat.size p, v.2 * primePoly p / p^4)
  else v

def primeBlock (lo len : ℕ) (v : ℕ × ℕ) : ℕ × ℕ :=
  (List.range' lo len).foldl primeStep v

@[irreducible] private def prefixBits (n : ℕ) : ℕ :=
  ∑ p ∈ Finset.range n, if p.Prime ∧ p ≠ 2 then 4*Nat.size p else 0

@[irreducible] private def prefixProduct (n : ℕ) : ℚ :=
  ∏ p ∈ Finset.range n, if p.Prime ∧ p ≠ 2 then primeFactor p else 1

private theorem prefixBits_step (n : ℕ) :
    prefixBits (n+1) = prefixBits n + if n.Prime ∧ n ≠ 2 then 4*Nat.size n else 0 := by
  simp only [prefixBits, Finset.sum_range_succ]

private theorem prefixProduct_step (n : ℕ) :
    prefixProduct (n+1) = prefixProduct n * (if n.Prime ∧ n ≠ 2 then primeFactor n else 1) := by
  simp only [prefixProduct, Finset.prod_range_succ]

def PrimeCheckpoint (n : ℕ) (v : ℕ × ℕ) : Prop :=
  v.1 = prefixBits n ∧ (v.2 : ℚ) / primeScale ≤ prefixProduct n

theorem primeCheckpoint_start : PrimeCheckpoint 0 (0,primeScale) := by
  constructor
  · simp [prefixBits]
  · simp [prefixProduct, primeScale]

private theorem primeCheckpoint_step {n : ℕ} (hn : n ≤ 524288)
    {v : ℕ × ℕ} (hv : PrimeCheckpoint n v) :
    PrimeCheckpoint (n+1) (primeStep v n) := by
  obtain ⟨hb,hp⟩ := hv
  have hiff := fastOddPrime_eq_true hn
  by_cases h : n.Prime ∧ n ≠ 2
  · have he := hiff.2 h
    constructor
    · rw [prefixBits_step, if_pos h, primeStep, if_pos he, hb]
    · rw [prefixProduct_step, if_pos h, primeStep, if_pos he]
      exact (rounded_product_step h.1.pos _).trans
        (mul_le_mul_of_nonneg_right hp (primeFactor_nonneg _))
  · have he := fun ht => h (hiff.1 ht)
    constructor
    · rwa [prefixBits_step, if_neg h, primeStep, if_neg he, add_zero]
    · rwa [prefixProduct_step, if_neg h, primeStep, if_neg he, mul_one]

private theorem primeBlock_succ (lo len : ℕ) (v : ℕ × ℕ) :
    primeBlock lo (len+1) v = primeStep (primeBlock lo len v) (lo+len) := by
  simp only [primeBlock, List.range'_concat, one_mul, List.foldl_append, List.foldl_cons,
    List.foldl_nil]

theorem primeCheckpoint_block (lo len : ℕ) {v z : ℕ × ℕ}
    (hcut : lo+len ≤ 524289) (hv : PrimeCheckpoint lo v)
    (he : primeBlock lo len v = z) : PrimeCheckpoint (lo+len) z := by
  subst z
  induction len with
  | zero => simpa [primeBlock] using hv
  | succ len ih =>
    rw [primeBlock_succ, Nat.add_succ]
    exact primeCheckpoint_step (by omega) (ih (by omega))

attribute [local irreducible] Finset.range in
theorem primeCheckpoint_to_manuscript {v : ℕ × ℕ} (hv : PrimeCheckpoint 524289 v) :
    v.1 = manuscriptBits ∧ (v.2 : ℚ) / primeScale ≤ manuscriptProductMass := by
  obtain ⟨hb,hp⟩ := hv
  constructor
  · rw [manuscriptBits, manuscriptPrimes, Finset.sum_filter]
    simpa only [prefixBits] using hb
  · rw [manuscriptProductMass, manuscriptPrimes, Finset.prod_filter]
    simpa only [prefixProduct, primeFactor] using hp

#print axioms primeCheckpoint_block
#print axioms primeCheckpoint_to_manuscript

end HS.Packets
