module

public import Witness.PrimeDivisorPrices

@[expose] public section

/-! A universal estimate on the tail of reciprocal subgroup indices.
Small prime powers are charged for their actual exponent, rather
than bounded by an infinite product at every prime. -/
open Real Finset
namespace HS.AlmostSimple.Weighted
noncomputable section
open BinaryMass

def smallSet := (range 41).filter Nat.Prime

theorem all_prices (s : ℕ) : (∏ p ∈ s.primeFactors, price p) ≤ 17 := by
  have h0 (p) (hp : p ∈ smallSet) := price_one (mem_filter.mp hp).2
  have he : (∏ p ∈ s.primeFactors ∩ smallSet, price p) = ∏ p ∈ s.primeFactors, price p := by
    apply Finset.prod_subset inter_subset_left
    intro p hp hn
    have h : ¬ p < 41 := fun h => hn (mem_inter.mpr ⟨hp,mem_filter.mpr
      ⟨mem_range.mpr h,Nat.prime_of_mem_primeFactors hp⟩⟩)
    simp [price,h]
  rw [←he]
  refine (prod_le_prod_of_subset_of_one_le₀ inter_subset_right
    (fun p hp => zero_le_one.trans (h0 p (mem_inter.mp hp).2)) (fun p hp _ => h0 p hp)).trans ?_
  have ht : (∏ p ∈ smallSet, price p) = ∏ p ∈ smallSet, ((rates p).2:ℝ) / 10000 := by
    apply prod_congr rfl
    intro p hp
    exact if_pos (mem_range.mp (mem_filter.mp hp).1)
  rw [ht,prod_div_distrib,prod_const]
  apply (div_le_iff₀ (by positivity)).mpr
  exact_mod_cast (show (∏ p ∈ smallSet,(rates p).2) ≤ 17 * 10000^smallSet.card by decide +kernel)

def moment (s : ℕ) : ℝ := ∑ d ∈ s.divisors, term d

theorem moment_nonneg (s : ℕ) : 0 ≤ moment s := sum_nonneg fun d _ => term_nonneg d

theorem moment_submul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    moment (a*b) ≤ moment a * moment b := by
  have h : (a*b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun t => t.1*t.2) := by
    intro d hd
    obtain ⟨x,y,hx,hy,he⟩ := exists_dvd_and_dvd_of_dvd_mul (Nat.dvd_of_mem_divisors hd)
    exact mem_image.mpr ⟨(x,y),mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨hx,ha⟩,Nat.mem_divisors.mpr ⟨hy,hb⟩⟩,he.symm⟩
  unfold moment
  refine (sum_le_sum_of_subset_of_nonneg h (fun i _ _ => term_nonneg i)).trans ?_
  refine (sum_image_le_of_nonneg (fun i _ => term_nonneg i)).trans ?_
  have hmul (x y : ℕ) : term (x*y) = term x * term y := by simp [term,Real.sqrt_mul,mul_comm]
  rw [sum_product]
  simp_rw [hmul,← Finset.mul_sum,← Finset.sum_mul]
  exact le_rfl

theorem weighted_euler (s : ℕ) :
    moment s ^ 24 ≤ (∏ p ∈ s.primeFactors, price p)^24 * s := by
  induction s using Nat.recOnPrimeCoprime with
  | zero => simp [moment]
  | prime_pow p k hp =>
    by_cases h : k=0
    · simp [h,moment,term]
    rw [Nat.primeFactors_prime_pow h hp,prod_singleton,Nat.cast_pow]
    have he (i : ℕ) : term (p^i) = term p^i := by
      induction i with
      | zero => simp [term]
      | succ i ih => rw [pow_succ,pow_succ,←ih]; simp [term,Real.sqrt_mul,mul_comm]
    unfold moment
    rw [Nat.sum_divisors_prime_pow hp]
    simp_rw [he]
    exact prime_moment hp k
  | coprime a b ha hb hab ia ib =>
    have ha' : a ≠ 0 := by omega
    have hb' : b ≠ 0 := by omega
    have h := pow_le_pow_left₀ (moment_nonneg _) (moment_submul ha' hb') 24
    rw [mul_pow] at h
    refine h.trans ((mul_le_mul ia ib (by positivity) ((by positivity : 0 ≤ moment a^24).trans ia)).trans ?_)
    rw [Nat.primeFactors_mul ha' hb',Finset.prod_union hab.disjoint_primeFactors, Nat.cast_mul]
    apply le_of_eq
    ring

theorem moment24 (s : ℕ) : moment s ^ 24 ≤ 17^24 * s := by
  have h : 0 ≤ ∏ p ∈ s.primeFactors, price p := prod_nonneg fun p hp =>
    zero_le_one.trans (price_one (Nat.prime_of_mem_primeFactors hp))
  exact (weighted_euler s).trans (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ h (all_prices s) _) (by positivity))

#print axioms all_prices
#print axioms moment24
theorem kernel_estimate {X : Type} [Group X] [Finite X] {m : ℕ}
    (hm : ∀ H : Subgroup X, H ≠ ⊤ → m ≤ H.index) :
    (kernelMass X:ℝ)^24 * m^12 ≤ 17^24 * (Nat.card X:ℝ) := by
  have h : (kernelMass X:ℝ) * √(m:ℝ) ≤ moment (Nat.card X) := by
    have hsub : properIndices X ⊆ (Nat.card X).divisors := by
      intro i hi
      obtain ⟨_,U,rfl⟩ := (mem_properIndices X i).mp hi
      exact Nat.mem_divisors.mpr ⟨U.index_dvd_card,Nat.card_pos.ne'⟩
    unfold kernelMass moment
    push_cast
    rw [sum_mul]
    refine (sum_le_sum ?_).trans
      (sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => term_nonneg i))
    intro i hi
    obtain ⟨h1,U,rfl⟩ := (mem_properIndices X i).mp hi
    have h0 : (0:ℝ) < U.index := by exact_mod_cast (show 0 < U.index by omega)
    have ht := hm U (fun e => h1.ne' (Subgroup.index_eq_one.mpr e))
    rw [term,div_mul_eq_mul_div,one_mul]
    apply (div_le_iff₀ h0).mpr
    convert sqrt_le_sqrt (show (m:ℝ) ≤ U.index by exact_mod_cast ht) using 1
    have hr := sqrt_pos.2 h0
    field_simp
    nlinarith [sq_sqrt h0.le]
  have h0 : (0:ℝ) ≤ kernelMass X := by exact_mod_cast kernelMass_nonneg X
  have hb := (pow_le_pow_left₀ (by positivity) h 24).trans (moment24 _)
  rwa [mul_pow,show (24:ℕ) = 2*12 from rfl,pow_mul (√(m:ℝ)),sq_sqrt (by positivity)] at hb

#print axioms kernel_estimate

end
end HS.AlmostSimple.Weighted
