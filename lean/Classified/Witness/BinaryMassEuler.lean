module

public import Witness.BinaryUniformExtension
public import Witness.FamilyApplications
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Factorization.Induction

@[expose] public section

open Real Finset
open scoped BigOperators MatrixGroups
namespace HS.AlmostSimple.BinaryMass
noncomputable section

def factor (p : ℕ) : ℝ := √(p:ℝ) / (√(p:ℝ)-1)

theorem root_gt {p : ℕ} (h : 2 ≤ p) : 1 < √(p:ℝ) :=
  by
    have : (1:ℝ)<p := by exact_mod_cast (show 1<p by omega)
    nlinarith [Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) p), Real.sqrt_nonneg (p:ℝ)]

theorem one_le_factor {p : ℕ} (h : 2 ≤ p) : 1 ≤ factor p := by
  unfold factor
  exact (one_le_div (sub_pos.mpr (root_gt h))).mpr (by linarith)

def term (n : ℕ) : ℝ := (√(n:ℝ))⁻¹

theorem term_nonneg (n : ℕ) : 0 ≤ term n := by unfold term; positivity

theorem prime_bound {p : ℕ} (hp : p.Prime) (k : ℕ) :
    (∑ d ∈ (p^k).divisors, term d) ≤ factor p := by
  rw [Nat.sum_divisors_prime_pow hp]
  have he (i : ℕ) : term (p^i) = (term p)^i := by
    induction i with
    | zero => simp [term]
    | succ j ih =>
      rw [pow_succ,pow_succ,← ih]
      simp [term,Real.sqrt_mul,mul_comm]
  simp_rw [he]
  have hr := root_gt hp.two_le
  have hh : 0 < √(p:ℝ) := by linarith
  have ht : term p < 1 := inv_lt_one_of_one_lt₀ hr
  have hu := geom_sum_mul_neg (term p) (k+1)
  have hh' : factor p * (1-term p) = 1 := by
    unfold factor term
    have := sub_pos.mpr hr
    field_simp
  apply le_of_mul_le_mul_right _ (sub_pos.mpr ht)
  rw [hu,hh']
  exact sub_le_self _ (pow_nonneg (term_nonneg _) _)

theorem euler_bound (s : ℕ) :
    (∑ d ∈ s.divisors, term d) ≤ ∏ p ∈ s.primeFactors, factor p := by
  induction s using Nat.recOnPrimeCoprime with
  | zero => simp
  | prime_pow p k hp =>
    by_cases h : k=0
    · simp [h,term]
    rw [Nat.primeFactors_prime_pow h hp,Finset.prod_singleton]
    exact prime_bound hp k
  | coprime a b ha hb hab ia ib =>
    have ha' : a≠0 := by omega
    have hb' : b≠0 := by omega
    have him : (a*b).divisors = (a.divisors ×ˢ b.divisors).image (fun z => z.1*z.2) := by
      rw [divisors_mul_eq_biUnion ha' hb']
      ext n
      simp only [mem_biUnion,mem_image,Prod.exists,mem_product]
      grind
    rw [him,Nat.primeFactors_mul ha' hb',Finset.prod_union hab.disjoint_primeFactors]
    refine (Finset.sum_image_le_of_nonneg (fun d _ => term_nonneg d)).trans ?_
    have ht (x y : ℕ) : term (x*y)=term x*term y := by
      simp [term,Real.sqrt_mul,mul_comm]
    rw [Finset.sum_product]
    simp_rw [ht,← Finset.mul_sum,← Finset.sum_mul]
    exact mul_le_mul ia ib (sum_nonneg fun d _ => term_nonneg d)
      ((sum_nonneg fun d _ => term_nonneg d).trans ia)

theorem kernel_bound {X : Type} [Group X] [Finite X] (m : ℕ)
    (hi : ∀ H : Subgroup X, H≠⊤ → m≤H.index) :
    (kernelMass X:ℝ) * √(m:ℝ) ≤ ∏ p ∈ (Nat.card X).primeFactors, factor p := by
  unfold kernelMass
  push_cast
  rw [Finset.sum_mul]
  refine le_trans ?_ (euler_bound _)
  have hs : properIndices X ⊆ (Nat.card X).divisors := by
    intro i h
    obtain ⟨_,H,rfl⟩ := (mem_properIndices X i).mp h
    exact Nat.mem_divisors.mpr ⟨H.index_dvd_card,Nat.card_pos.ne'⟩
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hs (fun i _ _ => term_nonneg i))
  apply Finset.sum_le_sum
  intro i h
  obtain ⟨hl,H,rfl⟩ := (mem_properIndices X i).mp h
  have hm := hi H (fun e => hl.ne' (Subgroup.index_eq_one.mpr e))
  have hp : 0 < (H.index:ℝ) := by exact_mod_cast (show 0 < H.index by omega)
  calc
    _ ≤ (1:ℝ)/H.index * √(H.index:ℝ) :=
      mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by exact_mod_cast hm)) (by positivity)
    _ = term H.index := by
      unfold term
      field_simp
      nlinarith [Real.sq_sqrt hp.le]

#print axioms euler_bound
#print axioms kernel_bound

end
end HS.AlmostSimple.BinaryMass
