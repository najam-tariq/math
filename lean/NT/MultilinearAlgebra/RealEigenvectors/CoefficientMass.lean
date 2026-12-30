import NT.MultilinearAlgebra.RealEigenvectors.Approximation

open MvPolynomial
open scoped BigOperators

namespace Qi.RealConstruction

variable {ι : Type*}

noncomputable def coeffMass (p : MvPolynomial ι ℝ) : ℝ := coeffBound 1 p

theorem coeffMass_eq (p : MvPolynomial ι ℝ) :
    coeffMass p=∑ s ∈ p.support, |p.coeff s| := by simp [coeffMass,coeffBound]

theorem coeffMass_nonneg (p : MvPolynomial ι ℝ) : 0 ≤ coeffMass p :=
  coeffBound_nonneg zero_le_one _

theorem coeffMass_zero : coeffMass (0 : MvPolynomial ι ℝ)=0 := by simp [coeffMass_eq]

theorem coeffMass_monomial (a : ι →₀ ℕ) (c : ℝ) :
    coeffMass (monomial a c)=|c| := by
  classical
  by_cases h : c=0
  · simp [h,coeffMass_zero]
  · simp [coeffMass_eq,MvPolynomial.support_monomial,h]

theorem coeffMass_add_le (p q : MvPolynomial ι ℝ) :
    coeffMass (p+q) ≤ coeffMass p+coeffMass q := by
  classical
  let S := p.support ∪ q.support
  have extend (f : MvPolynomial ι ℝ) (hf : f.support ⊆ S) :
      coeffMass f=∑ s ∈ S, |f.coeff s| := by
    rw [coeffMass_eq]
    apply Finset.sum_subset hf
    intro a _ ha
    simp [notMem_support_iff.mp ha]
  rw [extend (p+q) support_add,extend p Finset.subset_union_left,
    extend q Finset.subset_union_right,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by rw [coeff_add]; exact abs_add_le _ _

theorem coeffMass_sum_le {τ : Type*} (s : Finset τ) (f : τ → MvPolynomial ι ℝ) :
    coeffMass (∑ a ∈ s, f a) ≤ ∑ a ∈ s, coeffMass (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coeffMass_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha,Finset.sum_insert ha]
    exact (coeffMass_add_le _ _).trans (add_le_add_right ih _)

/-- The coefficient ℓ¹ mass is submultiplicative, by explicit expansion
into products of two monomials before taking absolute values. -/
theorem coeffMass_mul_le (p q : MvPolynomial ι ℝ) :
    coeffMass (p*q) ≤ coeffMass p*coeffMass q := by
  have hpq : p*q = ∑ a ∈ p.support, ∑ b ∈ q.support,
      monomial (a+b) (p.coeff a*q.coeff b) := by
    conv_lhs => rw [p.as_sum,q.as_sum]
    simp only [Finset.sum_mul,Finset.mul_sum,monomial_mul]
    exact Finset.sum_comm
  rw [hpq]
  calc
    _ ≤ ∑ a ∈ p.support, coeffMass (∑ b ∈ q.support,
        monomial (a+b) (p.coeff a*q.coeff b)) := coeffMass_sum_le _ _
    _ ≤ ∑ a ∈ p.support, ∑ b ∈ q.support, |p.coeff a| * |q.coeff b| := by
      apply Finset.sum_le_sum
      intro a _
      simpa only [coeffMass_monomial,abs_mul] using
        coeffMass_sum_le q.support (fun b => monomial (a+b) (p.coeff a*q.coeff b))
    _ = _ := by rw [coeffMass_eq,coeffMass_eq,Finset.sum_mul]; simp only [Finset.mul_sum]

theorem coeffMass_pow_le (p : MvPolynomial ι ℝ) (n : ℕ) :
    coeffMass (p^n) ≤ (coeffMass p)^n := by
  induction n with
  | zero => simp only [pow_zero,← C_1,← monomial_zero',coeffMass_monomial,abs_one,le_refl]
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact (coeffMass_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (coeffMass_nonneg p))

theorem chartTrunc_coeffMass (U V : MvPolynomial ι ℝ) :
    ∃ B : ℝ, 1 < B ∧ ∀ m : ℕ, coeffMass (chartTrunc U V m) ≤ B^(m.sqrt+1) := by
  let u := U*C (majorant V)⁻¹
  let b := 1-V*C (majorant V)⁻¹
  let C₀ := max 1 (max (coeffMass u) (coeffMass b))
  have hc : 1 ≤ C₀ := le_max_left _ _
  have hu : coeffMass u ≤ C₀ := le_max_of_le_right (le_max_left _ _)
  have hb : coeffMass b ≤ C₀ := le_max_of_le_right (le_max_right _ _)
  refine ⟨2*C₀,by linarith,?_⟩
  intro m
  let d := m.sqrt
  change coeffMass (u*∑ k ∈ Finset.range (d+1), b^k) ≤ (2*C₀)^(d+1)
  have hsum : coeffMass (∑ k ∈ Finset.range (d+1), b^k) ≤ (d+1:ℝ)*C₀^d := by
    apply (coeffMass_sum_le _ _).trans
    calc
      _ ≤ ∑ _k ∈ Finset.range (d+1), C₀^d := by
        apply Finset.sum_le_sum
        intro k hk
        exact (coeffMass_pow_le _ _).trans
          ((pow_le_pow_left₀ (coeffMass_nonneg b) hb _).trans
            (pow_le_pow_right₀ hc (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))
      _ = _ := by simp [nsmul_eq_mul,Nat.cast_add]
  have h₂ : (d+1:ℝ) ≤ 2^(d+1) := by exact_mod_cast (Nat.lt_two_pow_self (n := d+1)).le
  calc
    _ ≤ coeffMass u * coeffMass (∑ k ∈ Finset.range (d+1), b^k) := coeffMass_mul_le _ _
    _ ≤ C₀*((d+1:ℝ)*C₀^d) :=
      mul_le_mul hu hsum (coeffMass_nonneg _) (by linarith)
    _ = (d+1:ℝ)*C₀^(d+1) := by rw [pow_succ]; ring
    _ ≤ _ := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right h₂ (by positivity)

/-- Zeroth-order bound on the small coordinate region, including x_i=0. -/
theorem chartLift_small_coord_eval {i : Fin 3} {m : ℕ} (p : ChartPolynomial i)
    {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    {x : R3} (hbox : ∀ j, |x j| ≤ 1) (hi : |x i| ≤ r) :
    |eval x (chartLift m p)| ≤ coeffMass p*r^(m-p.totalDegree) := by
  rw [chartLift,map_sum,coeffMass_eq,Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro s hs
  have hds : s.degree ≤ p.totalDegree := le_totalDegree hs
  have hpow : |x i|^(m-s.degree) ≤ r^(m-p.totalDegree) :=
    (pow_le_pow_left₀ (abs_nonneg _) hi _).trans
      (pow_le_pow_of_le_one hr hr' (Nat.sub_le_sub_left hds _))
  simp only [map_mul,map_pow,eval_X,eval_rename,eval_monomial,Finsupp.prod,Function.comp_apply,
    abs_mul,abs_pow,Finset.abs_prod]
  have hprod : (∏ j ∈ s.support, |x j.val|^s j) ≤ 1 :=
    Finset.prod_le_one (fun j _ => pow_nonneg (abs_nonneg _) _)
      (fun j _ => pow_le_one₀ (abs_nonneg _) (hbox j.val))
  calc
    _ ≤ |x i|^(m-s.degree)*(|p.coeff s| * 1) := by gcongr
    _ ≤ _ := by rw [mul_one,mul_comm]; gcongr

#print axioms coeffMass_mul_le
#print axioms chartTrunc_coeffMass
#print axioms chartLift_small_coord_eval

end Qi.RealConstruction
