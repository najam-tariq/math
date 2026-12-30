import NT.NetworkScience.NetworkStability.Determinant
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Distributions.Gaussian.Real

namespace May

open Finset Matrix Equiv MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal ProbabilityTheory

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

abbrev Links (ι : Type*) := Finset (ι×ι)
abbrev WeightSample (ι : Type*) := (ι×ι)→ℝ

def weighted (S : Links ι) (x : WeightSample ι) : Interactions ι :=
  fun i j=>if i≠j ∧ (i,j)∈S then x (i,j) else 0

@[simp] theorem weighted_diagonal (S : Links ι) (x : WeightSample ι) (i : ι) :
    weighted S x i i=0 := by simp [weighted]

def gaussianWeights (v : ℝ≥0) : Measure (WeightSample ι) :=
  Measure.pi (fun _ : ι×ι=>gaussianReal 0 v)

instance gaussianWeights_probability (v : ℝ≥0) : IsProbabilityMeasure (gaussianWeights (ι:=ι) v) :=
  inferInstanceAs (IsProbabilityMeasure (Measure.pi (fun _ : ι×ι=>gaussianReal 0 v)))

theorem gaussianPower_integrable (v : ℝ≥0) (p : ℕ) (hp : p≤2) :
    Integrable (fun t : ℝ=>t^p) (gaussianReal 0 v) := by
  interval_cases p
  · simpa using (integrable_const (μ:=gaussianReal 0 v) (1:ℝ))
  · simpa using (memLp_id_gaussianReal (μ:=0) (v:=v) 1).integrable
  · exact (memLp_id_gaussianReal (μ:=0) (v:=v) 2).integrable_sq

theorem gaussian_variance (v : ℝ≥0) : (∫ t : ℝ, t^2 ∂gaussianReal 0 v) = v := by
  have h := variance_fun_id_gaussianReal (μ:=0) (v:=v)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa [integral_id_gaussianReal] using h

theorem gaussian_first (v : ℝ≥0) : (∫ t : ℝ, t ∂gaussianReal 0 v)=0 :=
  integral_id_gaussianReal

theorem monomial_mask (S : Links ι) (x : WeightSample ι) (p : Perm ι) :
    monomial (weighted S x) p = if edges p⊆S then ∏ e∈edges p, x e else 0 := by
  classical
  by_cases h : edges p⊆S
  · rw [if_pos h]
    exact prod_congr rfl (fun e he=>by
      simp [weighted,edges_off_diagonal he,h he])
  · rw [if_neg h]
    obtain ⟨e,he,hS⟩ : ∃ e∈edges p, e∉S := by
      by_contra! hh
      exact h hh
    unfold monomial
    exact prod_eq_zero he (by simp [weighted,hS])

theorem extended_product (E : Links ι) (x : WeightSample ι) :
    (∏ e : ι×ι, if e∈E then x e else 1)=∏ e∈E, x e := by
  classical
  rw [← prod_subset (subset_univ E) (f:=fun e=>if e∈E then x e else 1) (fun e _ he=>if_neg he)]
  exact prod_congr rfl (fun e he=>if_pos he)

def multiplicity (E F : Links ι) (e : ι×ι) : ℕ :=
  (if e∈E then 1 else 0)+(if e∈F then 1 else 0)

theorem multiplicity_le (E F : Links ι) (e : ι×ι) : multiplicity E F e≤2 := by
  unfold multiplicity
  split <;> split <;> omega

theorem cross_product (E F : Links ι) (x : WeightSample ι) :
    (∏ e∈E, x e)*(∏ e∈F, x e)=∏ e : ι×ι, (x e)^multiplicity E F e := by
  classical
  rw [←extended_product E x,←extended_product F x,←prod_mul_distrib]
  refine prod_congr rfl (fun e _=>?_ )
  by_cases he : e∈E <;> by_cases hf : e∈F <;> simp [multiplicity,he,hf,pow_two]

theorem gaussian_integrable_cross (v : ℝ≥0) (S : Links ι) (p q : Perm ι) :
    Integrable (fun x=>term (weighted S x) p * term (weighted S x) q) (gaussianWeights v) := by
  classical
  by_cases hp : edges p⊆S <;> by_cases hq : edges q⊆S
  · have h : Integrable (fun x : WeightSample ι=>∏ e, (x e)^multiplicity (edges p) (edges q) e)
        (gaussianWeights v) :=
      Integrable.fintype_prod (μ:=fun _=>gaussianReal 0 v)
        (fun e=>gaussianPower_integrable v _ (multiplicity_le _ _ _))
    have he (x : WeightSample ι) :
        term (weighted S x) p * term (weighted S x) q =
          (signedCycle p * signedCycle q)*(∏ e, (x e)^multiplicity (edges p) (edges q) e) := by
      unfold term
      rw [monomial_mask,monomial_mask,if_pos hp,if_pos hq,←cross_product]
      ring
    simp_rw [he]
    exact h.const_mul _
  · simp only [term,monomial_mask,if_neg hq,mul_zero]
    exact integrable_const _
  · simp only [term,monomial_mask,if_neg hp,mul_zero,zero_mul]
    exact integrable_const _
  · simp only [term,monomial_mask,if_neg hp,if_neg hq,mul_zero]
    exact integrable_const _

theorem signedCycle_sq (p : Perm ι) : signedCycle p*signedCycle p=1 := by
  unfold signedCycle signReal
  rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h|h <;>
    rw [h] <;> push_cast <;> rw [mul_mul_mul_comm,←mul_pow] <;> norm_num

theorem gaussian_integral_cross (v : ℝ≥0) (S : Links ι) (p q : Perm ι) :
    (∫ x, term (weighted S x) p * term (weighted S x) q ∂gaussianWeights v) =
       if p=q ∧ edges p⊆S then (v:ℝ)^degree p else 0 := by
  classical
  by_cases hp : edges p⊆S
  · by_cases hq : edges q⊆S
    · have he (x : WeightSample ι) :
          term (weighted S x) p * term (weighted S x) q =
            (signedCycle p*signedCycle q)*(∏ e, (x e)^multiplicity (edges p) (edges q) e) := by
        unfold term
        rw [monomial_mask,monomial_mask,if_pos hp,if_pos hq,←cross_product]
        ring
      simp_rw [he]
      rw [integral_const_mul,gaussianWeights,
        integral_fintype_prod_eq_prod (fun (e : ι×ι) (t : ℝ)=>t^multiplicity (edges p) (edges q) e)]
      by_cases heq : p=q
      · subst q
        rw [if_pos ⟨rfl,hp⟩,signedCycle_sq,one_mul]
        have hE (e : ι×ι) :
            (∫ t : ℝ, t^multiplicity (edges p) (edges p) e ∂gaussianReal 0 v) =
              if e∈edges p then (v:ℝ) else 1 := by
          by_cases h : e∈edges p
          · simp [multiplicity,h,gaussian_variance]
          · simp [multiplicity,h]
        simp_rw [hE]
        rw [extended_product (edges p) (fun _=>(v:ℝ)),prod_const,card_edges]
        rfl
      · rw [if_neg (fun h=>heq h.1)]
        have hne : edges p ≠ edges q := fun h=>heq (edges_injective h)
        have hw : ∃ e : ι×ι, multiplicity (edges p) (edges q) e=1 := by
          by_contra! h
          apply hne
          ext e
          have he := h e
          by_cases hp₂ : e∈edges p <;> by_cases hq₂ : e∈edges q <;>
            simp_all [multiplicity]
        obtain ⟨e,he⟩ := hw
        rw [prod_eq_zero (mem_univ e) (by simp only [he,pow_one,gaussian_first]),mul_zero]
    · have hh : ¬ (p=q ∧ edges p⊆S) := by rintro ⟨rfl,_⟩; exact hq hp
      simp [term,monomial_mask,hq,hh]
  · simp [term,monomial_mask,hp]

theorem gaussian_integrable_coeff_sq (v : ℝ≥0) (S : Links ι) (k : ℕ) :
    Integrable (fun x=>(coeff (weighted S x) k)^2) (gaussianWeights v) := by
  have he (x : WeightSample ι) :
      (coeff (weighted S x) k)^2 =
      ∑ p∈degreeFiber k, ∑ q∈degreeFiber k,
        term (weighted S x) p*term (weighted S x) q := by
    rw [pow_two,coeff,Finset.sum_mul]
    exact sum_congr rfl (fun p _=>Finset.mul_sum _ _ _)
  simp_rw [he]
  exact integrable_finset_sum _ (fun p _=>integrable_finset_sum _
    (fun q _=>gaussian_integrable_cross v S p q))

theorem gaussian_integrable_abs_coeff (v : ℝ≥0) (S : Links ι) (k : ℕ) :
    Integrable (fun x=>|coeff (weighted S x) k|) (gaussianWeights v) := by
  have h : Integrable (fun x=>coeff (weighted S x) k) (gaussianWeights v) := by
    unfold coeff
    apply integrable_finset_sum
    intro p _
    have h1 : Integrable (fun x : WeightSample ι => ∏ e, x e^ (if e∈edges p then (1:ℕ) else 0)) (gaussianWeights v) :=
      Integrable.fintype_prod (μ:=fun _=>gaussianReal 0 v)
        (fun i=>gaussianPower_integrable v _ (by split <;> omega))
    have h2 : Integrable (fun x : WeightSample ι => ∏ e∈edges p, x e) (gaussianWeights v) := by
      convert h1 using 1
      funext x
      rw [←extended_product (edges p) x]
      exact prod_congr rfl (fun e _=>by split <;> simp_all)
    by_cases hS : edges p⊆S
    · simp_rw [term,monomial_mask,if_pos hS]
      exact h2.const_mul _
    · simp_rw [term,monomial_mask,if_neg hS,mul_zero]
      exact integrable_const _
  exact h.abs

theorem gaussian_coeff_second (v : ℝ≥0) (S : Links ι) (k : ℕ) :
    (∫ x, (coeff (weighted S x) k)^2 ∂gaussianWeights v) =
      ∑ p∈degreeFiber k, if edges p⊆S then (v:ℝ)^k else 0 := by
  classical
  have he (x : WeightSample ι) :
      (coeff (weighted S x) k)^2 =
      ∑ p∈degreeFiber k, ∑ q∈degreeFiber k,
        term (weighted S x) p*term (weighted S x) q := by
    rw [pow_two,coeff,Finset.sum_mul]
    exact sum_congr rfl (fun p _=>Finset.mul_sum _ _ _)
  simp_rw [he]
  rw [integral_finset_sum _ (fun p _=>integrable_finset_sum _ (fun q _=>gaussian_integrable_cross v S p q))]
  refine sum_congr rfl (fun p hp=>?_ )
  rw [integral_finset_sum _ (fun q _=>gaussian_integrable_cross v S p q)]
  simp_rw [gaussian_integral_cross]
  rw [sum_eq_single_of_mem p hp]
  · simp [(mem_filter.mp hp).2]
  · intro q _ hq
    simp [Ne.symm hq]

#print axioms gaussian_coeff_second
end
end May
