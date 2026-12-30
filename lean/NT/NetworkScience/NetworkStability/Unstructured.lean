import NT.NetworkScience.NetworkStability.Moments

namespace May

open Finset Matrix Equiv MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal ENNReal

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A probability mass on directed support masks, independent of the
product Gaussian weights drawn after the mask. -/
structure MaskLaw (ι : Type*) [Fintype ι] [DecidableEq ι] where
  mass : Links ι→ℝ
  nonneg : ∀ S, 0≤mass S
  total : (∑ S, mass S)=1

def inclusion (L : MaskLaw ι) (E : Links ι) : ℝ :=
  ∑ S, if E⊆S then L.mass S else 0

def cycleInclusion (L : MaskLaw ι) (C : ℝ) : Prop :=
  ∀ p : Perm ι, inclusion L (edges p)≤C^degree p

def probability (L : MaskLaw ι) (v : ℝ≥0) (event : Interactions ι→Prop) : ℝ :=
  ∑ S, L.mass S*(gaussianWeights v).real {x | event (weighted S x)}

def absoluteMean (L : MaskLaw ι) (v : ℝ≥0) (k : ℕ) : ℝ :=
  ∑ S, L.mass S*∫ x, |coeff (weighted S x) k| ∂gaussianWeights v

def secondMean (L : MaskLaw ι) (v : ℝ≥0) (k : ℕ) : ℝ :=
  ∑ S, L.mass S*∫ x, (coeff (weighted S x) k)^2 ∂gaussianWeights v

theorem secondMean_exact (L : MaskLaw ι) (v : ℝ≥0) (k : ℕ) :
    secondMean L v k = ∑ p∈degreeFiber k, inclusion L (edges p)*(v:ℝ)^k := by
  classical
  unfold secondMean
  simp_rw [gaussian_coeff_second,Finset.mul_sum]
  rw [sum_comm]
  have h (p : Perm ι) :
      (∑ S, L.mass S * if edges p⊆S then (v:ℝ)^k else 0) =
      inclusion L (edges p)*(v:ℝ)^k := by
    unfold inclusion
    rw [sum_mul]
    exact sum_congr rfl (fun S _=>by split <;> simp_all)
  exact sum_congr rfl (fun p _=>h p)

theorem secondMean_bound [LinearOrder ι] (L : MaskLaw ι) (v : ℝ≥0) {C : ℝ}
    (hC : 0≤C) (h : cycleInclusion L C) (k : ℕ) :
    secondMean L v k ≤ ((Fintype.card ι:ℝ)*C*(v:ℝ))^k := by
  rw [secondMean_exact,mul_pow,mul_pow]
  have h1 : (∑ p∈degreeFiber k, inclusion L (edges p)*(v:ℝ)^k) ≤
      ∑ p ∈ (degreeFiber (ι:=ι) k), C^k*(v:ℝ)^k := by
    refine sum_le_sum (fun p hp=>mul_le_mul_of_nonneg_right ?_ (by positivity))
    simpa only [(mem_filter.mp hp).2] using h p
  have hc : ((degreeFiber (ι:=ι) k).card:ℝ)≤(Fintype.card ι:ℝ)^k := by
    exact_mod_cast degreeFiber_card (ι:=ι) k
  refine h1.trans ?_
  rw [sum_const,nsmul_eq_mul,mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

theorem absoluteMean_bound [LinearOrder ι] (L : MaskLaw ι) (v : ℝ≥0) {C a : ℝ}
    (hC : 0≤C) (hL : cycleInclusion L C) (ha : 0<a)
    (hEq : a^2=(Fintype.card ι:ℝ)*C*(v:ℝ)) (k : ℕ) :
    absoluteMean L v k ≤ a^k := by
  let t := a^k
  have ht : 0<t := pow_pos ha _
  have hσ : secondMean L v k≤t^2 := by
    have h := secondMean_bound L v hC hL k
    rw [←hEq,←pow_mul,mul_comm, pow_mul] at h
    exact h
  have hpoint (S : Links ι) (x : WeightSample ι) :
      2*t*|coeff (weighted S x) k|≤(coeff (weighted S x) k)^2+t^2 := by
    have h := sq_nonneg (|coeff (weighted S x) k|-t)
    rw [sub_sq,sq_abs] at h
    linarith
  have hlocal (S : Links ι) :
      2*t*(∫ x, |coeff (weighted S x) k| ∂gaussianWeights v) ≤
        (∫ x, (coeff (weighted S x) k)^2 ∂gaussianWeights v)+t^2 := by
    have h := integral_mono ((gaussian_integrable_abs_coeff v S k).const_mul (2*t))
      ((gaussian_integrable_coeff_sq v S k).add (integrable_const (t^2))) (hpoint S)
    simp only [integral_const_mul,Pi.add_apply,integral_const] at h
    rw [integral_add (gaussian_integrable_coeff_sq v S k) (integrable_const (t^2)),integral_const] at h
    simpa using h
  have htSum := sum_le_sum (fun S (_ : S∈(univ : Finset (Links ι)))=>
    mul_le_mul_of_nonneg_left (hlocal S) (L.nonneg S))
  have hA : 2*t*absoluteMean L v k ≤ secondMean L v k+t^2 := by
    unfold absoluteMean secondMean
    simp_rw [mul_add,sum_add_distrib,←sum_mul,L.total,one_mul] at htSum
    rw [mul_sum]
    calc
      _ = ∑ S, L.mass S*(2*t*∫ x, |coeff (weighted S x) k| ∂gaussianWeights v) := by
        apply sum_congr rfl
        intro S _
        ring
      _ ≤ _ := htSum
  change absoluteMean L v k≤t
  by_contra! hh
  have he := mul_lt_mul_of_pos_left hh (show 0<2*t by positivity)
  nlinarith only [he,hσ,hA]

theorem geometric_tail {a : ℝ} (ha : 0≤a) (h₁ : a<1) (n : ℕ) :
    ∑ k∈Icc 2 n, a^k ≤ a^2/(1-a) := by
  by_cases hn : 2≤n
  · have hTel (m : ℕ) (hm : 2≤m) : (1-a)*(∑ k∈Icc 2 m, a^k)=a^2-a^(m+1) := by
      induction m, hm using Nat.le_induction with
      | base => simp <;> ring
      | succ m hm ih =>
        rw [sum_Icc_succ_top (by omega),mul_add,ih]
        rw [show m+1+1=m+1+1 from rfl,pow_succ a (m+1)]
        ring
    apply (le_div_iff₀ (sub_pos.mpr h₁)).mpr
    rw [mul_comm,hTel n hn]
    linarith [pow_nonneg ha (n+1)]
  · rw [Icc_eq_empty_of_lt (by omega),sum_empty]
    exact div_nonneg (sq_nonneg _) (sub_pos.mpr h₁).le

theorem mass_integrable (v : ℝ≥0) (S : Links ι) :
    Integrable (fun x=>coefficientMass (weighted S x)) (gaussianWeights v) :=
  integrable_finset_sum _ (fun k _=>gaussian_integrable_abs_coeff v S k)

theorem bad_conditional_bound (v : ℝ≥0) (S : Links ι) :
    (gaussianWeights v).real {x | ¬Stable (weighted S x)}≤
      ∫ x, coefficientMass (weighted S x) ∂gaussianWeights v := by
  classical
  have hm : ∀ x : WeightSample ι, 0≤coefficientMass (weighted S x) :=
    fun x=>sum_nonneg (fun k _=>abs_nonneg _)
  have hMarkov := mul_meas_ge_le_integral_of_nonneg (μ:=gaussianWeights v)
    (Filter.Eventually.of_forall hm) (mass_integrable v S) 1
  have hsubset : {x : WeightSample ι | ¬Stable (weighted S x)} ⊆
      {x | 1≤coefficientMass (weighted S x)} := fun x hx=>le_of_not_gt
        (fun h=>hx (stable_of_mass_lt_one _ (weighted_diagonal S x) h))
  exact (measureReal_mono hsubset).trans (by simpa only [one_mul] using hMarkov)

/-- May's finite instability bound, valid for any support law whose
permutation-edge inclusion probabilities have the three-model bound. -/
theorem unstructured_bound [LinearOrder ι] (L : MaskLaw ι) (v : ℝ≥0) {C a : ℝ}
    (hC : 0≤C) (hL : cycleInclusion L C) (ha : 0<a) (h₁ : a<1)
    (hEq : a^2=(Fintype.card ι:ℝ)*C*(v:ℝ)) :
    probability L v (fun B=>¬Stable B)≤a^2/(1-a) := by
  have he : probability L v (fun B=>¬Stable B) ≤
      ∑ S, L.mass S*∫ x, coefficientMass (weighted S x) ∂gaussianWeights v := by
    unfold probability
    exact sum_le_sum (fun S _=>mul_le_mul_of_nonneg_left (bad_conditional_bound v S) (L.nonneg S))
  have hf (S : Links ι) : (∫ x, coefficientMass (weighted S x) ∂gaussianWeights v) =
      ∑ k∈Icc 2 (Fintype.card ι), ∫ x, |coeff (weighted S x) k| ∂gaussianWeights v := by
    unfold coefficientMass
    exact integral_finset_sum _ (fun k _=>gaussian_integrable_abs_coeff v S k)
  simp_rw [hf,Finset.mul_sum] at he
  rw [Finset.sum_comm] at he
  exact he.trans ((sum_le_sum (fun k _=>absoluteMean_bound L v hC hL ha hEq k)).trans
    (geometric_tail ha.le h₁ _))

#print axioms unstructured_bound
end
end May
