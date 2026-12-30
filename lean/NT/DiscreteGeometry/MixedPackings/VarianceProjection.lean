import Mathlib

open Finset MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal ProbabilityTheory

namespace TSStack
noncomputable section

/-- The finite orthogonal projection bound in the actual probability
space. Independent centered fair signs are a special case of the
orthonormal family in this statement. -/
theorem variance_ge_sum_correlation_sq {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (Y : Ω→ℝ) (hY : MemLp Y 2 μ)
    (s : Finset ι) (X : ι→Ω→ℝ) (hX : ∀ i∈s, MemLp (X i) 2 μ)
    (hOrth : ∀ i∈s, ∀ j∈s, (∫ x, X i x*X j x ∂μ) = if i=j then 1 else 0) :
    (∑ i ∈ s, (∫ x, (Y x-(∫ z,Y z ∂μ))*X i x ∂μ)^2) ≤ Var[Y;μ] := by
  let m := ∫ z,Y z ∂μ
  let F (x : Ω) := Y x-m
  let a (i : ι) := ∫ x,F x*X i x ∂μ
  let Z (x : Ω) := ∑ i ∈ s, a i*X i x
  have hF : MemLp F 2 μ :=
    hY.sub (memLp_const m)
  have hZ : MemLp Z 2 μ := memLp_finset_sum s (fun i hi => (hX i hi).const_mul _)
  have hFZ : (∫ x,F x*Z x ∂μ) = ∑ i ∈ s, (a i)^2 := by
    simp only [Z,Finset.mul_sum]
    have hi (i : ι) (hi : i∈s) : Integrable (fun x => F x*(a i*X i x)) μ :=
      hF.integrable_mul ((hX i hi).const_mul _)
    rw [integral_finset_sum s hi]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp_rw [show ∀ x, F x*(a i*X i x)=a i*(F x*X i x) by intro x; ring]
    rw [integral_const_mul]
    change a i*a i=(a i)^2
    ring
  have hZX (i : ι) (hi : i∈s) : (∫ x,Z x*X i x ∂μ)=a i := by
    simp only [Z,Finset.sum_mul]
    have hd (j : ι) (hj : j∈s) : Integrable (fun x => (a j*X j x)*X i x) μ :=
      ((hX j hj).const_mul _).integrable_mul (hX i hi)
    rw [integral_finset_sum s hd]
    simp_rw [show ∀ (j : ι) x, (a j*X j x)*X i x=a j*(X j x*X i x) by intro j x; ring,
      integral_const_mul]
    rw [Finset.sum_eq_single_of_mem i hi]
    · rw [hOrth i hi i hi, if_pos rfl,mul_one]
    · intro j hj hne
      rw [hOrth j hj i hi,if_neg hne,mul_zero]
  have hZZ : (∫ x,(Z x)^2 ∂μ)=∑ i ∈ s, (a i)^2 := by
    have hh (x : Ω) : (Z x)^2=∑ i ∈ s, Z x*(a i*X i x) := by
      rw [pow_two]
      change Z x*(∑ i ∈ s, a i*X i x)=_
      rw [Finset.mul_sum]
    simp_rw [hh]
    have hd (i : ι) (hi : i∈s) : Integrable (fun x => Z x*(a i*X i x)) μ :=
      hZ.integrable_mul ((hX i hi).const_mul _)
    rw [integral_finset_sum s hd]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    simp_rw [show ∀ x, Z x*(a i*X i x)=a i*(Z x*X i x) by intro x; ring]
    rw [integral_const_mul,hZX i hi]
    ring
  have hpos : 0≤∫ x,(F x-Z x)^2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
  have hpoly (x : Ω) : (F x-Z x)^2=(F x)^2-2*(F x*Z x)+(Z x)^2 := by ring
  simp_rw [hpoly] at hpos
  have hP : Integrable (fun x => 2*(F x*Z x)) μ :=
    (hF.integrable_mul hZ).const_mul _
  have hsub : Integrable (fun x => (F x)^2-2*(F x*Z x)) μ := hF.integrable_sq.sub hP
  rw [integral_add hsub hZ.integrable_sq,integral_sub hF.integrable_sq hP,
    integral_const_mul,hFZ,hZZ] at hpos
  rw [variance_eq_integral hY.aemeasurable]
  change (∑ i ∈ s, (a i)^2)≤∫ x,(F x)^2 ∂μ
  linarith only [hpos]

/-- A number of order R orthonormal one-gap tests, each with correlation
of order R³, forces the R⁷ lower bound. The gap response and the actual
renewal/ball-count covariance are distinct hypotheses. -/
theorem variance_R7_of_gap_tests {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (Y : Ω→ℝ) (hY : MemLp Y 2 μ)
    (s : Finset ι) (X : ι→Ω→ℝ) (hX : ∀ i∈s, MemLp (X i) 2 μ)
    (hOrth : ∀ i∈s, ∀ j∈s, (∫ x, X i x*X j x ∂μ) = if i=j then 1 else 0)
    {R a b : ℝ} (hR : 0≤R) (ha : 0≤a) (hN : b*R≤(s.card:ℝ))
    (hcov : ∀ i∈s, a*R^3 ≤ |∫ x,(Y x-(∫ z,Y z ∂μ))*X i x ∂μ|) :
    b*a^2*R^7 ≤ Var[Y;μ] := by
  have hB := variance_ge_sum_correlation_sq Y hY s X hX hOrth
  have hS : (∑ _i ∈ s, (a*R^3)^2) ≤ ∑ i ∈ s, (∫ x,(Y x-(∫ z,Y z ∂μ))*X i x ∂μ)^2 := by
    apply Finset.sum_le_sum
    intro i hi
    rw [← sq_abs (∫ x,(Y x-(∫ z,Y z ∂μ))*X i x ∂μ)]
    exact pow_le_pow_left₀ (by positivity) (hcov i hi) 2
  rw [Finset.sum_const,nsmul_eq_mul] at hS
  calc
    _ = (b*R)*(a*R^3)^2 := by ring
    _ ≤ (s.card:ℝ)*(a*R^3)^2 := mul_le_mul_of_nonneg_right hN (sq_nonneg _)
    _ ≤ _ := hS.trans hB

#print axioms variance_ge_sum_correlation_sq
#print axioms variance_R7_of_gap_tests

end
end TSStack
