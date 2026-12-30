import NT.QuantumInformation.BellInjection.EntropyCutLipschitz
import Mathlib.Probability.Moments.Variance

open Finset MeasureTheory ProbabilityTheory
open scoped Classical BigOperators NNReal ENNReal
namespace FastScramblers

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I]

/-- A finite family of observables can share one sample if the sum of
the two-sided Chebyshev bounds is strictly below one. This applies to
the Haar law, and keeps its variance estimate as an explicit input. -/
theorem exists_simultaneous_of_variance_budget (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : I → Ω → ℝ) (ε : I → ℝ≥0) (hε : ∀ i,ε i≠0)
    (hmes : ∀ i,AEStronglyMeasurable (f i) μ)
    (hbudget : (∑ i,evariance (f i) μ/(ε i:ℝ≥0∞)^2)<1) :
    ∃ ω,∀ i,|f i ω-(∫ x,f i x ∂μ)| < (ε i:ℝ) := by
  classical
  let bad (i : I) : Set Ω := {ω | (ε i:ℝ) ≤ |f i ω-(∫ x,f i x ∂μ)|}
  have hsum : μ (⋃ i,bad i)<1 := calc
    _ ≤ ∑ i,μ (bad i) := measure_iUnion_fintype_le μ bad
    _ ≤ ∑ i,evariance (f i) μ/(ε i:ℝ≥0∞)^2 :=
      Finset.sum_le_sum (fun i _ => meas_ge_le_evariance_div_sq (hmes i) (hε i))
    _ < 1 := hbudget
  by_contra! h
  have hu : (⋃ i,bad i)=Set.univ :=
    Set.eq_univ_of_forall fun ω => Set.mem_iUnion.mpr (h ω)
  rw [hu,measure_univ] at hsum
  exact (lt_irrefl _ hsum)

/-- One sample works throughout the parameter space if a finite net
has a sufficient variance budget and the observable is uniformly
Lipschitz in the parameter. The interpolation cost is explicit. -/
theorem exists_uniform_of_net_variance_budget {P : Type*} [PseudoMetricSpace P]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : P → Ω → ℝ) (p : I → P)
    (r ε L : ℝ≥0) (hε : ε≠0) (b : ℝ)
    (hcover : ∀ y,∃ i,dist y (p i)≤(r:ℝ)) (hlip : ∀ ω,LipschitzWith L (fun y => F y ω))
    (hmes : ∀ i,AEStronglyMeasurable (F (p i)) μ)
    (havg : ∀ i,(∫ ω,F (p i) ω ∂μ) ≤ b)
    (hbudget : (∑ i,evariance (F (p i)) μ/(ε:ℝ≥0∞)^2)<1) :
    ∃ ω,∀ y,F y ω < b+(ε:ℝ)+(L:ℝ)*(r:ℝ) := by
  obtain ⟨ω,hω⟩ := exists_simultaneous_of_variance_budget μ (fun i => F (p i))
    (fun _ => ε) (fun _ => hε) hmes hbudget
  refine ⟨ω,fun y => ?_⟩
  obtain ⟨i,hi⟩ := hcover y
  have hl := (lipschitzWith_iff_dist_le_mul.mp (hlip ω)) y (p i)
  rw [Real.dist_eq] at hl
  have hx := (le_abs_self _).trans (hl.trans (mul_le_mul_of_nonneg_left hi L.coe_nonneg))
  have ht := (le_abs_self _).trans_lt (hω i)
  linarith only [hx,ht,havg i]

#print axioms exists_simultaneous_of_variance_budget
#print axioms exists_uniform_of_net_variance_budget

end FastScramblers
