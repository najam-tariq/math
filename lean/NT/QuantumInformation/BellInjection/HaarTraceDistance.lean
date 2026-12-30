import NT.QuantumInformation.BellInjection.TraceDistance

open Finset Matrix MeasureTheory
open scoped Classical BigOperators Matrix Matrix.Norms.L2Operator
namespace FastScramblers
noncomputable section

lemma integral_le_sqrt_integral_sq_of_nonneg {T : Type*} [MeasurableSpace T]
    (μ : Measure T) [IsProbabilityMeasure μ] {f : T → ℝ} (h : ∀ x,0 ≤ f x)
    (h₁ : Integrable f μ) (h₂ : Integrable (fun x => f x^2) μ) :
    (∫ x,f x ∂μ) ≤ Real.sqrt (∫ x,f x^2 ∂μ) := by
  let a := ∫ x,f x ∂μ
  have ha : 0 ≤ a := integral_nonneg h
  have hb : 0 ≤ ∫ x,f x^2 ∂μ := integral_nonneg (fun x => sq_nonneg (f x))
  apply (Real.le_sqrt ha hb).mpr
  have hi : (∫ x,(2*a)*f x ∂μ) ≤ (∫ x,f x^2+a^2 ∂μ) :=
    integral_mono (h₁.const_mul _) (h₂.add (integrable_const _))
      (fun x => by nlinarith only [sq_nonneg (f x-a)])
  have hl : (∫ x,(2*a)*f x ∂μ) = (2*a)*a := integral_const_mul (2*a) f
  have hr : (∫ x,f x^2+a^2 ∂μ) = (∫ x,f x^2 ∂μ)+a^2 :=
    (integral_add h₂ (integrable_const _)).trans (by simp)
  rw [hl,hr] at hi
  nlinarith only [hi]

variable {X A B : Type*} [Fintype X] [DecidableEq X] [Nonempty X]
variable [Fintype A] [DecidableEq A] [Fintype B]

def haarCutDelta (W : Matrix (A×B) X ℂ) (ξ : ComplexUnitSphere X) : Matrix A A ℂ :=
  haarOutputCut W ξ-traceOutRight (averageIsometryOutput W)

lemma continuous_haarCutDelta_entry (W : Matrix (A×B) X ℂ) (i j : A) :
    Continuous (fun ξ => haarCutDelta W ξ i j) :=
  (continuous_haarOutputCut_entry W i j).sub continuous_const

lemma integrable_haar_real_continuous {f : ComplexUnitSphere X → ℝ} (h : Continuous f) :
    Integrable f (complexHaarInput X) := by
  letI : CompactSpace (ComplexUnitSphere X) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma integrable_haarCutDelta_traceNorm (W : Matrix (A×B) X ℂ) :
    Integrable (fun ξ => dualTraceNorm (haarCutDelta W ξ)) (complexHaarInput X) :=
  integrable_haar_real_continuous
    (continuous_dualTraceNorm_entries (haarCutDelta W) (continuous_haarCutDelta_entry W))

/-- Eq. (3), first inequality: the expectation is of the full trace
norm of the cut, allowing the dual contraction to depend on the
reservoir vector. -/
theorem complexHaar_expected_cut_trace_distance (W : Matrix (A×B) X ℂ) :
    (∫ ξ,dualTraceNorm (haarCutDelta W ξ) ∂complexHaarInput X) ≤
      Real.sqrt ((Fintype.card A:ℝ)*(squareTrace (traceOutLeft (averageIsometryOutput W))).re) := by
  let μ := complexHaarInput X
  let z := fun ξ => hilbertSchmidtSq (haarCutDelta W ξ)
  let f := fun ξ => Real.sqrt ((Fintype.card A:ℝ)*z ξ)
  have hz : Continuous z :=
    continuous_hilbertSchmidtSq_entries (haarCutDelta W) (continuous_haarCutDelta_entry W)
  have hf : Continuous f := Real.continuous_sqrt.comp (continuous_const.mul hz)
  have hsq (ξ : ComplexUnitSphere X) : f ξ^2 = (Fintype.card A:ℝ)*z ξ :=
    Real.sq_sqrt (mul_nonneg (Nat.cast_nonneg _) (hilbertSchmidtSq_nonneg _))
  have hmul : (∫ ξ,f ξ^2 ∂μ) = (Fintype.card A:ℝ)*(∫ ξ,z ξ ∂μ) :=
    (integral_congr_ae (Filter.Eventually.of_forall hsq)).trans
      (integral_const_mul (Fintype.card A:ℝ) z)
  calc
    _ ≤ ∫ ξ,f ξ ∂μ := integral_mono (integrable_haarCutDelta_traceNorm W)
      (integrable_haar_real_continuous hf) (fun ξ => dualTraceNorm_hilbertSchmidt _)
    _ ≤ Real.sqrt (∫ ξ,f ξ^2 ∂μ) := integral_le_sqrt_integral_sq_of_nonneg μ
      (fun _ => Real.sqrt_nonneg _) (integrable_haar_real_continuous hf)
        (integrable_haar_real_continuous (hf.pow 2))
    _ ≤ _ := by
      rw [hmul]
      exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left
        (complexHaar_cut_variance_le_complement_purity W) (Nat.cast_nonneg _))

#print axioms complexHaar_expected_cut_trace_distance

end
end FastScramblers
