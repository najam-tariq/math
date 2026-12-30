import NT.QuantumInformation.BellInjection.HaarSphereVariance

open MeasureTheory ProbabilityTheory
open scoped Classical ENNReal NNReal
namespace FastScramblers
noncomputable section

theorem memLp_two_Haar_lipschitz {I : Type*} [Fintype I] [DecidableEq I] [Nonempty I]
    {f : ComplexUnitSphere I → ℝ} {L : ℝ≥0} (hf : LipschitzWith L f) :
    MemLp f 2 (complexHaarInput I) := by
  letI : CompactSpace (ComplexUnitSphere I) :=
    isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  exact hf.continuous.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

lemma evariance_const_sub_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f : Ω→ℝ} (hf : MemLp f 2 μ) (c : ℝ) :
    evariance (fun x => c-f x) μ=evariance f μ := by
  have hg : MemLp (fun x => c-f x) 2 μ := (memLp_const c).sub hf
  rw [← hg.ofReal_variance_eq,← hf.ofReal_variance_eq,variance_const_sub hf.aestronglyMeasurable]

lemma _root_.MeasureTheory.MeasurePreserving.evariance_comp_memLp {Ω Ω' : Type*} [MeasurableSpace Ω]
    [MeasurableSpace Ω'] {μ : Measure Ω} {ν : Measure Ω'} [IsFiniteMeasure μ] [IsFiniteMeasure ν] {g : Ω → Ω'}
    (h : MeasurePreserving g μ ν) {f : Ω'→ℝ} (hf : MemLp f 2 ν) :
    evariance (f ∘ g) μ=evariance f ν := by
  have hg := hf.comp_measurePreserving h
  rw [← hg.ofReal_variance_eq,← hf.ofReal_variance_eq]
  have hm : AEMeasurable f (μ.map g) := by rw [h.map_eq]; exact hf.aemeasurable
  have he := variance_map (X := f) (μ := μ) (Y := g) hm h.measurable.aemeasurable
  rw [h.map_eq] at he
  rw [he]

def reservoirVarianceCap (d n : ℕ) : ℝ :=
  64000*(1+(n:ℝ)*Real.log (d:ℝ))^2/(d:ℝ)^(n+1)

lemma reservoirTraceVariance_le_cap (d n : ℕ) (hd : 0<d) :
    640/((d^(n+1):ℕ):ℝ) ≤ reservoirVarianceCap d n := by
  have hd₁ : 1≤(d:ℝ) := by exact_mod_cast (show 1≤d from hd)
  have hlog := Real.log_nonneg hd₁
  have h : 1≤(1+(n:ℝ)*Real.log (d:ℝ))^2 := by
    have ht : 1≤1+(n:ℝ)*Real.log (d:ℝ) := le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg n) hlog)
    simpa only [one_pow] using pow_le_pow_left₀ zero_le_one ht 2
  unfold reservoirVarianceCap
  rw [Nat.cast_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  linarith only [h]

lemma reservoirEntropyVariance_le_cap (d n s : ℕ) (hd : 0<d) (hs : s≤n) :
    64000*(1+Real.log ((d^s:ℕ):ℝ))^2/((d^(n+1):ℕ):ℝ) ≤ reservoirVarianceCap d n := by
  have hd₁ : 1≤(d:ℝ) := by exact_mod_cast (show 1≤d from hd)
  have hlog := Real.log_nonneg hd₁
  have hs' : (s:ℝ)≤n := by exact_mod_cast hs
  unfold reservoirVarianceCap
  rw [Nat.cast_pow,Nat.cast_pow,Real.log_pow]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply pow_le_pow_left₀ (by positivity)
  exact add_le_add_right (mul_le_mul_of_nonneg_right hs' hlog) _

end
end FastScramblers
