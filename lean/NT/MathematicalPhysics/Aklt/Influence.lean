import NT.MathematicalPhysics.Aklt.BlockLaw

namespace AKLT

open Set Filter MeasureTheory
open scoped BigOperators

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

noncomputable def normalizedVariation (μ : Measure Ω) (f g : Ω→ℝ) : ℝ :=
  (∫ x, |f x/(∫ y,f y ∂μ)-g x/(∫ y,g y ∂μ)| ∂μ)/2

/-- L¹ comparison of two normalized probability densities. The ambient
probability can already include arbitrary common boundary factors. -/
theorem normalized_variation_bound {f g : Ω→ℝ} (hf : Integrable f μ) (hg : Integrable g μ)
    {m δ : ℝ} (hm : 0 < m) (hf₀ : ∀ x, m ≤ f x) (hg₀ : ∀ x, m ≤ g x)
    (hd : ∀ x, |f x-g x| ≤ δ) :
    normalizedVariation μ f g ≤ δ/m := by
  let A := ∫ x, f x ∂μ
  let B := ∫ x, g x ∂μ
  have hA : m≤A := by
    simpa using
      (integral_mono (integrable_const m) hf hf₀)
  have hB : m≤B := by simpa using integral_mono (integrable_const m) hg hg₀
  have ha : 0<A := hm.trans_le hA
  have hb : 0<B := hm.trans_le hB
  have hdiff : |B-A| ≤ δ := by
    rw [abs_sub_comm,show A-B=(∫ x, f x-g x ∂μ) by exact (integral_sub hf hg).symm,
      ← Real.norm_eq_abs]
    have h := norm_integral_le_of_norm_le_const (μ:=μ) (C:=δ)
      (Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hd x)
    simpa using h
  have hpoint (x : Ω) : |f x/A-g x/B| ≤ δ/A+g x*(δ/(A*B)) := by
    rw [show f x/A-g x/B=(f x-g x)/A+g x*((B-A)/(A*B)) by
      field_simp [ha.ne',hb.ne']; ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div,abs_of_pos ha,abs_mul,abs_of_pos (hm.trans_le (hg₀ x)),abs_div,
      abs_of_pos (mul_pos ha hb)]
    exact add_le_add (div_le_div_of_nonneg_right (hd x) ha.le)
      (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdiff (mul_pos ha hb).le)
        (hm.le.trans (hg₀ x)))
  have hi : Integrable (fun x => |f x/A-g x/B|) μ :=
    ((hf.div_const A).sub (hg.div_const B)).abs
  have hj : Integrable (fun x => δ/A+g x*(δ/(A*B))) μ :=
    (integrable_const _).add (hg.mul_const _)
  have htot := integral_mono hi hj hpoint
  rw [integral_add (integrable_const (δ/A)) (hg.mul_const (δ/(A*B))),
    integral_const,integral_mul_const] at htot
  have hμ : μ.real univ=1 := by simp
  simp only [hμ,one_smul] at htot
  change (∫ x, |f x/A-g x/B| ∂μ)≤δ/A+B*(δ/(A*B)) at htot
  have he : δ/A+B*(δ/(A*B))=2*(δ/A) := by field_simp [ha.ne',hb.ne']; ring
  rw [he] at htot
  change (∫ x, |f x/A-g x/B| ∂μ)/2≤δ/m
  have hne : Nonempty Ω := by
    by_contra! h
    haveI : IsEmpty Ω := h
    have hU : (Set.univ : Set Ω) = ∅ := Set.eq_empty_of_isEmpty _
    exact zero_ne_one (by simpa only [hU,measure_empty] using (measure_univ (μ:=μ)))
  obtain ⟨x⟩ := hne
  have hδ : 0≤δ := (abs_nonneg _).trans (hd x)
  have hcomp : δ/A≤δ/m :=
    div_le_div_of_nonneg_left hδ hm hA
  linarith only [htot,hcomp]

noncomputable def biasedFactor (γ : ℝ) (w : Sphere) (x : Sphere) : ℝ :=
  1+γ*dot (direction x) (direction w)

theorem biasedFactor_lower (γ : ℝ) (w x : Sphere) : 1-|γ| ≤ biasedFactor γ w x := by
  have h := dot_bound_unit (direction_unit x) (direction_unit w)
  have hb : |γ*dot (direction x) (direction w)| ≤ |γ| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) h
  have hlow := (abs_le.mp hb).1
  unfold biasedFactor
  linarith only [hlow]

theorem biasedFactor_difference (γ : ℝ) (w v x : Sphere) :
    |biasedFactor γ w x-biasedFactor γ v x| ≤ 2*|γ| := by
  rw [show biasedFactor γ w x-biasedFactor γ v x=
    γ*(dot (direction x) (direction w)-dot (direction x) (direction v)) by unfold biasedFactor; ring,
    abs_mul]
  have h := (abs_sub _ _).trans (add_le_add
    (dot_bound_unit (direction_unit x) (direction_unit w))
    (dot_bound_unit (direction_unit x) (direction_unit v)))
  simpa [mul_comm,one_add_one_eq_two] using mul_le_mul_of_nonneg_left h (abs_nonneg γ)

theorem biasedFactor_integrable (ν : Measure Sphere) [IsProbabilityMeasure ν]
    (γ : ℝ) (w : Sphere) : Integrable (biasedFactor γ w) ν := by
  unfold biasedFactor
  have hi : Integrable (fun x : Sphere => dot (direction x) (direction w)) ν := by
    refine Integrable.of_bound ?_ 1 ?_
    · apply Measurable.aestronglyMeasurable
      unfold dot
      exact Finset.measurable_sum _ fun i _ =>
        (continuous_direction i).measurable.mul_const _
    · exact Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact dot_bound_unit (direction_unit x) (direction_unit w)
  exact (integrable_const (1:ℝ)).add (hi.const_mul γ)

/-- The paper's total-variation influence 2|γ|/(1-|γ|) for changing a
single neighbor, uniformly over all other factors absorbed into ν. -/
theorem neighbor_influence (ν : Measure Sphere) [IsProbabilityMeasure ν]
    {γ : ℝ} (hγ : |γ| < 1) (w v : Sphere) :
    normalizedVariation ν (biasedFactor γ w) (biasedFactor γ v) ≤ 2*|γ|/(1-|γ|) :=
  normalized_variation_bound (biasedFactor_integrable ν γ w) (biasedFactor_integrable ν γ v)
    (sub_pos.mpr hγ) (biasedFactor_lower γ w) (biasedFactor_lower γ v)
    (biasedFactor_difference γ w v)

#print axioms neighbor_influence

end AKLT
