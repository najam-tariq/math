import Mathlib

open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace TSStack
noncomputable section

variable {A U : Type*} [MeasurableSpace A] [MeasurableSpace U]
  {μ : Measure A} {ν : Measure U} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]

theorem bounded_memLp_two {Ω : Type*} [MeasurableSpace Ω] {ρ : Measure Ω} [IsFiniteMeasure ρ]
    {F : Ω→ℝ} (hF : Measurable F) {M : ℝ} (hbound : ∀ ω, |F ω|≤M) :
    MemLp F 2 ρ :=
  MemLp.of_bound hF.aestronglyMeasurable M (Eventually.of_forall fun ω => by simpa using hbound ω)

def sectionMean (ν : Measure U) (Y : A×U→ℝ) (x : A) : ℝ :=
  ∫ u, Y (x,u) ∂ν

theorem sectionMean_measurable {Y : A×U→ℝ} (hY : Measurable Y) :
    Measurable (sectionMean ν Y) :=
  hY.stronglyMeasurable.integral_prod_right'.measurable

theorem sectionMean_bound {Y : A×U→ℝ} {M : ℝ} (hY : Measurable Y) (hM : ∀ z, |Y z|≤M)
    (x : A) : |sectionMean ν Y x|≤M := by
  have hm : Measurable (fun u => Y (x,u)) := hY.comp (measurable_const.prodMk measurable_id)
  have hi := (bounded_memLp_two (ρ := ν) hm (fun u => hM (x,u))).integrable
    (by norm_num : (1:ℝ≥0∞) ≤ 2)
  have hh := integral_mono hi.abs (integrable_const M) (fun u => hM (x,u))
  rw [integral_const,probReal_univ,one_smul] at hh
  exact abs_integral_le_integral_abs.trans hh

/-- Conditional variance decomposition for bounded observables on a
product probability space. The first coordinate fixes the environment,
while the independent second coordinate supplies the remaining random
choice. -/
theorem product_variance_decomposition
    (Y : A×U→ℝ) (hY : Measurable Y) {M : ℝ} (hM : 0≤M) (hbound : ∀ z, |Y z|≤M) :
    Var[Y;μ.prod ν] =
      (∫ x, Var[fun u => Y (x,u);ν] ∂μ) + Var[sectionMean ν Y;μ] := by
  let G := sectionMean ν Y
  let Q (x : A) := ∫ u, (Y (x,u))^2 ∂ν
  have hg := sectionMean_measurable (ν := ν) hY
  have hQ : Measurable Q := (hY.pow_const (2:ℕ)).stronglyMeasurable.integral_prod_right'.measurable
  have hY₂ := bounded_memLp_two (ρ := μ.prod ν) hY hbound
  have hG₂ := bounded_memLp_two (ρ := μ) hg (sectionMean_bound hY hbound)
  have hb (z : A×U) : |(Y z)^2|≤M^2 := by
    rw [abs_of_nonneg (sq_nonneg _),← sq_abs (Y z)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbound z) 2
  have hbQ (x : A) : |Q x|≤M^2 :=
    sectionMean_bound (Y := fun z => (Y z)^2) (hY.pow_const _) hb x
  have hiQ : Integrable Q μ := (bounded_memLp_two hQ hbQ).integrable (by norm_num)
  have hv (x : A) : Var[fun u => Y (x,u);ν] = Q x-(G x)^2 := by
    have hm : Measurable (fun u => Y (x,u)) := hY.comp (measurable_const.prodMk measurable_id)
    rw [variance_eq_sub (bounded_memLp_two hm (fun u => hbound (x,u)))]
    rfl
  have hm : (∫ z,Y z ∂μ.prod ν)=∫ x,G x ∂μ :=
    integral_prod Y (hY₂.integrable (by norm_num))
  have hs : (∫ z,(Y z)^2 ∂μ.prod ν)=∫ x,Q x ∂μ :=
    integral_prod _ hY₂.integrable_sq
  rw [variance_eq_sub hY₂,variance_eq_sub hG₂]
  simp only [Pi.pow_apply,hm,hs]
  simp_rw [hv]
  rw [integral_sub hiQ hG₂.integrable_sq]
  ring

theorem product_variance_ge_sectionMean
    (Y : A×U→ℝ) (hY : Measurable Y) {M : ℝ} (hM : 0≤M) (hbound : ∀ z, |Y z|≤M) :
    Var[sectionMean ν Y;μ] ≤ Var[Y;μ.prod ν] := by
  rw [product_variance_decomposition Y hY hM hbound]
  exact le_add_of_nonneg_left (integral_nonneg fun _ => variance_nonneg _ _)

theorem product_variance_ge_uniform_section
    (Y : A×U→ℝ) (hY : Measurable Y) {M : ℝ} (hM : 0≤M) (hbound : ∀ z, |Y z|≤M)
    {c : ℝ} (hc : ∀ x, c≤Var[fun u => Y (x,u);ν]) :
    c ≤ Var[Y;μ.prod ν] := by
  have hg := sectionMean_measurable (ν := ν) hY
  have hG₂ := bounded_memLp_two (ρ := μ) hg (sectionMean_bound hY hbound)
  let Q (x : A) := ∫ u, (Y (x,u))^2 ∂ν
  have hQ : Measurable Q := (hY.pow_const (2:ℕ)).stronglyMeasurable.integral_prod_right'.measurable
  have hQb (x : A) : |Q x|≤M^2 := by
    refine sectionMean_bound (Y := fun z => (Y z)^2) (hY.pow_const _) ?_ x
    intro z
    change |(Y z)^2| ≤ M^2
    rw [abs_of_nonneg (sq_nonneg _),← sq_abs (Y z)]
    exact pow_le_pow_left₀ (abs_nonneg _) (hbound z) 2
  have hiQ : Integrable Q μ := (bounded_memLp_two hQ hQb).integrable (by norm_num)
  have hv (x : A) : Var[fun u => Y (x,u);ν] = Q x-(sectionMean ν Y x)^2 := by
    have hm : Measurable (fun u => Y (x,u)) := hY.comp (measurable_const.prodMk measurable_id)
    rw [variance_eq_sub (bounded_memLp_two hm (fun u => hbound (x,u)))]
    rfl
  have hi : Integrable (fun x => Var[fun u =>Y (x,u);ν]) μ := by
    simp_rw [hv]
    exact hiQ.sub hG₂.integrable_sq
  have hh := integral_mono (integrable_const c) hi hc
  rw [integral_const,probReal_univ,one_smul] at hh
  rw [product_variance_decomposition Y hY hM hbound]
  exact hh.trans (le_add_of_nonneg_right (variance_nonneg _ _))

#print axioms product_variance_decomposition
#print axioms product_variance_ge_uniform_section

end
end TSStack
