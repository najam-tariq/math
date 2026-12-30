import NT.DynamicalSystems.InformationDimension.CylinderError

open Set Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators ENNReal

namespace FOY
noncomputable section
namespace Strips

variable (B : Strips)

def possibleWords (N : ℕ) : Finset (List Bool) :=
  Finset.univ.image (fun w : Σ n : Fin (N+1), Fin n.val → Bool => List.ofFn w.2)

theorem mem_possibleWords {N : ℕ} {w : List Bool} (hw : w.length ≤ N) :
    w ∈ possibleWords N := by
  apply Finset.mem_image.mpr
  exact ⟨⟨⟨w.length,by omega⟩,fun i => w[i.val]⟩,Finset.mem_univ _,List.ofFn_getElem⟩

open scoped Classical in
def stoppedWords (t : ℝ) (N : ℕ) : Finset (List Bool) :=
  (possibleWords N).filter (B.Stops t)

theorem stops_of_mem_stoppedWords {t : ℝ} {N : ℕ} {w : List Bool}
    (hw : w ∈ B.stoppedWords t N) : B.Stops t w := by
  classical
  exact (Finset.mem_filter.mp hw).2

theorem mem_stoppedWords_prefix {t : ℝ} {N : ℕ} (hN : ∀ x, t ≤ B.param.partialCost N x)
    (x : Address) :
    prefixWord (B.param.stopTime t x) x ∈ B.stoppedWords t N := by
  classical
  apply Finset.mem_filter.mpr
  refine ⟨mem_possibleWords ?_, B.stops_prefixWord t x⟩
  rw [prefixWord_length]
  exact B.param.stopTime_le hN x

abbrev chartPart (w : List Bool) : Set (Address × ℝ) :=
  addressCylinder w ×ˢ (Set.univ : Set ℝ)

theorem chartPart_measurable (w : List Bool) : MeasurableSet (chartPart w) :=
  (addressCylinder_measurable w).prod MeasurableSet.univ

theorem chart_parts_cover {t : ℝ} {N : ℕ} (hN : ∀ x, t ≤ B.param.partialCost N x) :
    (⋃ w ∈ B.stoppedWords t N, chartPart w) = univ := by
  apply Set.eq_univ_of_forall
  intro z
  let w := prefixWord (B.param.stopTime t z.1) z.1
  apply Set.mem_iUnion₂.mpr
  refine ⟨w,B.mem_stoppedWords_prefix hN z.1,?_,Set.mem_univ _⟩
  change prefixWord w.length z.1 = w
  simp [w,prefixWord_length]

theorem chart_parts_disjoint {t : ℝ} {N : ℕ} :
    (↑(B.stoppedWords t N) : Set (List Bool)).PairwiseDisjoint chartPart := by
  intro u hu v hv hne
  apply Set.disjoint_left.mpr
  intro z hz hz'
  have h₁ := B.stopTime_of_addressCylinder (B.stops_of_mem_stoppedWords hu) hz.1
  have h₂ := B.stopTime_of_addressCylinder (B.stops_of_mem_stoppedWords hv) hz'.1
  have h₃ : prefixWord u.length z.1 = u := hz.1
  have h₄ : prefixWord v.length z.1 = v := hz'.1
  rw [← h₁, h₂, h₄] at h₃
  exact hne h₃.symm

instance : IsProbabilityMeasure B.chartLaw :=
  inferInstanceAs (IsProbabilityMeasure (B.param.addressLaw.prod phaseLaw))

theorem chartPart_mass (w : List Bool) :
    B.chartLaw (chartPart w) = B.param.addressLaw (addressCylinder w) := by
  rw [chartLaw,prod_prod,measure_univ,mul_one]

theorem chartPart_mass_ne_zero (w : List Bool) : B.chartLaw (chartPart w) ≠ 0 := by
  rw [B.chartPart_mass]
  exact addressCylinder_pos B.param w

theorem chartPart_conditional_probability (w : List Bool) :
    IsProbabilityMeasure (B.cylinderLaw (addressCylinder w)) := by
  rw [B.cylinderLaw_eq_cond]
  exact cond_isProbabilityMeasure (B.chartPart_mass_ne_zero w)

theorem chartPart_restrict_eq (w : List Bool) :
    B.chartLaw.restrict (chartPart w) =
      B.chartLaw (chartPart w) • B.cylinderLaw (addressCylinder w) := by
  rw [B.cylinderLaw_eq_cond,ProbabilityTheory.cond,smul_smul,
    ENNReal.mul_inv_cancel (B.chartPart_mass_ne_zero w) (measure_ne_top _ _),one_smul]

theorem chartLaw_sum_restrict {t : ℝ} {N : ℕ} (hN : ∀ x, t ≤ B.param.partialCost N x) :
    B.chartLaw = ∑ w ∈ B.stoppedWords t N, B.chartLaw.restrict (chartPart w) := by
  calc
    _ = B.chartLaw.restrict univ := Measure.restrict_univ.symm
    _ = B.chartLaw.restrict (⋃ w ∈ B.stoppedWords t N, chartPart w) :=
      congrArg B.chartLaw.restrict (B.chart_parts_cover hN).symm
    _ = Measure.sum (fun (w : ↥(B.stoppedWords t N)) => B.chartLaw.restrict (chartPart w)) :=
      restrict_biUnion_finset B.chart_parts_disjoint chartPart_measurable
    _ = _ := by
      rw [Measure.sum_fintype,← Finset.sum_attach (B.stoppedWords t N)
        (fun w => B.chartLaw.restrict (chartPart w)),Finset.attach_eq_univ]

theorem chartLaw_sum_conditional {t : ℝ} {N : ℕ} (hN : ∀ x, t ≤ B.param.partialCost N x) :
    B.chartLaw = ∑ w ∈ B.stoppedWords t N,
      B.chartLaw (chartPart w) • B.cylinderLaw (addressCylinder w) := by
  simpa only [B.chartPart_restrict_eq] using B.chartLaw_sum_restrict hN

theorem chartPart_real_sum {t : ℝ} {N : ℕ} (hN : ∀ x, t ≤ B.param.partialCost N x) :
    (∑ w ∈ B.stoppedWords t N, B.chartLaw.real (chartPart w)) = 1 := by
  have he := measure_biUnion_finset (μ := B.chartLaw) (B.chart_parts_disjoint (t := t) (N := N))
    (fun w _ => chartPart_measurable w)
  rw [B.chart_parts_cover hN,measure_univ] at he
  simp_rw [measureReal_def,← ENNReal.toReal_sum (fun _ _ => measure_ne_top _ _),← he,
    ENNReal.toReal_one]

theorem chartLaw_conditional_integral {F : Address × ℝ → ℝ}
    {t : ℝ} {N : ℕ} (hN : ∀ x, t ≤ B.param.partialCost N x)
    (hF : Integrable F B.chartLaw) :
    (∫ z, F z ∂B.chartLaw) = ∑ w ∈ B.stoppedWords t N,
      B.chartLaw.real (chartPart w) * ∫ z, F z ∂B.cylinderLaw (addressCylinder w) := by
  have h := integral_finset_sum_measure (s := B.stoppedWords t N)
    (μ := fun w => B.chartLaw.restrict (chartPart w)) (fun w _ => hF.restrict)
  rw [← B.chartLaw_sum_restrict hN] at h
  simp_rw [B.chartPart_restrict_eq,integral_smul_measure,smul_eq_mul] at h
  exact h

theorem chartLaw_conditional_mass (D : Set (Address × ℝ)) {t : ℝ} {N : ℕ}
    (hN : ∀ x, t ≤ B.param.partialCost N x) :
    B.chartLaw.real D = ∑ w ∈ B.stoppedWords t N,
      B.chartLaw.real (chartPart w) * (B.cylinderLaw (addressCylinder w)).real D := by
  have h := congrArg (fun μ : Measure (Address × ℝ) => μ D) (B.chartLaw_sum_conditional hN)
  dsimp only at h
  rw [finset_sum_apply] at h
  have hf (w : List Bool) : (B.chartLaw (chartPart w) • B.cylinderLaw (addressCylinder w)) D ≠ ∞ := by
    letI := B.chartPart_conditional_probability w
    rw [Measure.smul_apply,smul_eq_mul]
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  have hr := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_sum (fun w _ => hf w)] at hr
  simpa only [measureReal_def,Measure.smul_apply,smul_eq_mul,ENNReal.toReal_mul] using hr

#print axioms Strips.chartLaw_sum_conditional
#print axioms Strips.chartLaw_conditional_integral
#print axioms Strips.chartLaw_conditional_mass

end Strips
end
end FOY
