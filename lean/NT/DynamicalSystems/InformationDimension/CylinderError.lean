import NT.DynamicalSystems.InformationDimension.CylinderInformation

open Set Real Filter MeasureTheory MeasureTheory.Measure ProbabilityTheory
open scoped BigOperators ENNReal

namespace FOY
noncomputable section
namespace Strips

variable (B : Strips)

def conditionalError (A : Set Address) (ε : ℝ) (j : ℤ × ℤ) : ℝ :=
  -log ((B.cylinderLaw A).real (fiber (B.label ε) j)/ε)

theorem conditionalError_measurable (A : Set Address) (ε : ℝ) :
    Measurable (B.conditionalError A ε) := Measurable.of_discrete

/-- The uniform conditional probability and error moments hold for the
exact observations on every positive-mass stopped cylinder. -/
theorem actual_cylinder_error {C : ℝ} (hC : 0<C) :
    ∃ L V : ℝ, 0 < L ∧ 0 ≤ V ∧
      ∀ {ε : ℝ}, 0<ε → ε≤1 →
      ∀ {w : List Bool}, B.Stops (stoppedScale C ε) w →
        let A := addressCylinder w
        let F := B.conditionalError A ε ∘ B.label ε
        (1/2:ℝ) ≤ (B.cylinderLaw A).real (F ⁻¹' Icc (-log (3*sqrt 2)) L) ∧
        (∫ z, (F z)^2 ∂B.cylinderLaw A) ≤ V ∧
        (∫ z, |F z| ∂B.cylinderLaw A) ≤ 1+V := by
  obtain ⟨K,hK⟩ := B.actual_cylinder_cells hC
  let D : ℝ := 2*K
  let V : ℝ := (log (3*sqrt 2))^2+2*D
  let L : ℝ := log (2*D+1)+1
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hL : 0 < L := by
    have h := log_nonneg (show 1 ≤ 2*D+1 by linarith only [hD])
    dsimp [L]
    linarith only [h]
  refine ⟨L,V,hL,by dsimp [V]; positivity,fun {ε} hε hε₁ {w} hw => ?_⟩
  dsimp only
  let A := addressCylinder w
  let μ := B.cylinderLaw A
  let f := B.conditionalError A ε
  let g := B.label ε
  have hpos := addressCylinder_pos B.param w
  letI : IsProbabilityMeasure (ProbabilityTheory.cond B.param.addressLaw A) :=
    cond_isProbabilityMeasure hpos
  letI : IsProbabilityMeasure μ :=
    inferInstanceAs (IsProbabilityMeasure ((ProbabilityTheory.cond B.param.addressLaw A).prod phaseLaw))
  obtain ⟨T,hT,Q,hQ⟩ := hK hε hε₁ hw (addressCylinder_measurable w) hpos (fun _ hx => hx)
  let S := positiveCells μ (label := g) T
  have hS : ∀ᵐ z ∂μ, g z ∈ S := positiveCells_ae μ (B.label_measurable ε) T hT
  have herr (j : S) : Q.error j = f j := by
    change -log (Q.weight j/ε) = _
    rw [hQ]
    rfl
  have hcut : Q.cutoff ≤ L := by
    change log (2*D+1) ≤ log (2*D+1)+1
    linarith
  refine ⟨?_,?_,?_⟩
  · change (1/2:ℝ) ≤ μ.real (g ⁻¹' (f ⁻¹' Icc (-log (3*sqrt 2)) L))
    rw [finite_readout_event_subtype μ (B.label_measurable ε) S hS]
    have hh := Q.good_cells_in_bin
    classical
    rw [Finset.sum_filter] at hh
    apply hh.trans (Finset.sum_le_sum fun j _ => ?_)
    rw [herr, hQ]
    have hW : 0 ≤ μ.real (fiber g j) := measureReal_nonneg
    by_cases hj : f (j : ℤ × ℤ) ∈ Icc (-log (3*sqrt 2)) Q.cutoff
    · have hj' : (j : ℤ × ℤ) ∈ f ⁻¹' Icc (-log (3*sqrt 2)) L := ⟨hj.1,hj.2.trans hcut⟩
      simp only [hj, hj', if_true]; exact le_rfl
    · rw [if_neg hj]
      exact ite_nonneg hW le_rfl
  · change (∫ z, (f (g z))^2 ∂μ) ≤ V
    rw [finite_readout_integral_subtype μ (B.label_measurable ε) S hS (fun j => (f j)^2)]
    calc
      _ = ∑ j : S, Q.weight j*(Q.error j)^2 := by
        apply Finset.sum_congr rfl
        intro j _
        change μ.real (fiber g j)*(f j)^2 = Q.weight j*(Q.error j)^2
        rw [hQ,herr]
      _ ≤ V := Q.error_second_moment
  · change (∫ z, |f (g z)| ∂μ) ≤ 1+V
    rw [finite_readout_integral_subtype μ (B.label_measurable ε) S hS (fun j => |f j|)]
    calc
      _ = ∑ j : S, Q.weight j*|Q.error j| := by
        apply Finset.sum_congr rfl
        intro j _
        change μ.real (fiber g j)*|f j| = Q.weight j*|Q.error j|
        rw [hQ,herr]
      _ ≤ 1+V := by
        convert Q.error_first_moment using 1 <;> dsimp [V,D] <;> ring

#print axioms Strips.actual_cylinder_error

end Strips
end
end FOY
