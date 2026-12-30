import NT.DiscreteGeometry.MixedPackings.SuspensionErgodicity

open Set Real MeasureTheory ProbabilityTheory
open scoped ENNReal ProbabilityTheory

namespace TSStack
noncomputable section

abbrev Packing4 := Set (EuclideanSpace ℝ (Fin 4))

def suspendedPacking (x : SuspensionAmbient) : Packing4 := (ambientStack x).euclideanCenters

def translatePacking4 (t : ℝ) (a : R3) (s : Packing4) : Packing4 :=
  (fun z => z+toEuclidean (a,t)) '' s

/-- Saturation and nonhyperuniform number variance on the same stationary
ergodic packing law. Strict jamming of the infinite stack under an
unrestricted aperiodic strain is outside this theorem. -/
theorem ergodic_stationary_saturated_ball_count_lower :
    (∀ x, (suspendedPacking x).Pairwise (fun p q => sqrt 2 ≤ dist p q) ∧
      ∀ p : EuclideanSpace ℝ (Fin 4), ∃ q∈suspendedPacking x, dist p q < sqrt 2) ∧
    (∀ (t : ℝ) (a : R3) (F : Packing4 → ℝ≥0∞),
      (∫⁻ x, F (translatePacking4 t a (suspendedPacking x)) ∂suspensionLaw) =
        ∫⁻ x, F (suspendedPacking x) ∂suspensionLaw) ∧
    (∀ D : Set Packing4, MeasurableSet (suspendedPacking ⁻¹' D) →
      (∀ (t : ℝ) (a : R3) (s : Packing4), translatePacking4 t a s∈D ↔ s∈D) →
      suspensionLaw (suspendedPacking ⁻¹' D)=0 ∨ suspensionLaw (suspendedPacking ⁻¹' D)=1) ∧
    ∃ c>0, ∀ R : ℝ, 16*Stacking.maxHeight ≤ R →
      c*R^7 ≤ Var[suspendedBallCount R;suspensionLaw] := by
  obtain ⟨hP,hS,hV⟩ := stationary_saturated_ball_count_lower
  exact ⟨hP,hS,suspended_packing_ergodic,hV⟩

#print axioms ergodic_stationary_saturated_ball_count_lower

end
end TSStack
