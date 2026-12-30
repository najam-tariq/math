import NT.DynamicalSystems.BasinCrisis.NewtonWitnessedPhysicalBudget

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

set_option maxHeartbeats 1250000 in
set_option maxRecDepth 3700 in
/-- The movement on the next active strip only needs the displacement
on the refined direction strip and the scale on the refined scale
strip. The two parameter increments do not change under restriction. -/
theorem literal_witnessed_refined_movement_bound
    {A : NewtonDeckAmbient} {s w α β L e e' f f' δ ε ρ K t u C E : ℝ} {hw : 0 < w} {i : ℕ}
    {X : NewtonLiteralStage A s w α L e hw i} {X' : NewtonLiteralStage A s w α L e' hw (i+1)}
    {Y : NewtonLiteralStage A s w β L f hw i} {Y' : NewtonLiteralStage A s w β L f' hw (i+1)}
    (P : NewtonLiteralStepWitness X X' δ ε ρ K) (Q : NewtonLiteralStepWitness Y Y' δ ε ρ K)
    (ht : t ≤ newtonFiveWork s w i 2) (hu : u ≤ newtonFiveWork s w i 4)
    (hut : u < t) (hv : newtonFiveWork s w (i+1) 0 ≤ u)
    (hc : newtonPhysicalVariationSize (P.refinedPhysical ht-Q.refinedPhysical ht) ≤ C)
    (hη : ‖(newtonRestrict hu (P.η-Q.η)).val‖ ≤ E) :
    literalPairMovementSize X Y X' Y' ≤ max C (max (C/((t-u)/2)) (max E C)) := by
  let p := newtonDirectionRestrict ht P.p
  let q := newtonDirectionRestrict ht Q.p
  let x := X.old.correctionVector (ht.trans P.directionWidth) p
  let y := Y.old.correctionVector (ht.trans Q.directionWidth) q
  have hcv : newtonVectorSup (x-y) ≤ C := (le_max_left _ _).trans hc
  have hm : ‖P.p.2.2.2.1-Q.p.2.2.2.1‖ ≤ C := ((le_max_left _ _).trans (le_max_right _ _)).trans hc
  have ha : ‖P.p.2.2.2.2-Q.p.2.2.2.2‖ ≤ C := ((le_max_right _ _).trans (le_max_right _ _)).trans hc
  have hScale : ‖(newtonRestrict hu P.η-newtonRestrict hu Q.η).val‖ ≤ E := by
    rw [← map_sub]
    exact hη
  have hD := newtonCorrectionObservation_dist_le hut x y
    (newtonRestrict hu P.η) (newtonRestrict hu Q.η)
    P.p.2.2.2.1 Q.p.2.2.2.1 P.p.2.2.2.2 Q.p.2.2.2.2 hcv hScale hm ha
  let ox := newtonCorrectionObservation hut x (newtonRestrict hu P.η) P.p.2.2.2.1 P.p.2.2.2.2
  let oy := newtonCorrectionObservation hut y (newtonRestrict hu Q.η) Q.p.2.2.2.1 Q.p.2.2.2.2
  have hMove := (newtonActiveRestrict_dist_le hv ox oy).trans hD
  unfold literalPairMovementSize
  dsimp only
  rw [P.observed_refined_movement ht hu hut hv,Q.observed_refined_movement ht hu hut hv]
  with_reducible exact hMove

set_option maxHeartbeats 900000 in
/-- The actual next observation has a mixed movement bound after the
single Cauchy cost from the refined direction strip. -/
theorem literal_witnessed_refined_movement_powers
    {A : NewtonDeckAmbient} {s w α β L e e' f f' δ ε ρ K₀ K D E t u : ℝ} {hw : 0 < w} {i : ℕ}
    {X : NewtonLiteralStage A s w α L e hw i} {X' : NewtonLiteralStage A s w α L e' hw (i+1)}
    {Y : NewtonLiteralStage A s w β L f hw i} {Y' : NewtonLiteralStage A s w β L f' hw (i+1)}
    (P : NewtonLiteralStepWitness X X' δ ε ρ K₀) (Q : NewtonLiteralStepWitness Y Y' δ ε ρ K₀)
    (ht : t ≤ newtonFiveWork s w i 2) (hu : u ≤ newtonFiveWork s w i 4)
    (hut : u < t) (hv : newtonFiveWork s w (i+1) 0 ≤ u)
    (hPair : literalCenteredPairSize X Y ≤ D) (hE : 0 ≤ E) (hf : 0 ≤ f) (hK : 2 ≤ K)
    (hGap : 1/((t-u)/2) ≤ K)
    (hc : newtonPhysicalVariationSize (P.refinedPhysical ht-Q.refinedPhysical ht) ≤ K^134*(E+f*(D+|α-β|)))
    (hη : ‖(newtonRestrict hu (P.η-Q.η)).val‖ ≤ K^132*(E+f*(D+|α-β|))) :
    literalPairMovementSize X Y X' Y' ≤ K^135*(E+f*(D+|α-β|)) := by
  let W := E+f*(D+|α-β|)
  have hW : 0 ≤ W := add_nonneg hE (mul_nonneg hf (add_nonneg (dist_nonneg.trans hPair) (abs_nonneg _)))
  have hK₀ : 0 ≤ K := by linarith
  have hK₁ : 1 ≤ K := by linarith
  have hC : 0 ≤ K^134*W := mul_nonneg (pow_nonneg hK₀ 134) hW
  have h₁ : K^134*W ≤ K^135*W :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK₁ (by decide)) hW
  have h₂ : K^134*W/((t-u)/2) ≤ K^135*W := by
    calc
      _ = K^134*W*(1/((t-u)/2)) := by ring
      _ ≤ K^134*W*K := mul_le_mul_of_nonneg_left hGap hC
      _ = _ := by ring
  have h₃ : K^132*W ≤ K^135*W :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hK₁ (by decide)) hW
  have hOut := literal_witnessed_refined_movement_bound P Q ht hu hut hv hc hη
  exact hOut.trans (max_le h₁ (max_le h₂ (max_le h₃ h₁)))

#print axioms literal_witnessed_refined_movement_bound
#print axioms literal_witnessed_refined_movement_powers

end
end CoupledNewtonData
end BasinCrisis
