import NT.DynamicalSystems.BasinCrisis.NewtonRefinedPairMovement

namespace BasinCrisis
namespace CoupledNewtonData

open Metric

noncomputable section

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 4100 in
/-- The refined comparison bounds the change of the actual mesh
observation. This is the movement term in the centered-state
recurrence of the two realized sequences. -/
theorem literal_witnessed_mesh_movement
    {A : NewtonDeckAmbient} {s w α β L e e' f f' δ ε ρ K₀ D E r a C K : ℝ}
    {hw : 0 < w} {i : ℕ}
    {X : NewtonLiteralStage A s w α L e hw i} {X' : NewtonLiteralStage A s w α L e' hw (i+1)}
    {Y : NewtonLiteralStage A s w β L f hw i} {Y' : NewtonLiteralStage A s w β L f' hw (i+1)}
    (P : NewtonLiteralStepWitness X X' δ ε ρ K₀) (Q : NewtonLiteralStepWitness Y Y' δ ε ρ K₀)
    (hs : 0 < s) (hw₁ : w ≤ 1) (ha : newtonFiveWork s w i 0 ≤ a)
    (hPair : literalCenteredPairSize X Y ≤ D)
    (hXseed : dist X.view (newtonActiveSeed (newtonFiveWork s w i 0) α) ≤ ρ)
    (hYseed : dist Y.view (newtonActiveSeed (newtonFiveWork s w i 0) β) ≤ ρ)
    (hρ : ρ ≤ 1/16) (hRoom : ρ+D+|α-β| ≤ r)
    (jets : NewtonUniformSeedJets A a β r C) (hCk : C ≤ K) (hK : 2 ≤ K)
    (hK₀ : 0 ≤ K₀) (hOld : K₀ ≤ K) (hE : 0 ≤ E) (he : 0 ≤ e) (hf : 0 ≤ f)
    (hCauchy : ∀ k, 1/((newtonFiveWork s w i k-newtonFiveWork s w i (k+1))/2) ≤ K₀)
    (ht : newtonDifferenceTopWidth s w i 3 ≤ newtonFiveWork s w i 2)
    (hu : newtonDifferenceScaleWidth s w i 2 ≤ newtonFiveWork s w i 4)
    (hDir : newtonDirectionSize (newtonDirectionRestrict ht (P.p-Q.p)) ≤ K^130*(E+f*(D+|α-β|)))
    (hScale : ‖(newtonRestrict hu (P.η-Q.η)).val‖ ≤ K^132*(E+f*(D+|α-β|))) :
    literalPairMovementSize X Y X' Y' ≤ K^135*(E+f*(D+|α-β|)) ∧
      literalCenteredPairSize X' Y' ≤ D+K^135*(E+f*(D+|α-β|)) := by
  let T := newtonDifferenceTopWidth s w i 3
  let U := newtonDifferenceScaleWidth s w i 2
  let W := newton_difference_widths hs hw hw₁ i
  have h₄ := newtonFiveWork_lt (s:=s) hw i 3
  have hUT : U < T := (lt_of_le_of_lt hu h₄).trans W.direction_above_height
  have hg : 1/((T-U)/2) ≤ K := by
    have hw' : newtonFiveWork s w i 3 ≤ T := W.direction_above_height.le
    exact (one_div_le_one_div_of_le (half_pos (sub_pos.mpr h₄)) (by linarith)).trans
      ((hCauchy 3).trans hOld)
  have hP := literal_witnessed_physical_budget P Q ht ha hPair hXseed hYseed hρ hRoom jets
    hCk hK hK₀ hOld hE he hf hCauchy hDir
  have hMove := literal_witnessed_refined_movement_powers P Q ht hu hUT W.scale_above_restart.le
    hPair hE hf hK hg hP.2.2 hScale
  exact ⟨hMove,(literalCenteredPair_next_le X Y X' Y').trans (add_le_add hPair hMove)⟩

#print axioms literal_witnessed_mesh_movement

end
end CoupledNewtonData
end BasinCrisis
