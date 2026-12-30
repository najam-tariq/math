import NT.DynamicalSystems.BasinCrisis.NewtonRealizedAngleFamily
import NT.DynamicalSystems.BasinCrisis.NewtonPairedLiteralSeed

namespace BasinCrisis
namespace CoupledNewtonData

open Set Metric Filter Finset MeasureTheory
open scoped Topology

noncomputable section

/-- A family realized with one tolerance and movement schedule on
an entire good rotation set. -/
structure NewtonPairedAngleFamily (A : NewtonDeckAmbient) (s w L δ ε ρ D : ℝ)
    (hw : 0 < w) (S : Set ℝ) where
  cost : ℕ → ℝ
  error : ℕ → ℝ
  movement : ℕ → ℝ
  error_limit : Tendsto error atTop (𝓝 0)
  traces : ∀ θ ∈ S, NewtonLiteralAngleTrajectory A s w θ L δ ε ρ D hw cost error
  paired : ∀ α (hα : α ∈ S) β (hβ : β ∈ S) i,
    NewtonLiteralPairResidual ((traces α hα).states i) ((traces β hβ).states i) (error i*|α-β|) ∧
    literalCenteredPairSize ((traces α hα).states i) ((traces β hβ).states i) ≤
      ∑ j ∈ range i, movement j*|α-β|
  limit_distance : ∀ α (hα : α ∈ S) β (hβ : β ∈ S),
    dist (newtonCenterAngle α (traces α hα).limit) (newtonCenterAngle β (traces β hβ).limit) ≤
      (1/2)*dist α β

namespace NewtonPairedAngleFamily

variable {A : NewtonDeckAmbient} {s w L δ ε ρ D : ℝ} {hw : 0 < w} {S : Set ℝ}

/-- The physical angular parameter is the limit's actual fifth
coordinate. Its arbitrary extension off the good set is unused. -/
def physicalAngle (F : NewtonPairedAngleFamily A s w L δ ε ρ D hw S) (θ : ℝ) : ℝ := by
  classical
  exact if hθ : θ ∈ S then (F.traces θ hθ).limit.2.2.2.2.re else θ

theorem physicalAngle_eq (F : NewtonPairedAngleFamily A s w L δ ε ρ D hw S) {θ : ℝ}
    (hθ : θ ∈ S) : F.physicalAngle θ = (F.traces θ hθ).limit.2.2.2.2.re := by
  simp only [physicalAngle,dif_pos hθ]

theorem physicalAngle_correction (F : NewtonPairedAngleFamily A s w L δ ε ρ D hw S)
    {α β : ℝ} (hα : α ∈ S) (hβ : β ∈ S) :
    dist (F.physicalAngle α-α) (F.physicalAngle β-β) ≤ (1/2)*dist α β := by
  rw [F.physicalAngle_eq hα,F.physicalAngle_eq hβ]
  exact newtonAngularCorrection_dist_le _ _ (F.limit_distance α hα β hβ)

end NewtonPairedAngleFamily

set_option maxHeartbeats 2650000 in
set_option maxRecDepth 4700 in
/-- Choose one error and movement schedule before building any seed
for the good rotation set. The supplied seed jet tests initialize
the actual mixed recurrence for that same family. -/
theorem literal_uniform_small_seed_angle_family
    {A : NewtonDeckAmbient} {s w a lo hi L δ ε r C D γ τ ηref : ℝ} {n : ℕ} {hw : 0 < w}
    (hA : NewtonAmbientReal A) (hs : 0 < s) (ha : s+w ≤ 1) (hOuter : newtonFiveOuter s w 0 ≤ a)
    (hL : 3 ≤ L) (hε : 0 < ε) (hC : 0 ≤ C) (hD : 0 < D) (hγ : 0 < γ) (hn : τ ≤ n) :
    ∃ b σ₀ : ℝ, 0 < b ∧ 0 < σ₀ ∧
      ∀ σ σ₂ ρ Dangle : ℝ, 0 ≤ σ → σ ≤ σ₀ → 0 ≤ ρ → ρ ≤ b →
        0 ≤ σ₂ → σ₂+C*D ≤ b → 0 ≤ Dangle →
        3*Dangle+σ/((newtonSeedMidWidth s w-newtonFiveWork s w 0 0)/2)/2 ≤ 2*σ₀ →
        ρ+2*(hi-lo)+D ≤ r →
      ∀ tube : ∀ θ ∈ Icc lo hi, NewtonLiteralTubeData A a θ L δ ε r C σ σ₂ ρ D,
        (∀ θ ∈ Icc lo hi, NewtonProjectedScaleJets A a θ r C) →
        (∀ θ ∈ Icc lo hi, ∀ z ∈ fourierStrip (newtonMeasuredOuter s w 0),
          ‖A.G (newtonSeedInput θ z)-complexLiteralReference L δ ε ηref (newtonSeedInput θ z)‖ ≤ σ) →
        (∀ θ ∈ Icc lo hi, ∀ z : fourierStrip (newtonMeasuredOuter s w 0),
          ‖A.first (newtonSeedInput θ z) newtonAmbientAngleUnit-newtonTangentUnit‖ ≤ 2*σ₀) →
        (∀ θ ∈ Icc lo hi, ∀ z : fourierStrip (newtonMeasuredOuter s w 0),
          ‖A.second (newtonSeedInput θ z) ((0,0,1):NewtonParameterizedState)‖ ≤ Dangle) →
        Nonempty (NewtonPairedAngleFamily A s w L δ ε ρ D hw (Icc lo hi ∩ diophantineAngles γ τ)) := by
  classical
  obtain ⟨b,σ₀,hb,_,hσ₀,hσ₁,hChoose⟩ :=
    choose_literal_mixed_mesh_budgets (n:=n) (m:=1820) hs hw hε hC hD hγ (newtonPairedLossPrefactor_nonneg n)
  refine ⟨b,σ₀,hb,hσ₀,?_⟩
  intro σ σ₂ ρ Dangle hσ hσsmall hρ hρb hσ₂ hDr hDangle hSeedMix hRoom tube higher hVal hCol hDer
  obtain ⟨K,E,movement,hE,base,pair⟩ := hChoose ρ σ₂ hρ hρb hσ₂ hDr
  let S := Icc lo hi ∩ diophantineAngles γ τ
  let hRa : newtonMeasuredOuter s w 0 ≤ a := hOuter
  have hσρ (θ : ℝ) (hθ : θ ∈ Icc lo hi) : σ ≤ ρ :=
    (le_add_of_nonneg_right (mul_nonneg hC hD.le)).trans (tube θ hθ).jetRoom
  have hSeedC : 2*σ ≤ E 0 := (mul_le_mul_of_nonneg_left hσsmall (by norm_num)).trans hE
  let ready (θ : ℝ) (hθ : θ ∈ S) : NewtonReadyAngleSeed (hw:=hw) (tube θ hθ.1) hRa (E 0) :=
    Classical.choice (literal_ready_angle_seed hA (tube θ hθ.1) hRa hL hσ (hσsmall.trans hσ₁)
      (hσρ θ hθ.1) hSeedC (hVal θ hθ.1))
  let seed (θ : ℝ) (hθ : θ ∈ S) := (ready θ hθ).stage
  have hSeed (θ : ℝ) (hθ : θ ∈ S) : (seed θ hθ).view = newtonActiveSeed (newtonFiveWork s w 0 0) θ :=
    (ready θ hθ).stage_view
  have hSeedTube (θ : ℝ) (hθ : θ ∈ Icc lo hi) (z : fourierStrip (newtonMeasuredOuter s w 0)) :
      newtonSeedInput θ z ∈ A.tube :=
    (tube θ hθ).jets.tube z (z.property.le.trans hRa) (mem_closedBall_self (tube θ hθ).jets.radius)
  have hInit (α : ℝ) (hα : α ∈ S) (β : ℝ) (hβ : β ∈ S) :
      NewtonLiteralPairResidual (seed α hα) (seed β hβ) (E 0*|α-β|) :=
    literal_ready_seed_pair_residual hA (tube α hα.1) (tube β hβ.1) hRa (ready α hα) (ready β hβ)
      hα.1 hβ.1 hL hσ (hσsmall.trans hσ₁) (hσρ α hα.1) hDangle hVal hSeedTube
      (fun θ hθ z => (hCol θ hθ z).trans hE) hDer (hSeedMix.trans hE)
  have hPairRoom (α : ℝ) (hα : α ∈ S) (β : ℝ) (hβ : β ∈ S) : ρ+2*|α-β|+D ≤ r := by
    have hα' := hα.1
    have hβ' := hβ.1
    have h : |α-β| ≤ hi-lo := abs_le.mpr ⟨by linarith [hα'.1,hβ'.2],by linarith [hα'.2,hβ'.1]⟩
    exact (show ρ+2*|α-β|+D ≤ ρ+2*(hi-lo)+D by linarith).trans hRoom
  obtain ⟨family,_,hPaired,hDistance⟩ := literal_realized_angle_family_from_budgets
    hs ha hOuter hγ (show S ⊆ _ from inter_subset_right) hn hε hPairRoom
    (fun θ hθ => tube θ hθ.1) (fun θ hθ => higher θ hθ.1) base pair seed hSeed hInit
  exact ⟨⟨K,E,movement,base.error_limit,family,hPaired,hDistance⟩⟩

#print axioms NewtonPairedAngleFamily.physicalAngle_correction
#print axioms literal_uniform_small_seed_angle_family

end
end CoupledNewtonData
end BasinCrisis
