import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveTerminalSeedEstimates

namespace AutonomousStrange.BaseProjective

open Set SeparatedExcursions
noncomputable section

/-- A live terminal scheme produces actual seed trajectories and
the inclusion of their raw overlap in the shorter parent. -/
structure TerminalOverlapStage (b : ℝ) (p : Parameter) {ι : Type*} [LinearOrder ι] [OrderBot ι] [Fintype ι]
    (level : ι→Set UnitAddCircle) (size horizon : ι→ℕ)
    (previous parent : Set UnitAddCircle) (split next : ℕ) : Prop where
  scheme : TerminalSeedScheme b p level size horizon parent split next
  nested : criticalOverlap b p parent next⊆criticalOverlap b p previous split
  leg : ∀ inv, ∀ z∈(if inv then criticalBackwardSeed b p parent next
      else criticalForwardSeed b p parent next),
    TerminalSeedOrbit b p level size horizon split next z inv

/-- No stage number is used in passing from the phase scheme to
both actual legs or to nesting of the overlaps. -/
theorem terminalOverlapStage_of_scheme {ι : Type*} [LinearOrder ι] [OrderBot ι] [Fintype ι]
    (b α τ : ℝ) (hb : 24 ≤ b)
    {level : ι→Set UnitAddCircle} {size horizon : ι→ℕ} {previous parent : Set UnitAddCircle}
    {split next : ℕ} (hsp : 0 < split) (hn : split < next) (hsub : parent⊆previous) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    TerminalSeedScheme b p level size horizon parent split next →
    TerminalOverlapStage b p level size horizon previous parent split next := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  intro hs
  have hf (z : Torus) (hz : z∈criticalForwardSeed b p parent next) :
      TerminalSeedOrbit b p level size horizon split next z false :=
    terminalSeed_orbit_of_scheme b α τ hb hsp hn z false hs hz.2 hz.1
  have hB (z : Torus) (hz : z∈criticalBackwardSeed b p parent next) :
      TerminalSeedOrbit b p level size horizon split next z true :=
    terminalSeed_orbit_of_scheme b α τ hb hsp hn z true hs hz.2 hz.1
  refine ⟨hs,criticalOverlap_subset_of_split_bands b p hsp hn.le hsub
    (fun z hz => (hf z hz).splitGood) (fun z hz => (hB z hz).splitGood),?_⟩
  intro inv z hz
  cases inv
  · exact hf z hz
  · exact hB z hz

#print axioms terminalOverlapStage_of_scheme

end
end AutonomousStrange.BaseProjective
