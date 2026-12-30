import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveSecondOverlapIntervals

namespace AutonomousStrange.BaseProjective

open Set Function
noncomputable section

/-- The finite excursion obstruction is independent of the level.
It uses the actual overlap identity and density of the interior
of the relevant projected overlap. -/
theorem critical_excursion_obstruction (b : ℝ) (p : Parameter) (J I : Set UnitAddCircle)
    (n : ℕ) (hπ : Prod.fst '' criticalOverlap b p J n ⊆ closure I)
    (z : Torus) (hz : z.1∈J) (hNo : z.1∉closure I) :
    ¬ ((((baseReturn p).symm^[n-1]) z).2∈firstContracting b ∧
       (((baseReturn p)^[n+1]) z).2∈firstExpanding b) := by
  let F := baseReturn p
  let a := (F.symm^[n-1]) z
  let c := (F^[n+1]) z
  rintro ⟨hC,hE⟩
  have ha : (F^[n-1]) a=z := F.right_inv.iterate _ _
  have hc : (F.symm^[n+1]) c=z := F.left_inv.iterate _ _
  have hp : ((F^[n-1]) a).1=phaseOrbit p a.1 (n-1) := baseReturn_first_iterate p a (n-1)
  have hq : ((F.symm^[n+1]) c).1=backPhaseOrbit p c.1 (n+1) :=
    baseReturn_symm_first_iterate p c (n+1)
  have hA : a∈criticalForwardSeed b p J n := by
    refine ⟨?_,hC⟩
    change phaseOrbit p a.1 (n-1)∈J
    rwa [← hp,ha]
  have hB : c∈criticalBackwardSeed b p J n := by
    refine ⟨?_,hE⟩
    change backPhaseOrbit p c.1 (n+1)∈J
    rwa [← hq,hc]
  exact hNo (hπ ⟨z,⟨⟨a,hA,ha⟩,⟨c,hB,hc⟩⟩,rfl⟩)

/-- The actual raw second projection is contained in the closure of
I₂. Its endpoints are accounted for by the four certified closed
interval lifts. -/
theorem secondOverlap_projection_subset_closure (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m L : ℕ} (hM : 0 < M) (hm : M < m)
    (hL : 7*(M+2) ≤ L) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    SecondOverlapOrbitControl b p M m L →
    Prod.fst '' secondOverlap b p M m ⊆ closure (secondHigherCritical b p M m) := by
  dsimp only
  have hb₀ : 0 < b := by linarith
  let p : Parameter := (α,scaleAnisotropy b hb₀,τ)
  intro hc θ hθ
  have hJ : θ∈firstHigherCritical b p M := by
    obtain ⟨z,hz,rfl⟩ := hθ
    exact criticalOverlap_phase_mem b p _ m hz
  have hC := firstHigherCritical_subset_initial b p M hJ
  rw [firstCritical_four_arcs b τ hb hτ] at hC
  obtain ⟨i,u,hu,rfl⟩ := mem_iUnion.mp hC
  have huRaw : u∈secondRawHigherArcLift b p M m i := ⟨⟨hu,hJ⟩,hθ⟩
  obtain ⟨l,r,_,_,hlr,hraw,hlift,_,_⟩ := secondHigherArcLift_geometry b α τ hb hτ hM hm hL i hc
  have hclosed : u∈closure (secondHigherArcLift b p M m i) := by
    rw [hlift,closure_Ioo hlr.ne,← hraw]
    exact huRaw
  have hsub : secondHigherArcLift b p M m i ⊆
      ((↑) : ℝ→UnitAddCircle) ⁻¹' secondHigherCritical b p M m := inter_subset_right
  exact ((closure_mono hsub).trans ((AddCircle.continuous_mk' (1:ℝ)).closure_preimage_subset _)) hclosed

/-- The second-level finite excursion obstruction, including the
boundary of its actual raw projection. -/
theorem firstHigher_excursion_obstruction (b α τ : ℝ) (hb : 24 ≤ b)
    (hτ : τ∈initialTwistWindow) {M m L : ℕ} (hM : 0 < M) (hm : M < m)
    (hL : 7*(M+2) ≤ L) :
    let p : Parameter := (α,scaleAnisotropy b (by linarith),τ)
    SecondOverlapOrbitControl b p M m L →
    ∀ z : Torus, z.1∈firstHigherCritical b p M → z.1∉closure (secondHigherCritical b p M m) →
      ¬ ((((baseReturn p).symm^[m-1]) z).2∈firstContracting b ∧
         (((baseReturn p)^[m+1]) z).2∈firstExpanding b) := by
  dsimp only
  intro hc
  exact critical_excursion_obstruction b _ _ _ m
    (secondOverlap_projection_subset_closure b α τ hb hτ hM hm hL hc)

#print axioms critical_excursion_obstruction
#print axioms secondOverlap_projection_subset_closure
#print axioms firstHigher_excursion_obstruction

end
end AutonomousStrange.BaseProjective
