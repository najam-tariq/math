import NT.MathematicalPhysics.Aklt.CoarseGibbsInvariance
import NT.MathematicalPhysics.Aklt.CoarseSweep

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory Matrix

namespace AKLT.CoarseRegion

open FiniteTensor

variable {d : ℕ}

noncomputable def interiorHubs (U : Finset (Base d)) (r : ℕ) : Finset (HubSlots U) := by
  classical
  exact univ.filter (fun v => ¬BoundaryHub U (regionIndex U r (Sum.inl v)))

theorem mem_interiorHubs (U : Finset (Base d)) (r : ℕ) (v : HubSlots U) :
    v∈interiorHubs U r ↔ ¬BoundaryHub U (regionIndex U r (Sum.inl v)) := by
  classical
  simp [interiorHubs]

noncomputable def actualStaggeredHubLaw (U : Finset (Base d)) (r : ℕ)
    (ψ : State (Region U r) (2*(d+1))) : Measure (HubDirections U) :=
  Measure.map (staggerHubs U r ∘ readHubs U r) (finiteCoherentLaw (occupationCoeff ψ))

theorem actualStaggeredHubLaw_probability (U : Finset (Base d)) (r : ℕ)
    (ψ : State (Region U r) (2*(d+1))) (hs : LocalSymmetry ψ)
    (hu : (∑ w, Complex.normSq (ψ w))=1) :
    IsProbabilityMeasure (actualStaggeredHubLaw U r ψ) := by
  letI := finiteCoherentLaw_probability ψ hs hu
  exact Measure.isProbabilityMeasure_map
    (((staggerHubs_preserving U r).measurable.comp (measurable_readHubs U r)).aemeasurable)

/-- For the two actual finite AKLT hub laws, with arbitrary admissible
boundary tensors, one coupling works simultaneously at every site in
a protected layer. It is built with precisely n finite sweeps. -/
theorem actualStaggeredHubs_coupling_decay (U : Finset (Base d)) (n : ℕ)
    (ψ φ : State (Region U (8*(d+1))) (2*(d+1)))
    (hψ : ψ≠0) (hφ : φ≠0)
    (hsψ : LocalSymmetry ψ) (hsφ : LocalSymmetry φ)
    (huψ : (∑ w, Complex.normSq (ψ w))=1) (huφ : (∑ w, Complex.normSq (φ w))=1)
    (hkψ : finiteHamiltonian (internalBonds U (8*(d+1))) (2*(d+1)) *ᵥ ψ=0)
    (hkφ : finiteHamiltonian (internalBonds U (8*(d+1))) (2*(d+1)) *ᵥ φ=0) :
    let r := 8*(d+1)
    let H := interiorHubs U r
    ∃ Q : Measure (HubDirections U × HubDirections U), IsProbabilityMeasure Q ∧
      Q.map Prod.fst = actualStaggeredHubLaw U r ψ ∧ Q.map Prod.snd = actualStaggeredHubLaw U r φ ∧
      ∀ v∈hubLayer U H n, disagreementProfile U Q v ≤ (1/2 : ℝ≥0∞)^n := by
  dsimp only
  let r := 8*(d+1)
  letI := actualStaggeredHubLaw_probability U r ψ hsψ huψ
  letI := actualStaggeredHubLaw_probability U r φ hsφ huφ
  refine finite_hub_coupling_decay U (interiorHubs U r) n
    (actualStaggeredHubLaw U r ψ) (actualStaggeredHubLaw U r φ) ?_ ?_
  · intro v hv
    exact region_actual_hub_update_invariant U r ψ hψ hsψ hkψ v ((mem_interiorHubs U r v).mp hv)
  · intro v hv
    exact region_actual_hub_update_invariant U r φ hφ hsφ hkφ v ((mem_interiorHubs U r v).mp hv)

#print axioms actualStaggeredHubLaw_probability
#print axioms actualStaggeredHubs_coupling_decay

end AKLT.CoarseRegion
