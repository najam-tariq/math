import NT.DynamicalSystems.BasinCrisis.Postcritical
import NT.DynamicalSystems.BasinCrisis.NoRotationFactor
import NT.DynamicalSystems.BasinCrisis.Barrier
import NT.DynamicalSystems.BasinCrisis.ExpandingFactor
import NT.DynamicalSystems.BasinCrisis.ReferenceStatistics

namespace BasinCrisis

open Set Function Filter MeasureTheory
open scoped Topology

/-- A certificate for the explicitly archived reference, including the
original topological basin contact and the almost-everywhere upper loss.
Persistence of a chaotic physical attractor for the fully coupled
perturbed families is a separate obligation. -/
theorem reference_aperiodic_loss_certificate {k : ℕ} (hk : 0<k)
    {δ ν : ℝ} (hδ : 0<δ) (hν : 0<ν) (hνu : ν<δ/(2*Real.pi))
    (hνirr : Irrational ν) :
    ∃ ε η ρ : ℝ, GoodParameters ε η ρ ∧
      (∀ μ : ℝ, |μ|≤ρ → μ<0 →
        MapsTo (reference k δ ν ε η μ) upperBand (openSlab 0 highTop) ∧
        (trapCore (reference k δ ν ε η μ) upperBand).Nonempty) ∧
      (trapCore (reference k δ ν ε η 0) upperBand ∩
        frontier (Enters (reference k δ ν ε η 0) upperBand)=range contact) ∧
      (∀ s∈range contact, ∀ n : ℕ, 0<n → ((reference k δ ν ε η 0)^[n]) s≠s) ∧
      (∀ α : ℝ, Irrational α → ∀ factor : State→Circle,
        ¬∀ s∈trapCore (reference k δ ν ε η 0) upperBand,
          factor (reference k δ ν ε η 0 s)=factor s+(α:Circle)) ∧
      (∀ μ : ℝ, 0<μ → |μ|≤ρ →
        ∀ᵐ x ∂(volume : Measure Circle), ∀ θ : Circle, ∀ z∈Icc bottom 2,
          ∃ N, ∀ n≥N, (((reference k δ ν ε η μ)^[n]) (x,θ,z))∈lowBand) := by
  obtain ⟨ε,η,ρ,P⟩ := exists_good_parameters
  refine ⟨ε,η,ρ,P,?_,P.critical_frontier_contact k δ ν,?_,?_,?_⟩
  · intro μ hμ hsign
    have hs := P.precritical_strict (k:=k) (δ:=δ) (ν:=ν) hμ hsign
    exact ⟨hs,trapCore_nonempty (reference_continuous _ _ _ _ _ _) (slab_compact _ _)
      upper_nonempty (fun _ h => openSlab_subset _ _ (hs h))⟩
  · rintro _ ⟨θ,rfl⟩ n hn
    exact no_periodic_contact k δ hνirr ε η θ hn
  · intro α hα factor
    exact P.critical_no_irrational_factor hδ hν hνu k hα factor
  · intro μ hμ hρ
    exact P.postcritical_ae_low hμ hρ hk δ ν

#print axioms reference_aperiodic_loss_certificate

end BasinCrisis
