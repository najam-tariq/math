import NT.DynamicalSystems.AutonomousAttractor.ResponseProductInvariantMeasure
import Mathlib.MeasureTheory.Constructions.Pi

namespace AutonomousStrange.BaseProjective

open Filter Function Set MeasureTheory
open scoped Topology
noncomputable section

/-- Spectral weak mixing for the real-time maps, formulated with actual
square-integrable eigenfunctions and per-time almost-everywhere identities. -/
def ProductSpectrallyWeakMixing (T : ℝ→ProductPhaseSpace→ProductPhaseSpace)
    (ν : Measure ProductPhaseSpace) : Prop :=
  ∀ (freq : ℝ) (f : ProductPhaseSpace→ℂ), Measurable f → MemLp f 2 ν →
    (∀ t, ∀ᵐ z ∂ν, f (T t z)=clockCharacter (freq*t)*f z) →
      ∃ z : ℂ, (f =ᵐ[ν] fun _ => z) ∧ (freq≠0 → z=0)

/-- A measurable Haar torus translation factor of the actual flow.
The time identity is allowed to hold only almost everywhere for each t. -/
structure ProductTorusFactor (T : ℝ→ProductPhaseSpace→ProductPhaseSpace)
    (ν : Measure ProductPhaseSpace) (k : ℕ) where
  map : ProductPhaseSpace→(Fin k→UnitAddCircle)
  frequency : Fin k→ℝ
  preserves : MeasurePreserving map ν (Measure.pi (fun _ : Fin k => (volume : Measure UnitAddCircle)))
  covariance : ∀ t, ∀ᵐ z ∂ν, ∀ j,
    map (T t z) j=map z j+((frequency j*t:ℝ):UnitAddCircle)

/-- Pulling back a coordinate character excludes every nontrivial
finite-dimensional Haar torus translation factor. -/
theorem no_productTorusFactor_of_spectral {T : ℝ→ProductPhaseSpace→ProductPhaseSpace}
    {ν : Measure ProductPhaseSpace} [IsProbabilityMeasure ν]
    (hSpectral : ProductSpectrallyWeakMixing T ν) {k : ℕ} (hk : 0<k) :
    ¬ Nonempty (ProductTorusFactor T ν k) := by
  rintro ⟨F⟩
  letI : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
  let j : Fin k := ⟨0,hk⟩
  let a (z : ProductPhaseSpace) := F.map z j
  have hA : MeasurePreserving a ν (volume : Measure UnitAddCircle) :=
    (measurePreserving_eval (fun _ : Fin k => (volume : Measure UnitAddCircle)) j).comp F.preserves
  let f (z : ProductPhaseSpace) : ℂ := phaseCircle (a z)
  have hϕ : Continuous (fun x : UnitAddCircle => (phaseCircle x:ℂ)) :=
    continuous_subtype_val.comp phaseCircle.continuous
  have hf : Measurable f := hϕ.measurable.comp hA.measurable
  have hLp : MemLp f 2 ν := MemLp.of_bound hf.aestronglyMeasurable (1:ℝ)
    (Eventually.of_forall fun z => (Circle.norm_coe (phaseCircle (a z))).le)
  have he (t : ℝ) : ∀ᵐ z ∂ν, f (T t z)=clockCharacter (F.frequency j*t)*f z := by
    filter_upwards [F.covariance t] with z hz
    change (phaseCircle (F.map (T t z) j):ℂ) =
      clockCharacter (F.frequency j*t) * (phaseCircle (F.map z j):ℂ)
    rw [hz j,phaseCircle_add,Circle.coe_mul,phaseCircle_coe_character,mul_comm]
  obtain ⟨z,hz,_⟩ := hSpectral (F.frequency j) f hf hLp he
  have hMapped : ∀ᵐ x ∂Measure.map a ν, (phaseCircle x:ℂ)=z :=
    (ae_map_iff hA.measurable.aemeasurable (measurableSet_eq_fun hϕ.measurable measurable_const)).2 hz
  have hFiber : ∀ᵐ x ∂(volume : Measure UnitAddCircle), (phaseCircle x:ℂ)=z := by
    rwa [hA.map_eq] at hMapped
  obtain ⟨x,hx⟩ := hFiber.exists
  letI : NoAtoms (volume : Measure UnitAddCircle) := ⟨fun a => by
    rw [← Metric.closedBall_zero (x := a),AddCircle.volume_closedBall]
    simp⟩
  have hn : ∀ᵐ y ∂(volume : Measure UnitAddCircle), y≠x := (volume : Measure UnitAddCircle).ae_ne x
  obtain ⟨y,hy,hne⟩ := (hFiber.and hn).exists
  exact hne (phaseCircle.injective (Subtype.ext (hy.trans hx.symm)))

#print axioms no_productTorusFactor_of_spectral

end
end AutonomousStrange.BaseProjective
