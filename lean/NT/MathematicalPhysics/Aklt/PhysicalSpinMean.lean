import NT.MathematicalPhysics.Aklt.SpinReversal

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory Matrix

namespace AKLT.CoarseRegion

open FiniteTensor

variable {d : ℕ}

/-- Uniform one-point bound even when the finite tensor's boundary
weight breaks spin reversal. The reversed law has the same interior
update specification, so the difference of the two means is small. -/
theorem actual_probe_direction_mean_bound (U : Finset (Base d)) (H : Finset (HubSlots U)) (n : ℕ)
    (ψ : State (Region U (8*(d+1))) (2*(d+1))) (hψ : ψ≠0)
    (hs : LocalSymmetry ψ) (hu : (∑ w, Complex.normSq (ψ w))=1)
    (hk : finiteHamiltonian (internalBonds U (8*(d+1))) (2*(d+1)) *ᵥ ψ=0)
    (p : PhysicalProbe U (8*(d+1))) (a : Fin 3)
    (hH : H⊆interiorHubs U (8*(d+1))) (hp : probeSupport U _ p⊆hubLayer U H n) :
    |∫ x, direction (physicalRead U (8*(d+1)) p x) a ∂finiteCoherentLaw (occupationCoeff ψ)| ≤
      ((probeSupport U (8*(d+1)) p).card : ℝ) * (1/2 : ℝ)^n := by
  let r := 8*(d+1)
  let μ := actualStaggeredHubLaw U r ψ
  let ν := μ.map spinFlip
  let ρ := finiteCoherentLaw (occupationCoeff ψ)
  let F := fun x => direction (physicalRead U r p x) a
  let unit := UnitObservable.ofSigned (fun w => direction w a) (continuous_direction a).measurable
    (fun w => sphere_direction_abs_le_one w a)
  let G := probeReduction U r unit p
  letI : IsProbabilityMeasure μ := actualStaggeredHubLaw_probability U r ψ hs hu
  have hm : Measurable (spinFlip (I:=HubSlots U)) := (spinFlip_preserving (HubSlots U)).measurable
  letI : IsProbabilityMeasure ν := Measure.isProbabilityMeasure_map hm.aemeasurable
  letI : IsProbabilityMeasure ρ := finiteCoherentLaw_probability ψ hs hu
  have hFc (w : Sphere) : unit.f (signSphere (-1) w)=1-unit.f w := by
    change (1+direction (signSphere (-1) w) a)/2 = 1-(1+direction w a)/2
    rw [direction_signSphere_neg]
    ring
  have hμ (v : HubSlots U) (hv : v∈H) : singleHubUpdate U r v ∘ₘ μ = μ :=
    region_actual_hub_update_invariant U r ψ hψ hs hk v ((mem_interiorHubs U r v).mp (hH hv))
  have hν (v : HubSlots U) (hv : v∈H) : singleHubUpdate U r v ∘ₘ ν = ν :=
    actualStaggeredHub_flip_update_invariant U r ψ hψ hs hk v ((mem_interiorHubs U r v).mp (hH hv))
  have hFlip : (∫ h, G.f h ∂ν) = 1 - ∫ h, G.f h ∂μ := by
    change (∫ h, G.f h ∂μ.map spinFlip) = _
    rw [integral_map hm.aemeasurable G.measurable_f.aestronglyMeasurable]
    calc
      _ = ∫ h, 1-G.f h ∂μ :=
        integral_congr_ae (ae_of_all _ (probeReduction_flip_complement U r unit hFc p))
      _ = _ := by
        rw [integral_sub (integrable_const 1) (G.integrable μ)]
        simp
  have hmF : Measurable F := (continuous_direction a).measurable.comp (measurable_physicalRead U r p)
  have hIF : Integrable F ρ := Integrable.of_bound hmF.aestronglyMeasurable 1
    (ae_of_all _ (fun x => sphere_direction_abs_le_one (physicalRead U r p x) a))
  have hOrig : (∫ h, G.f h ∂μ) = (1+∫ x, F x ∂ρ)/2 := by
    have he := actual_probe_one_moment U r ψ hψ hs hu hk p unit
    change (∫ x, (1+F x)/2 ∂ρ) = (∫ h, G.f h ∂μ) at he
    rw [←he,integral_div,integral_add (integrable_const 1) hIF]
    simp; rfl
  have hb := finite_hub_observable_comparison U H (probeSupport U r p) n hp μ ν hμ hν G
    (probeReduction_support U r unit p)
  rw [hFlip,hOrig] at hb
  have he : (1+∫ x, F x ∂ρ)/2 - (1-(1+∫ x, F x ∂ρ)/2) = ∫ x, F x ∂ρ := by ring
  rw [he] at hb
  exact hb

theorem actual_cube_direction_mean_bound (d N n : ℕ)
    (ψ : State (Region (cube d N) (8*(d+1))) (2*(d+1))) (hψ : ψ≠0)
    (hs : LocalSymmetry ψ) (hu : (∑ w, Complex.normSq (ψ w))=1)
    (hk : finiteHamiltonian (internalBonds (cube d N) (8*(d+1))) (2*(d+1)) *ᵥ ψ=0)
    (p : PhysicalProbe (cube d N) (8*(d+1))) (a : Fin 3)
    (hbox : ∀ j : Axis d, (n:ℤ)+1 ≤ Site.anchor (regionIndex (cube d N) (8*(d+1)) p).val j ∧
      Site.anchor (regionIndex (cube d N) (8*(d+1)) p).val j+(n:ℤ)+1 < (N:ℤ)) :
    |∫ x, direction (physicalRead (cube d N) (8*(d+1)) p x) a ∂finiteCoherentLaw (occupationCoeff ψ)| ≤
      2 * (1/2 : ℝ)^n := by
  let U := cube d N
  let r := 8*(d+1)
  let H := updatesAway U r ∅
  have hp : probeSupport U r p⊆hubLayer U H n := by
    intro v hv
    apply cube_hubLayer_of_margin N r ∅ n v
    · intro j
      have h := probeSupport_near_anchor U r p v hv j
      have hb := hbox j
      change (n:ℤ)+1 ≤ Site.anchor (regionIndex U r p).val j ∧
        Site.anchor (regionIndex U r p).val j+(n:ℤ)+1 < (N:ℤ) at hb
      omega
    · simp
  exact (actual_probe_direction_mean_bound U H n ψ hψ hs hu hk p a
    (updatesAway_subset U r ∅) hp).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast probeSupport_card U r p) (by positivity))

/-- The physical Cartesian quantum spin mean is uniformly small at
distance n from arbitrary admissible face data. -/
theorem actual_cube_quantum_mean_bound (d N n : ℕ)
    (ψ : State (Region (cube d N) (8*(d+1))) (2*(d+1))) (hψ : ψ≠0)
    (hs : LocalSymmetry ψ) (hu : (∑ w, Complex.normSq (ψ w))=1)
    (hk : finiteHamiltonian (internalBonds (cube d N) (8*(d+1))) (2*(d+1)) *ᵥ ψ=0)
    (p : PhysicalProbe (cube d N) (8*(d+1))) (a : Fin 3)
    (hbox : ∀ j : Axis d, (n:ℤ)+1 ≤ Site.anchor (regionIndex (cube d N) (8*(d+1)) p).val j ∧
      Site.anchor (regionIndex (cube d N) (8*(d+1)) p).val j+(n:ℤ)+1 < (N:ℤ)) :
    let v := regionIndex (cube d N) (8*(d+1)) p
    |cartesianExpectation (occupationCoeff ψ) (cartesianAt v a)| ≤
      spinScale (2*(d+1)) * (2 * (1/2 : ℝ)^n) := by
  dsimp only
  rw [cartesian_one_expectation,abs_mul,abs_of_nonneg (by unfold spinScale; positivity)]
  exact mul_le_mul_of_nonneg_left
    (actual_cube_direction_mean_bound d N n ψ hψ hs hu hk p a hbox) (by unfold spinScale; positivity)

#print axioms actual_probe_direction_mean_bound
#print axioms actual_cube_direction_mean_bound
#print axioms actual_cube_quantum_mean_bound

end AKLT.CoarseRegion
