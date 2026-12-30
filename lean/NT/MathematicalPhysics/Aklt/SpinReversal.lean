import NT.MathematicalPhysics.Aklt.CartesianSpinMoments

open Finset MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal ProbabilityTheory Matrix

namespace AKLT.CoarseRegion

open FiniteTensor

variable {d : ℕ}

/-- The same antipodal reflection applied to every coordinate. -/
noncomputable def spinFlip {I : Type*} (x : I → Sphere) : I → Sphere :=
  fun i => signSphere (-1) (x i)

theorem spinFlip_preserving (I : Type*) [Fintype I] :
    MeasurePreserving (spinFlip (I:=I)) (sphereProduct I) (sphereProduct I) :=
  measurePreserving_pi _ _ (fun _ => signSphere_preserving (-1))

theorem spinFlip_integral {I : Type*} [Fintype I] (F : (I → Sphere) → ℝ) (hF : Measurable F) :
    (∫ x, F (spinFlip x) ∂sphereProduct I) = ∫ x, F x ∂sphereProduct I := by
  have hp := spinFlip_preserving I
  have h := integral_map (μ:=sphereProduct I) hp.measurable.aemeasurable hF.aestronglyMeasurable
  rw [hp.map_eq] at h
  exact h.symm

@[simp] theorem spinFlip_involutive {I : Type*} (x : I → Sphere) : spinFlip (spinFlip x)=x := by
  funext i
  exact signSphere_involutive (-1) (x i)

@[simp] theorem direction_signSphere_neg (w : Sphere) (a : Fin 3) :
    direction (signSphere (-1) w) a = -direction w a := by
  rw [signSphere_direction (-1) (Or.inr rfl),neg_one_mul]

theorem staggerHubs_spinFlip (U : Finset (Base d)) (r : ℕ) (h : HubDirections U) :
    staggerHubs U r (spinFlip h) = spinFlip (staggerHubs U r h) := by
  funext a
  by_cases ht : regionSign U r (regionIndex U r (Sum.inl a))=1
  · simp [staggerHubs,spinFlip,signSphere,ht]
  · simp [staggerHubs,spinFlip,signSphere,ht,show (-1:ℝ)≠1 by norm_num]

theorem coarseTransferWeight_spinFlip (U : Finset (Base d)) (r : ℕ) (h : HubDirections U)
    (c : Eligible U) : coarseTransferWeight U r (spinFlip h) c = coarseTransferWeight U r h c := by
  simp only [coarseTransferWeight,spinFlip,dot,direction_signSphere_neg,neg_mul_neg]

private theorem map_involution_withDensity {X : Type*} [MeasurableSpace X] (ρ : Measure X)
    (g : X → X) (hg : MeasurePreserving g ρ ρ) (hinv : Function.Involutive g)
    (D : X → ℝ≥0∞) (hD : Measurable D) :
    (ρ.withDensity D).map g = ρ.withDensity (fun x => D (g x)) := by
  ext s hs
  rw [Measure.map_apply hg.measurable hs,withDensity_apply _ (hg.measurable hs),
    withDensity_apply _ hs,←lintegral_indicator (hg.measurable hs),←lintegral_indicator hs]
  let F := s.indicator (fun x => D (g x))
  have hF : Measurable F := (hD.comp hg.measurable).indicator hs
  calc
    _ = ∫⁻ x, F (g x) ∂ρ := by
      apply lintegral_congr
      intro x
      by_cases h : g x∈s
      · exact (indicator_of_mem (show x∈g ⁻¹' s from h) D).trans
          (by simp [F,indicator_of_mem h,hinv x])
      · exact (indicator_of_notMem (show x∉g ⁻¹' s from h) D).trans
          (by simp [F,indicator_of_notMem h])
    _ = _ := hg.lintegral_comp hF

/-- Reversing all spins only reverses the boundary weight: it
does not change the couplings or the reference product law. -/
theorem coarseBoundaryLaw_map_spinFlip (U : Finset (Base d)) (r : ℕ)
    (B : HubDirections U → ℝ) (hB : Measurable B) :
    (coarseBoundaryLaw U r B).map spinFlip = coarseBoundaryLaw U r (fun h => B (spinFlip h)) := by
  have hp : MeasurePreserving spinFlip (hubSphereLaw U) (hubSphereLaw U) := spinFlip_preserving (HubSlots U)
  unfold coarseBoundaryLaw
  rw [map_involution_withDensity _ _ hp
    spinFlip_involutive _ (coarseBoundaryDensity_measurable U r B hB)]
  apply congrArg ((hubSphereLaw U).withDensity)
  funext h
  simp only [coarseBoundaryDensity,coarseTransferWeight_spinFlip]

theorem actualStaggeredHub_flip_update_invariant (U : Finset (Base d)) (r : ℕ)
    (ψ : State (Region U r) (2*(d+1))) (hψ : ψ≠0)
    (hs : LocalSymmetry ψ) (hk : finiteHamiltonian (internalBonds U r) (2*(d+1)) *ᵥ ψ=0)
    (v : HubSlots U) (hv : ¬ BoundaryHub U (regionIndex U r (Sum.inl v))) :
    let ν := (actualStaggeredHubLaw U r ψ).map spinFlip
    singleHubUpdate U r v ∘ₘ ν = ν := by
  obtain ⟨B,hB,hBnonneg,hdep,hρ⟩ := region_staggered_hub_gibbs U r ψ hψ hs hk
  change actualStaggeredHubLaw U r ψ=coarseBoundaryLaw U r B at hρ
  dsimp only
  rw [hρ,coarseBoundaryLaw_map_spinFlip U r B hB]
  refine singleHubUpdate_preserves_boundaryLaw U r v hv _
    (hB.comp (spinFlip_preserving (HubSlots U)).measurable) (fun h => hBnonneg _) ?_
  intro h h' he
  apply hdep
  intro a ha
  simp only [spinFlip,he a ha]

theorem sphereChainWeight_spinFlip (U : Finset (Base d)) (r : ℕ)
    (h : Directions (Region U r)) (c : ChainKey d) :
    sphereChainWeight U r (spinFlip h) c = sphereChainWeight U r h c := by
  classical
  unfold sphereChainWeight
  apply prod_congr rfl
  intro e he
  have heq (v : Region U r) (i : Fin 3) :
      staggeredSphereDirection U r (spinFlip h) v i = -staggeredSphereDirection U r h v i := by
    simp only [staggeredSphereDirection,spinFlip,direction_signSphere_neg,mul_neg]
  simp only [dot,heq,neg_mul_neg]

private theorem pasteDirections_spinFlip (U : Finset (Base d)) (r : ℕ)
    (h : HubDirections U) (b : InteriorDirections U r) :
    pasteDirections U r (spinFlip h,fun c => spinFlip (b c)) =
      spinFlip (pasteDirections U r (h,b)) := by
  funext a
  obtain ⟨p,rfl⟩ := (regionIndex U r).surjective a
  rcases p with v|⟨c,i⟩
  · simp only [pasteDirections_hub,spinFlip]
  · simp only [pasteDirections_node,spinFlip]

theorem chainAt_spinFlip (U : Finset (Base d)) (r : ℕ) (h : HubDirections U)
    (c : Eligible U) (b : ChainDirections d r) :
    chainAt U r (spinFlip h) c (spinFlip b) = chainAt U r h c b := by
  let a : InteriorDirections U r := fun _ => b
  calc
    _ = sphereChainWeight U r (pasteDirections U r (spinFlip h,fun k => spinFlip (a k))) c.val :=
      (chainFactor_split U r (spinFlip h) (fun k => spinFlip (a k)) c).symm
    _ = sphereChainWeight U r (pasteDirections U r (h,a)) c.val := by
      rw [pasteDirections_spinFlip,sphereChainWeight_spinFlip]
    _ = _ := chainFactor_split U r h a c

theorem integratedChain_spinFlip (U : Finset (Base d)) (r : ℕ) (h : HubDirections U)
    (c : Eligible U) : integratedChain U r (spinFlip h) c = integratedChain U r h c := by
  unfold integratedChain
  rw [←spinFlip_integral _ (measurable_chainAt U r (spinFlip h) c)]
  exact integral_congr_ae (ae_of_all _ (fun b => chainAt_spinFlip U r h c b))

theorem reducedChainObservable_flip_complement (U : Finset (Base d)) (r : ℕ) (c : Eligible U)
    (f : UnitObservable (ChainDirections d r)) (hf : ∀ b, f.f (spinFlip b)=1-f.f b)
    (h : HubDirections U) :
    (reducedChainObservable U r c f).f (spinFlip h) = 1-(reducedChainObservable U r c f).f h := by
  have hM : chainMoment U r c f (spinFlip h) = integratedChain U r h c-chainMoment U r c f h := by
    let F (b : ChainDirections d r) := chainAt U r (spinFlip h) c b*f.f b
    have hF : Measurable F := (measurable_chainAt U r (spinFlip h) c).mul f.measurable_f
    change (∫ b, F b ∂sphereProduct (ChainSlots d r)) = _
    rw [←spinFlip_integral F hF]
    calc
      _ = ∫ b, chainAt U r h c b - chainAt U r h c b*f.f b ∂sphereProduct (ChainSlots d r) := by
        apply integral_congr_ae
        exact ae_of_all _ (fun b => by simp only [F,chainAt_spinFlip,hf,mul_sub,mul_one])
      _ = _ := integral_sub (chainAt_integrable U r h c) (chainMoment_integrable U r c f h)
  change chainMoment U r c f (spinFlip h) / integratedChain U r (spinFlip h) c =
    1-chainMoment U r c f h / integratedChain U r h c
  rw [hM,integratedChain_spinFlip,sub_div,div_self (integratedChain_pos U r h c).ne']

theorem probeReduction_flip_complement (U : Finset (Base d)) (r : ℕ)
    (f : UnitObservable Sphere) (hf : ∀ x, f.f (signSphere (-1) x)=1-f.f x)
    (p : PhysicalProbe U r) (h : HubDirections U) :
    (probeReduction U r f p).f (spinFlip h)=1-(probeReduction U r f p).f h := by
  change (rawProbeReduction U r f p).f (staggerHubs U r (spinFlip h)) =
    1-(rawProbeReduction U r f p).f (staggerHubs U r h)
  rw [staggerHubs_spinFlip]
  rcases p with v|⟨c,i⟩
  · exact hf (staggerHubs U r h v)
  · exact reducedChainObservable_flip_complement U r c (f.pull (measurable_pi_apply i))
      (fun b => hf (b i)) (staggerHubs U r h)

#print axioms coarseBoundaryLaw_map_spinFlip
#print axioms actualStaggeredHub_flip_update_invariant
#print axioms reducedChainObservable_flip_complement
#print axioms probeReduction_flip_complement

end AKLT.CoarseRegion
