import NT.MathematicalPhysics.Aklt.RegionalTransfer
import NT.MathematicalPhysics.Aklt.Comparison

open Finset Set MeasureTheory
open scoped BigOperators ENNReal Matrix

namespace AKLT.CoarseRegion

open FiniteTensor

variable {d : ℕ}

theorem signSphere_involutive (s : ℝ) (w : Sphere) :
    signSphere s (signSphere s w)=w := by
  by_cases h : s=1
  · simp [signSphere,h]
  · simp only [signSphere,h,if_false]
    apply Subtype.ext
    ext i
    change (-1:ℝ)*((-1:ℝ)*w.val i)=w.val i
    ring

theorem staggerHubs_involutive (U : Finset (Base d)) (r : ℕ) (h : HubDirections U) :
    staggerHubs U r (staggerHubs U r h)=h := by
  funext i
  exact signSphere_involutive (regionSign U r (regionIndex U r (Sum.inl i))) (h i)

theorem map_staggerHubs_withDensity (U : Finset (Base d)) (r : ℕ)
    (f : HubDirections U → ℝ≥0∞) (hf : Measurable f) :
    Measure.map (staggerHubs U r) ((hubSphereLaw U).withDensity f) =
      (hubSphereLaw U).withDensity (fun h => f (staggerHubs U r h)) := by
  classical
  let g := staggerHubs U r
  have hm : MeasurePreserving g (hubSphereLaw U) (hubSphereLaw U) :=
    staggerHubs_preserving U r
  ext s hs
  rw [Measure.map_apply hm.measurable hs,withDensity_apply _ (hm.measurable hs),
    withDensity_apply _ hs,←lintegral_indicator (hm.measurable hs),←lintegral_indicator hs]
  let H := s.indicator (fun h => f (g h))
  have hH : Measurable H := (hf.comp hm.measurable).indicator hs
  calc
    _ = ∫⁻ h, H (g h) ∂hubSphereLaw U := by
      apply lintegral_congr
      intro h
      by_cases hb : g h∈s
      · have hm' : h∈g ⁻¹' s := hb
        simp only [Set.indicator_of_mem hm',H,Set.indicator_of_mem hb,g,staggerHubs_involutive]
      · have hm' : h∉g ⁻¹' s := hb
        simp only [Set.indicator_of_notMem hm',H,Set.indicator_of_notMem hb]
    _ = _ := hm.lintegral_comp hH

noncomputable def coarseTransferWeight (U : Finset (Base d)) (r : ℕ)
    (h : HubDirections U) (c : Eligible U) : ℝ :=
  1+coarseCoupling d r*dot (direction (h (leftHub U c))) (direction (h (rightHub U c)))

/-- The interactions stay strictly positive uniformly over the
two hub directions. -/
theorem coarseTransferWeight_lower (U : Finset (Base d)) (r : ℕ)
    (h : HubDirections U) (c : Eligible U) :
    1-(1/3:ℝ)^(r+1) ≤ coarseTransferWeight U r h c := by
  have hd := dot_bound_unit (direction_unit (h (leftHub U c))) (direction_unit (h (rightHub U c)))
  have hp : |coarseCoupling d r*
      dot (direction (h (leftHub U c))) (direction (h (rightHub U c)))| ≤ (1/3:ℝ)^(r+1) := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hd).trans (coarseCoupling_bound d r)
  have hb := (abs_le.mp hp).1
  unfold coarseTransferWeight
  linarith only [hb]

/-- The actual hub marginal in staggered sphere coordinates is the
literal weak-coupling coarse Gibbs law, multiplied by its measurable
boundary weight. No coarse weight or normalization is assumed. -/
theorem region_staggered_hub_gibbs (U : Finset (Base d)) (r : ℕ)
    (ψ : State (Region U r) (2*(d+1))) (hψ : ψ≠0)
    (hs : LocalSymmetry ψ) (hk : finiteHamiltonian (internalBonds U r) (2*(d+1)) *ᵥ ψ=0) :
    ∃ B : HubDirections U → ℝ, Measurable B ∧ (∀ h, 0 ≤ B h) ∧
      (∀ h h', (∀ v : HubSlots U, BoundaryHub U (regionIndex U r (Sum.inl v)) → h v=h' v) →
        B h=B h') ∧
      Measure.map (staggerHubs U r ∘ readHubs U r) (finiteCoherentLaw (occupationCoeff ψ)) =
        (hubSphereLaw U).withDensity
          (fun h => ENNReal.ofReal (B h*∏ c : Eligible U, coarseTransferWeight U r h c)) := by
  classical
  obtain ⟨A,hA,hApos,hAdep,hLaw⟩ := region_hubCoherentLaw U r ψ hψ hs hk
  let C := chainPrefactor d r^(Fintype.card (Eligible U))
  let B (h : HubDirections U) := C*A (staggerHubs U r h)
  refine ⟨B,measurable_const.mul (hA.comp (staggerHubs_preserving U r).measurable),?_,?_,?_⟩
  · intro h
    exact mul_nonneg (pow_nonneg (chainPrefactor_pos d r).le _) (hApos _)
  · intro h h' he
    unfold B
    congr 1
    apply hAdep
    intro v hv
    have hh := he v hv
    change signSphere _ (h v)=signSphere _ (h' v)
    rw [hh]
  · rw [← Measure.map_map (staggerHubs_preserving U r).measurable (measurable_readHubs U r),hLaw]
    have hf : Measurable (fun h : HubDirections U =>
        ENNReal.ofReal (A h*∏ c : Eligible U, integratedChain U r h c)) :=
      (hA.mul (Finset.measurable_prod _ (fun c _ => measurable_integratedChain U r c))).ennreal_ofReal
    rw [map_staggerHubs_withDensity U r _ hf]
    congr 1
    funext h
    congr 1
    have hI (c : Eligible U) :
        integratedChain U r (staggerHubs U r h) c =
          chainPrefactor d r*coarseTransferWeight U r h c := by
      rw [integratedChain_transfer,staggerHubs_involutive]
      rfl
    simp only [hI,prod_mul_distrib,prod_const,card_univ,Function.comp_apply,B,C]
    ring

#print axioms curryChain_preserving
#print axioms integratedChain_transfer
#print axioms region_staggered_hub_gibbs

end AKLT.CoarseRegion
