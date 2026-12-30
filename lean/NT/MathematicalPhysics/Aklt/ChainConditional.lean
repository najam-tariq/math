import NT.MathematicalPhysics.Aklt.HubCovariance

open Finset MeasureTheory
open scoped BigOperators ENNReal

namespace AKLT.CoarseRegion

open FiniteTensor

variable {d : ℕ}

theorem chainAt_nonneg (U : Finset (Base d)) (r : ℕ) (h : HubDirections U)
    (c : Eligible U) (b : ChainDirections d r) : 0 ≤ chainAt U r h c b :=
  (sphereChainWeight_bounds U r (pasteDirections U r (h,fillChain U r c b)) c.val).1

theorem measurable_chainAt_joint (U : Finset (Base d)) (r : ℕ) (c : Eligible U) :
    Measurable (fun p : HubDirections U × ChainDirections d r => chainAt U r p.1 c p.2) := by
  classical
  have hf : Measurable (fillChain U r c) := by
    apply measurable_pi_lambda
    intro a
    by_cases he : a=c
    · subst a
      simpa only [fillChain,Function.update_self] using (measurable_id :
        Measurable (id : ChainDirections d r → ChainDirections d r))
    · simpa only [fillChain,Function.update_of_ne he] using (measurable_const :
        Measurable (fun _ : ChainDirections d r => fun _ : ChainSlots d r => _))
  exact (continuous_sphereChainWeight U r c.val).measurable.comp
    ((pasteDirections_preserving U r).measurable.comp
      (measurable_fst.prodMk (hf.comp measurable_snd)))

theorem integratedChain_pos (U : Finset (Base d)) (r : ℕ) (h : HubDirections U)
    (c : Eligible U) : 0 < integratedChain U r h c := by
  rw [integratedChain_transfer]
  change 0 < chainPrefactor d r * coarseTransferWeight U r (staggerHubs U r h) c
  exact mul_pos (chainPrefactor_pos d r)
    ((sub_pos.mpr (pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero r))).trans_le
      (coarseTransferWeight_lower U r _ c))

theorem chainAt_depends_endpoints (U : Finset (Base d)) (r : ℕ) (c : Eligible U)
    (h h' : HubDirections U)
    (hL : h (leftHub U c)=h' (leftHub U c)) (hR : h (rightHub U c)=h' (rightHub U c)) :
    chainAt U r h c = chainAt U r h' c := by
  funext b
  rw [chainAt_eq_rawFactor U r h c b,chainAt_eq_rawFactor U r h' c b]
  simp only [staggerHubs,hL,hR]

noncomputable def chainMoment (U : Finset (Base d)) (r : ℕ) (c : Eligible U)
    (f : UnitObservable (ChainDirections d r)) (h : HubDirections U) : ℝ :=
  ∫ b, chainAt U r h c b * f.f b ∂sphereProduct (ChainSlots d r)

theorem chainMoment_integrable (U : Finset (Base d)) (r : ℕ) (c : Eligible U)
    (f : UnitObservable (ChainDirections d r)) (h : HubDirections U) :
    Integrable (fun b => chainAt U r h c b * f.f b) (sphereProduct (ChainSlots d r)) := by
  apply (chainAt_integrable U r h c).mono_nonneg
    ((measurable_chainAt U r h c).mul f.measurable_f).aestronglyMeasurable
  · exact ae_of_all _ (fun b => mul_nonneg (chainAt_nonneg U r h c b) (f.nonneg b))
  · exact ae_of_all _ (fun b => mul_le_of_le_one_right (chainAt_nonneg U r h c b) (f.le_one b))

theorem chainMoment_bounds (U : Finset (Base d)) (r : ℕ) (c : Eligible U)
    (f : UnitObservable (ChainDirections d r)) (h : HubDirections U) :
    0 ≤ chainMoment U r c f h ∧ chainMoment U r c f h ≤ integratedChain U r h c := by
  exact ⟨integral_nonneg (fun b => mul_nonneg (chainAt_nonneg U r h c b) (f.nonneg b)),
    integral_mono (chainMoment_integrable U r c f h) (chainAt_integrable U r h c)
      (fun b => mul_le_of_le_one_right (chainAt_nonneg U r h c b) (f.le_one b))⟩

/-- The conditional mean of an arbitrary [0,1]-valued observable on
one complete chain, as a measurable observable of its two hub directions. -/
noncomputable def reducedChainObservable (U : Finset (Base d)) (r : ℕ) (c : Eligible U)
    (f : UnitObservable (ChainDirections d r)) : UnitObservable (HubDirections U) where
  f h := chainMoment U r c f h / integratedChain U r h c
  measurable_f := by
    have hjoint : Measurable (fun p : HubDirections U × ChainDirections d r =>
        chainAt U r p.1 c p.2 * f.f p.2) :=
      (measurable_chainAt_joint U r c).mul (f.measurable_f.comp measurable_snd)
    exact (hjoint.stronglyMeasurable.integral_prod_right'
      (ν:=sphereProduct (ChainSlots d r))).measurable.div (measurable_integratedChain U r c)
  nonneg h := div_nonneg (chainMoment_bounds U r c f h).1 (integratedChain_pos U r h c).le
  le_one h := (div_le_one (integratedChain_pos U r h c)).mpr (chainMoment_bounds U r c f h).2

noncomputable def chainEndpoints (U : Finset (Base d)) (c : Eligible U) : Finset (HubSlots U) := by
  classical
  exact {leftHub U c,rightHub U c}

theorem reducedChainObservable_support (U : Finset (Base d)) (r : ℕ) (c : Eligible U)
    (f : UnitObservable (ChainDirections d r)) :
    HubSupport (chainEndpoints U c) (reducedChainObservable U r c f).f := by
  classical
  intro h h' he
  have hc := chainAt_depends_endpoints U r c h h' (he _ (by simp [chainEndpoints])) (he _ (by simp [chainEndpoints]))
  simp only [reducedChainObservable,chainMoment,integratedChain,hc]

theorem staggered_reducedChainObservable_support (U : Finset (Base d)) (r : ℕ) (c : Eligible U)
    (f : UnitObservable (ChainDirections d r)) :
    HubSupport (chainEndpoints U c)
      ((reducedChainObservable U r c f).pull (staggerHubs_preserving U r).measurable).f := by
  intro h h' he
  apply reducedChainObservable_support U r c f
  intro a ha
  simp only [staggerHubs,he a ha]

#print axioms integratedChain_pos
#print axioms reducedChainObservable
#print axioms reducedChainObservable_support
#print axioms staggered_reducedChainObservable_support

end AKLT.CoarseRegion
