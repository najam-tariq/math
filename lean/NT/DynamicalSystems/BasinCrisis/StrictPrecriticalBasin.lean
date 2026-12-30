import NT.DynamicalSystems.BasinCrisis.CompletePrecriticalBasin

namespace BasinCrisis

open Real Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal BasinCrisis

noncomputable section

/-- Strict inward drift at a fixed strictly precritical parameter
gives a uniform perturbation margin on the compact upper band. -/
theorem upper_band_strict_for_nearby_precritical
    {k : ℕ} {δ ν ε η μ ρ : ℝ} (P : GoodParameters ε η ρ)
    (hμ : μ<0) (hμρ : |μ|≤ρ) :
    ∃ r : ℝ, 0<r ∧
      ∀ (L : LiftState→LiftState) (F : State→State), Semiconj liftProjection L F →
        UniformLiftJetNear L (referenceRealLift k δ ν ε η μ) 0 highTop r →
        MapsTo F (physicalWindow 0 highTop) (openSlab 0 highTop) := by
  let S := physicalWindow 0 highTop
  let f (x : State) := ((reference k δ ν ε η μ) x).2.2
  have hf : Continuous f := (reference_continuous k δ ν ε η μ).snd.snd
  have hC : IsCompact S := slab_compact _ _
  have hNe : S.Nonempty := upper_nonempty
  obtain ⟨p,hp,hMin⟩ := hC.exists_isMinOn hNe hf.continuousOn
  obtain ⟨q,hq,hMax⟩ := hC.exists_isMaxOn hNe hf.continuousOn
  have hp' : 0<f p := (P.precritical_strict hμρ hμ hp).1
  have hq' : f q<highTop := (P.precritical_strict hμρ hμ hq).2
  let r := min (f p/2) ((highTop-f q)/2)
  have hr : 0<r := lt_min (half_pos hp') (half_pos (sub_pos.mpr hq'))
  refine ⟨r,hr,fun L F hLift hNear x hx => ?_⟩
  obtain ⟨y,hy⟩ := liftProjection_openQuotient.surjective x
  have hy₁ : y.2.2∈Icc 0 highTop := by
    rw [←hy] at hx
    exact hx
  have hErr := (liftProjection_dist_le (L y) (referenceRealLift k δ ν ε η μ y)).trans
    (by simpa only [dist_eq_norm] using hNear.map_error y hy₁)
  rw [hLift.eq,(referenceRealLift_semiconj k δ ν ε η μ).eq,hy] at hErr
  have hZ : |(F x).2.2-f x|≤r :=
    ((le_max_right _ _).trans (le_max_right _ _)).trans hErr
  have h₁ : f p≤f x := hMin hx
  have h₂ : f x≤f q := hMax hx
  have hL : r≤f p/2 := min_le_left _ _
  have hR : r≤(highTop-f q)/2 := min_le_right _ _
  exact ⟨by linarith only [hp',h₁,hL,(abs_le.mp hZ).1],
    by
      change (F x).2.2 < highTop
      calc
        _ ≤ f x+r := by linarith only [(abs_le.mp hZ).2]
        _ ≤ f q+(highTop-f q)/2 := add_le_add h₂ hR
        _ = highTop-(highTop-f q)/2 := by ring
        _ < highTop := sub_lt_self _ (half_pos (sub_pos.mpr hq'))⟩

theorem strict_band_support_interior {F : State→State} (hF : Continuous F)
    (hStrict : MapsTo F (physicalWindow 0 highTop) (openSlab 0 highTop))
    (m : ProbabilityMeasure State) (hInv : MeasurePreserving F (m : Measure State) (m : Measure State))
    (hBand : (m : Measure State) (physicalWindow 0 highTop)ᶜ=0) :
    IsCompact (m : Measure State).support ∧ (m : Measure State).support⊆openSlab 0 highTop := by
  let S := physicalWindow 0 highTop
  let K := F '' S
  have hK : IsCompact K := (slab_compact 0 highTop).image hF
  have hNull : (m : Measure State) Kᶜ=0 := by
    rw [←hInv.map_eq,Measure.map_apply hInv.measurable hK.isClosed.isOpen_compl.measurableSet]
    exact measure_mono_null (fun x hx hxS => hx ⟨x,hxS,rfl⟩) hBand
  have hSub : (m : Measure State).support⊆K := by
    intro x hx
    by_contra hNot
    rw [Measure.support_eq_forall_isOpen] at hx
    exact (hx _ hNot hK.isClosed.isOpen_compl).ne' hNull
  exact ⟨hK.of_isClosed_subset (m : Measure State).isClosed_support hSub,
    hSub.trans (image_subset_iff.mpr hStrict)⟩

/-- At each fixed strictly precritical parameter the nearby lift has
the common full relative upper-band basin without a separate trapping
premise. The comparison radius may depend on the parameter. -/
theorem concrete_strict_precritical_common_basin
    {δ ν ε η μ ρ B₀ : ℝ} (P : GoodParameters ε η ρ)
    (hδ : 0<δ) (hδ' : δ≤1/8) (hν : δ/(8*π)≤ν) (hν' : ν<δ/(4*π))
    (hεB : ε*B₀<1) (hB₀ : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B₀)
    (hμ : μ<0) (hμρ : |μ|≤ρ) :
    ∃ k₀ : ℕ, ∀ k≥k₀, ∃ r : ℝ, 0<r ∧
      ∀ (L : LiftState→LiftState) (F : State→State), ContDiff ℝ 2 L → Continuous F →
        LiftDeckEquivariant L → Semiconj liftProjection L F →
        UniformLiftJetNear L (referenceRealLift k δ ν ε η μ) 0 highTop r →
        MapsTo F (physicalWindow 0 highTop) (openSlab 0 highTop) ∧
        ∃ m : ProbabilityMeasure State, Ergodic F (m : Measure State) ∧
          IsCompact (m : Measure State).support ∧ (m : Measure State).support⊆openSlab 0 highTop ∧
          ∀ᵐ x ∂((volume : Measure State).restrict (physicalWindow 0 highTop)),
            x∈forwardBasin F m ∧ forwardClusterSet F x=(m : Measure State).support := by
  obtain ⟨k₀,hk₀⟩ := concrete_precritical_common_supported_basin P hδ hδ' hν hν' hεB hB₀ hμ.le hμρ
  refine ⟨k₀,fun k hk => ?_⟩
  obtain ⟨r₁,hr₁,h₁⟩ := hk₀ k hk
  obtain ⟨r₂,hr₂,h₂⟩ := upper_band_strict_for_nearby_precritical (k:=k) (δ:=δ) (ν:=ν) P hμ hμρ
  refine ⟨min r₁ r₂,lt_min hr₁ hr₂,fun L F hL hF hDeck hLift hNear => ?_⟩
  have smaller (s : ℝ) (hs : min r₁ r₂ ≤ s) : UniformLiftJetNear L (referenceRealLift k δ ν ε η μ) 0 highTop s :=
    ⟨fun q hq => (hNear.map_error q hq).trans hs,
     fun q hq => (hNear.first_error q hq).trans hs,
     fun q hq => (hNear.second_error q hq).trans hs⟩
  have hStrict := h₂ L F hLift (smaller r₂ (min_le_right _ _))
  have hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop) :=
    fun x hx => openSlab_subset 0 highTop (hStrict hx)
  obtain ⟨_,law,_,_,_,_,_,hE,hBasin⟩ := h₁ L F hL hF hDeck hLift hIn (smaller r₁ (min_le_left _ _))
  let m : ProbabilityMeasure State := law.law.map measurable_subtype_coe.aemeasurable
  have hBand : (m : Measure State) (physicalWindow 0 highTop)ᶜ=0 := by
    have hClosed : IsClosed (physicalWindow 0 highTop) := (slab_compact 0 highTop).isClosed
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply measurable_subtype_coe
      hClosed.isOpen_compl.measurableSet]
    rw [show (Subtype.val : UpperBandState→State) ⁻¹' (physicalWindow 0 highTop)ᶜ=∅ by
      ext x
      simp only [mem_preimage,mem_compl_iff,Set.mem_empty_iff_false,iff_false,not_not]
      exact x.property,measure_empty]
  have hSup := strict_band_support_interior hF hStrict m hE.toMeasurePreserving hBand
  exact ⟨hStrict,m,hE,hSup.1,hSup.2,hBasin⟩

#print axioms upper_band_strict_for_nearby_precritical
#print axioms strict_band_support_interior
#print axioms concrete_strict_precritical_common_basin

end
end BasinCrisis
