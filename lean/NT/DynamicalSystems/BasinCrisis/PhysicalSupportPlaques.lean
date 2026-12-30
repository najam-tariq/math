import NT.DynamicalSystems.BasinCrisis.StrictPrecriticalBasin

namespace BasinCrisis

open Real Set Function Filter MeasureTheory
open scoped Topology ENNReal NNReal BasinCrisis

noncomputable section

theorem unitPlaqueLength_open_pos {U : Set PlaqueInterval} (hU : IsOpen U) (hNe : U.Nonempty) :
    0<(unitPlaqueLength : Measure PlaqueInterval) U := by
  obtain ⟨x,hx⟩ := hNe
  obtain ⟨V,hV,rfl⟩ := isOpen_induced_iff.mp hU
  have hx' : x.val∈closure (Ioo (0:ℝ) 1) := by
    rw [closure_Ioo (by norm_num : (0:ℝ)≠1)]
    exact x.property
  have hInt : (V∩Ioo (0:ℝ) 1).Nonempty := mem_closure_iff.mp hx' V hV hx
  have hSub : V∩Ioo (0:ℝ) 1 ⊆ (Subtype.val : PlaqueInterval→ℝ) '' ((Subtype.val : PlaqueInterval→ℝ) ⁻¹' V) := by
    intro y hy
    exact ⟨⟨y,Ioo_subset_Icc_self hy.2⟩,hy.1,rfl⟩
  change 0 < (volume : Measure ℝ).comap (Subtype.val : PlaqueInterval→ℝ) (Subtype.val ⁻¹' V)
  rw [comap_subtype_coe_apply (s:=Icc (0:ℝ) 1) measurableSet_Icc (volume : Measure ℝ)
    ((Subtype.val : PlaqueInterval→ℝ) ⁻¹' V)]
  exact ((hV.inter isOpen_Ioo).measure_pos volume hInt).trans_le (measure_mono hSub)

/-- A complete chart of the selected ergodic law lies entirely in its
physical support. This uses the actual lower density on the joint law. -/
theorem RealizedBandCenterLaw.exists_complete_chart_in_physical_support
    {L : LiftState→LiftState} {F : State→State} {lo hi : ℝ}
    {hIn : MapsTo F (physicalWindow lo hi) (physicalWindow lo hi)}
    (D : RealizedBandCenterLaw L F lo hi hIn) :
    ∃ Γ : HistoryCharts (BandState lo hi),
      Γ∈chartWrapSet (bandHorizontal lo hi) ∧
      (∀ i, Γ∈D.source.tail i) ∧
      ∀ t : PlaqueInterval, ((Γ 0).1 t).val∈
        ((D.law.map measurable_subtype_coe.aemeasurable : ProbabilityMeasure State) : Measure State).support := by
  let m : ProbabilityMeasure State := D.law.map measurable_subtype_coe.aemeasurable
  have hm : ∀ᵐ x ∂(m : Measure State), x∈(m : Measure State).support := Measure.support_mem_ae
  have hBand : ∀ᵐ x ∂(D.law : Measure (BandState lo hi)), x.val∈(m : Measure State).support :=
    (Measure.tendsto_ae_map measurable_subtype_coe.aemeasurable).eventually hm
  -- The chart marginal is a probability, so its almost-everywhere family is nonempty.
  let ζ := (D.charts : Measure (HistoryCharts (BandState lo hi) × PlaqueInterval)).map Prod.fst
  letI : IsProbabilityMeasure ζ := Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  obtain ⟨Γ,hWrap,_,hTail,hAE⟩ := (D.ae_on_plaque hBand).exists
  refine ⟨Γ,hWrap,hTail,fun t => ?_⟩
  by_contra ht
  let U : Set PlaqueInterval := {s | ((Γ 0).1 s).val∉(m : Measure State).support}
  have hU : IsOpen U := (m : Measure State).isClosed_support.isOpen_compl.preimage
    (continuous_subtype_val.comp (Γ 0).1.continuous)
  exact (unitPlaqueLength_open_pos hU ⟨t,ht⟩).ne' (ae_iff.mp hAE)

private theorem angle_real_distance_of_short_gap {a b : ℝ} (h : |a-b|≤1/2) :
    dist (a:Circle) (b:Circle)=|a-b| := by
  rw [dist_eq_norm,←AddCircle.coe_sub]
  exact (AddCircle.norm_coe_eq_abs_iff (p:=1) one_ne_zero).2
    (by simpa only [abs_one] using h)

/-- The middle half of a complete physical chart has a real unit-slope
lift, even if the angular chart crosses a representative seam. -/
theorem complete_chart_middle_lift {lo hi : ℝ} (Γ : HistoryCharts (BandState lo hi))
    (hWrap : Γ∈chartWrapSet (bandHorizontal lo hi)) :
    ∃ v : ℝ→CenterVector, LipschitzOnWith 1 v (Icc (1/4:ℝ) (3/4)) ∧
      ∀ x∈Icc (1/4:ℝ) (3/4), liftProjection (x,v x)=((Γ 0).1 (unitize x)).val := by
  let θ (x : ℝ) := ((Γ 0).1 (unitize x)).val.2.1
  let w (x : ℝ) := ((Γ 0).1 (unitize x)).val.2.2
  let x₀ : ℝ := 1/2
  have hx₀ : x₀∈Icc (1/4:ℝ) (3/4) := by norm_num [x₀]
  obtain ⟨a₀,ha₀⟩ := QuotientAddGroup.mk_surjective (θ x₀)
  change (a₀:Circle)=θ x₀ at ha₀
  choose a ha hDist using fun x : ℝ => nearby_circle_representative a₀ (θ x)
  let v (x : ℝ) : CenterVector := (a x,w x)
  have hParam (x : ℝ) (hx : x∈Icc (1/4:ℝ) (3/4)) : (unitize x).val=x := by
    change max 0 (min x 1)=x
    rw [min_eq_left (by linarith only [hx.2]),max_eq_right (by linarith only [hx.1])]
  have hPhys (x : ℝ) (hx : x∈Icc (1/4:ℝ) (3/4)) (y : ℝ) (hy : y∈Icc (1/4:ℝ) (3/4)) :
      dist (((Γ 0).1 (unitize x)).val) (((Γ 0).1 (unitize y)).val)≤|x-y| := by
    have h := (Γ 0).2.dist_le_mul (unitize x) (unitize y)
    change _≤(1:ℝ)*|(unitize x).val-(unitize y).val| at h
    rwa [hParam x hx,hParam y hy,one_mul] at h
  have hAng (x : ℝ) (hx : x∈Icc (1/4:ℝ) (3/4)) (y : ℝ) (hy : y∈Icc (1/4:ℝ) (3/4)) :
      dist (θ x) (θ y)≤|x-y| := (le_max_left _ _).trans ((le_max_right _ _).trans (hPhys x hx y hy))
  have hSmall (x : ℝ) (hx : x∈Icc (1/4:ℝ) (3/4)) : |a x-a₀|≤1/4 := by
    rw [hDist,ha₀]
    exact (hAng x hx x₀ hx₀).trans (abs_le.mpr
      ⟨by linarith only [hx.1,show x₀=1/2 from rfl],by linarith only [hx.2,show x₀=1/2 from rfl]⟩)
  refine ⟨v,?_,fun x hx => ?_⟩
  · apply LipschitzOnWith.of_dist_le_mul
    intro x hx y hy
    change max |a x-a y| |w x-w y| ≤ (1:ℝ)*|x-y|
    rw [one_mul]
    have hShort : |a x-a y|≤1/2 := by
      have h := abs_sub (a x-a₀) (a y-a₀)
      rw [sub_sub_sub_cancel_right] at h
      linarith only [h,hSmall x hx,hSmall y hy]
    refine max_le ?_ ((le_max_right _ _).trans ((le_max_right _ _).trans (hPhys x hx y hy)))
    rw [←angle_real_distance_of_short_gap hShort,ha,ha]
    exact hAng x hx y hy
  · have h₁ := hWrap (unitize x)
    change (((Γ 0).1 (unitize x)).val.1)=((unitize x).val:Circle) at h₁
    rw [hParam x hx] at h₁
    apply Prod.ext h₁.symm
    exact Prod.ext (ha x) rfl

#print axioms unitPlaqueLength_open_pos
#print axioms RealizedBandCenterLaw.exists_complete_chart_in_physical_support
#print axioms complete_chart_middle_lift

end
end BasinCrisis
