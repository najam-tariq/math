import NT.DynamicalSystems.BasinCrisis.PhysicalSupportCenterContact

namespace BasinCrisis

open Real Set Function Filter MeasureTheory
open scoped Topology BasinCrisis

noncomputable section

/-- Conditions in the straightened critical coordinates. The analytic
continuation and barrier construction must supply these conditions. -/
structure NormalizedUpperContact (F : State→State)
    (hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop))
    (g : UpperSheetCenter→ℝ) (α : ℝ) : Prop where
  cont : Continuous g
  width : ∀ z, |g z|≤1/4
  invariant : Semiconj (centerSheetEmbedding g) (centerSheetUpdate F hIn g) F
  drift : ∀ z : UpperSheetCenter, 0<z.2.val → (centerSheetUpdate F hIn g z).2.val<z.2.val
  rotation : ∀ θ, centerSheetUpdate F hIn g (centerAtHeightZero θ)=centerAtHeightZero (θ+(α:Circle))
  zero_preimage : ∀ x∈physicalWindow 0 highTop, (F x).2.2=0 →
    x∈range (centerSheetEmbedding g ∘ centerAtHeightZero)

theorem NormalizedUpperContact.circle_onto
    {F : State→State} {hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop)}
    {g : UpperSheetCenter→ℝ} {α : ℝ} (h : NormalizedUpperContact F hIn g α) :
    F '' range (centerSheetEmbedding g ∘ centerAtHeightZero)=
      range (centerSheetEmbedding g ∘ centerAtHeightZero) := by
  ext x
  constructor
  · rintro ⟨_,⟨θ,rfl⟩,rfl⟩
    refine ⟨θ+(α:Circle),?_⟩
    change centerSheetEmbedding g (centerAtHeightZero (θ+(α:Circle)))=
      F (centerSheetEmbedding g (centerAtHeightZero θ))
    rw [←h.rotation,h.invariant.eq]
  · rintro ⟨θ,rfl⟩
    refine ⟨_,⟨θ-(α:Circle),rfl⟩,?_⟩
    change F (centerSheetEmbedding g (centerAtHeightZero (θ-(α:Circle))))=
      centerSheetEmbedding g (centerAtHeightZero θ)
    rw [←h.invariant.eq,h.rotation,sub_add_cancel]

theorem NormalizedUpperContact.circle_aperiodic
    {F : State→State} {hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop)}
    {g : UpperSheetCenter→ℝ} {α : ℝ} (h : NormalizedUpperContact F hIn g α) (hα : Irrational α)
    (θ : Circle) (n : ℕ) (hn : 0<n) :
    (F^[n]) (centerSheetEmbedding g (centerAtHeightZero θ))≠centerSheetEmbedding g (centerAtHeightZero θ) := by
  have hIter (k : ℕ) : (F^[k]) (centerSheetEmbedding g (centerAtHeightZero θ))=
      centerSheetEmbedding g (centerAtHeightZero (θ+k • (α:Circle))) := by
    induction k with
    | zero => simp
    | succ k ih => rw [iterate_succ_apply',ih,←h.invariant.eq,h.rotation,succ_nsmul,add_assoc]
  rw [hIter]
  intro he
  have hθ := congrArg (fun s : State => s.2.1) he
  change θ+n • (α:Circle)=θ at hθ
  exact irrational_period_exclusion hα hn (add_left_cancel (hθ.trans (add_zero θ).symm))

set_option maxHeartbeats 1700000 in
/-- Once the actual critical coordinates have the specified normalized
sheet and zero-edge property, the unstable-selected common physical
support contains the entire irrational circle and no other point
on the lower edge. -/
theorem concrete_common_physical_contact_of_normalized_upper
    {δ ν ε η ρ B₀ : ℝ} (P : GoodParameters ε η ρ)
    (hδ : 0<δ) (hδ' : δ≤1/8) (hν : δ/(8*π)≤ν) (hν' : ν<δ/(4*π))
    (hεB : ε*B₀<1) (hB₀ : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B₀) :
    ∃ k₀ : ℕ, ∀ k≥k₀, ∃ r : ℝ, 0<r ∧
      ∀ (L : LiftState→LiftState) (F : State→State), ContDiff ℝ 2 L → Continuous F →
        LiftDeckEquivariant L → Semiconj liftProjection L F →
        ∀ hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop),
        UniformLiftJetNear L (referenceRealLift k δ ν ε η 0) 0 highTop r →
        ∀ (g : UpperSheetCenter→ℝ) (α : ℝ), Irrational α → NormalizedUpperContact F hIn g α →
        ∃ m : ProbabilityMeasure State, Ergodic F (m : Measure State) ∧
          (∀ᵐ x ∂((volume : Measure State).restrict (physicalWindow 0 highTop)),
            x∈forwardBasin F m ∧ forwardClusterSet F x=(m : Measure State).support) ∧
          (m : Measure State).support∩{x | x.2.2=0}=range (centerSheetEmbedding g ∘ centerAtHeightZero) := by
  have hμ : |(0:ℝ)|≤ρ := by simpa using P.positive_window.le
  obtain ⟨k₁,h₁⟩ := concrete_precritical_common_supported_basin P hδ hδ' hν hν' hεB hB₀ le_rfl hμ
  obtain ⟨k₂,B,hB,h₂⟩ := uniform_reference_coupled_blocks δ ν ε η 0 0 highTop
  refine ⟨max k₁ k₂,fun k hk => ?_⟩
  obtain ⟨r₁,hr₁,ha⟩ := h₁ k ((le_max_left _ _).trans hk)
  obtain ⟨_,H,hUniform⟩ := h₂ k ((le_max_right _ _).trans hk)
  let r := min r₁ 1
  have hr : 0<r := lt_min hr₁ zero_lt_one
  refine ⟨r,hr,fun L F hL hF hDeck hLift hIn hNear g α hα hNorm => ?_⟩
  have hNear₁ : UniformLiftJetNear L (referenceRealLift k δ ν ε η 0) 0 highTop r₁ :=
    ⟨fun q hq => (hNear.map_error q hq).trans (min_le_left _ _),
      fun q hq => (hNear.first_error q hq).trans (min_le_left _ _),
      fun q hq => (hNear.second_error q hq).trans (min_le_left _ _)⟩
  obtain ⟨_,law,_,_,_,_,_,hErg,hBasin⟩ := ha L F hL hF hDeck hLift hIn hNear₁
  let m : ProbabilityMeasure State := law.law.map measurable_subtype_coe.aemeasurable
  have hm : Ergodic F (m : Measure State) := hErg
  have hJet := hUniform L hr.le (min_le_right _ _) hNear.first_error hNear.second_error
  have hMeet := law.physical_support_meets_zero_sheet hL hF hLift hJet.1 hNorm.cont hNorm.width
  have hContact := physical_support_contains_neutral_circle hF hIn hNorm.cont hNorm.invariant m
    hm.toMeasurePreserving hMeet hNorm.drift hα hNorm.rotation
  have hBand : (m : Measure State) (physicalWindow 0 highTop)ᶜ=0 := by
    have hC : IsClosed (physicalWindow 0 highTop) := (slab_compact 0 highTop).isClosed
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply measurable_subtype_coe hC.isOpen_compl.measurableSet]
    rw [show (Subtype.val : UpperBandState→State) ⁻¹' (physicalWindow 0 highTop)ᶜ=∅ by
      ext x
      simp only [mem_preimage,mem_compl_iff,Set.mem_empty_iff_false,iff_false,not_not]
      exact x.property,measure_empty]
  have hCore := support_subset_trapCore_of_carried hF (slab_compact 0 highTop) m hm.toMeasurePreserving hBand
  let C := range (centerSheetEmbedding g ∘ centerAtHeightZero)
  have hC : C⊆physicalWindow 0 highTop := by
    rintro _ ⟨θ,rfl⟩
    change (0:ℝ)∈Icc 0 highTop
    norm_num
  have hC₀ (x : State) (hx : x∈C) : x.2.2=0 := by
    obtain ⟨θ,rfl⟩ := hx
    rfl
  have hExact := exact_core_contact (height:=fun x : State => x.2.2) hF
    (slab_compact 0 highTop) hIn hC hC₀ hNorm.circle_onto hNorm.zero_preimage
  refine ⟨m,hm,hBasin,subset_antisymm ?_ ?_⟩
  · change (m : Measure State).support∩{x | x.2.2=0}⊆C
    rw [←hExact]
    exact inter_subset_inter hCore Subset.rfl
  · rintro x ⟨θ,rfl⟩
    exact ⟨hContact θ,rfl⟩

#print axioms NormalizedUpperContact.circle_onto
#print axioms NormalizedUpperContact.circle_aperiodic
#print axioms concrete_common_physical_contact_of_normalized_upper

end
end BasinCrisis
