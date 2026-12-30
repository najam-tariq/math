import NT.DynamicalSystems.BasinCrisis.PhysicalSupportCenterContact

namespace BasinCrisis

open Real Set Function Filter MeasureTheory
open scoped Topology BasinCrisis

noncomputable section

private theorem norm_same_le {X : Type*} [NormedAddCommGroup X]
    (x : X) {r : ℝ} (hr : 0≤r) : ‖x-x‖≤r := by simpa using hr

set_option maxHeartbeats 1500000 in
/-- At the exact critical reference map, the common physical support
has exactly the aperiodic contact circle on the upper entry frontier. -/
theorem reference_critical_common_physical_contact
    {δ ν ε η ρ B₀ : ℝ} (P : GoodParameters ε η ρ)
    (hδ : 0<δ) (hδ' : δ≤1/8) (hν : δ/(8*π)≤ν) (hν' : ν<δ/(4*π))
    (hα : Irrational ν)
    (hεB : ε*B₀<1) (hB₀ : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B₀) :
    ∃ k₀ : ℕ, ∀ k≥k₀,
      let F := reference k δ ν ε η 0
      ∃ m : ProbabilityMeasure State, Ergodic F (m : Measure State) ∧
        (∀ᵐ x ∂((volume : Measure State).restrict upperBand),
          x∈forwardBasin F m ∧ forwardClusterSet F x=(m : Measure State).support) ∧
        ((m : Measure State).support∩{x | x.2.2=0}=range contact) ∧
        ((m : Measure State).support∩frontier (Enters F upperBand)=range contact) ∧
        ∀ θ n, 0<n → (F^[n]) (contact θ)≠contact θ := by
  have hμ : |(0:ℝ)|≤ρ := by simpa using P.positive_window.le
  obtain ⟨k₁,h₁⟩ := concrete_precritical_common_supported_basin P hδ hδ' hν hν' hεB hB₀ le_rfl hμ
  obtain ⟨k₂,B,hB,h₂⟩ := uniform_reference_coupled_blocks δ ν ε η 0 0 highTop
  refine ⟨max k₁ k₂,fun k hk => ?_⟩
  let F := reference k δ ν ε η 0
  let L := referenceRealLift k δ ν ε η 0
  have hL : ContDiff ℝ 2 L := referenceRealLift_contDiff k δ ν ε η 0
  have hF : Continuous F := reference_continuous k δ ν ε η 0
  have hLift : Semiconj liftProjection L F := referenceRealLift_semiconj k δ ν ε η 0
  have hDeck : LiftDeckEquivariant L := fun i j => ⟨_,referenceRealLift_deck k δ ν ε η 0 i j⟩
  have hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop) := P.critical_upper
  obtain ⟨r,hr,hn⟩ := h₁ k ((le_max_left _ _).trans hk)
  have hNear : UniformLiftJetNear L (referenceRealLift k δ ν ε η 0) 0 highTop r :=
    ⟨fun x _ => norm_same_le (L x) hr.le,
      fun x _ => norm_same_le (fderiv ℝ L x) hr.le,
      fun x _ => norm_same_le (fderiv ℝ (fderiv ℝ L) x) hr.le⟩
  obtain ⟨p,law,_,_,_,_,_,hErg,hBasin⟩ := hn L F hL hF hDeck hLift hIn hNear
  let m : ProbabilityMeasure State := law.law.map measurable_subtype_coe.aemeasurable
  have hErg' : Ergodic F (m : Measure State) := hErg
  obtain ⟨_,H,hUniform⟩ := h₂ k ((le_max_right _ _).trans hk)
  have hJet := hUniform L (ρ:=0) le_rfl zero_le_one
    (fun x _ => norm_same_le (fderiv ℝ L x) le_rfl)
    (fun x _ => norm_same_le (fderiv ℝ (fderiv ℝ L) x) le_rfl)
  let g (_ : UpperSheetCenter) : ℝ := 0
  have hg : Continuous g := continuous_const
  have hWidth (z : UpperSheetCenter) : |g z|≤1/4 := by norm_num [g]
  have hMeet := law.physical_support_meets_zero_sheet hL hF hLift hJet.1 hg hWidth
  have hSheet : Semiconj (centerSheetEmbedding g) (centerSheetUpdate F hIn g) F := by
    intro z
    apply Prod.ext
    · change ((0:ℝ):Circle)=(4*k+1)•((0:ℝ):Circle)
      simp
    · rfl
  have hDrift (z : UpperSheetCenter) (hz : 0<z.2.val) :
      (centerSheetUpdate F hIn g z).2.val<z.2.val := by
    have hp : 0<radial z.2.val := radial_pos
      ⟨by linarith only [hz],z.2.property.2.trans (by norm_num)⟩
      (by linarith only [hz]) hz.ne'
    change realHeight ε η 0 ((0:ℝ):Circle) z.2.val<z.2.val
    simp only [realHeight,AddCircle.coe_zero,forcing_zero,sub_self,mul_zero,sub_zero,add_zero]
    exact sub_lt_self _ (mul_pos P.positive_step hp)
  have hRot (θ : Circle) :
      centerSheetUpdate F hIn g (centerAtHeightZero θ)=centerAtHeightZero (θ+(ν:Circle)) := by
    have h := congrArg Prod.snd (critical_reference_circle k δ ν ε η θ)
    exact Prod.ext (congrArg (fun u : Circle×ℝ => u.1) h)
      (Subtype.ext (congrArg (fun u : Circle×ℝ => u.2) h))
  have hContact : range contact⊆(m : Measure State).support := by
    rintro _ ⟨θ,rfl⟩
    exact physical_support_contains_neutral_circle hF hIn hg hSheet m hErg'.toMeasurePreserving
      hMeet hDrift hα hRot θ
  have hCarry : (m : Measure State) upperBandᶜ=0 := by
    have hC : IsClosed upperBand := (slab_compact 0 highTop).isClosed
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply measurable_subtype_coe hC.isOpen_compl.measurableSet]
    rw [show (Subtype.val : UpperBandState→State) ⁻¹' upperBandᶜ=∅ by
      ext x
      simp only [mem_preimage,mem_compl_iff,Set.mem_empty_iff_false,iff_false,not_not]
      exact x.property,measure_empty]
  have hCore := support_subset_trapCore_of_carried hF (slab_compact 0 highTop) m
    hErg'.toMeasurePreserving hCarry
  have hBottom : (m : Measure State).support∩{x | x.2.2=0}=range contact := by
    refine subset_antisymm ?_ ?_
    · rw [←P.reference_exact_contact k δ ν]
      exact inter_subset_inter hCore Subset.rfl
    · rintro x ⟨θ,rfl⟩
      exact ⟨hContact ⟨θ,rfl⟩,rfl⟩
  have hFront : (m : Measure State).support∩frontier (Enters F upperBand)=range contact := by
    refine subset_antisymm ?_ ?_
    · rw [←P.critical_frontier_contact k δ ν]
      exact inter_subset_inter hCore Subset.rfl
    · intro x hx
      have h := (P.critical_frontier_contact k δ ν).symm ▸ hx
      exact ⟨hContact hx,h.2⟩
  exact ⟨m,hErg',hBasin,hBottom,hFront,fun θ n hn => no_periodic_contact k δ hα ε η θ hn⟩

#print axioms reference_critical_common_physical_contact

end
end BasinCrisis
