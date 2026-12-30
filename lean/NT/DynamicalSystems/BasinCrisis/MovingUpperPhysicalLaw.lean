import NT.DynamicalSystems.BasinCrisis.MovingBarrierLawTransport
import NT.DynamicalSystems.BasinCrisis.MovingBarrierJetComparison
import NT.DynamicalSystems.BasinCrisis.StrictPrecriticalBasin
import NT.DynamicalSystems.BasinCrisis.PhysicalSupportCenterContact
import NT.DynamicalSystems.BasinCrisis.PhysicalSupportInfinite

namespace BasinCrisis

open Set Function Filter MeasureTheory Real
open scoped Topology
noncomputable section

theorem reference_frozen_positive_three_jets (δ ν ε η : ℝ) :
    ∃ B : ℝ, 1≤B ∧ ∀ k μ,
      UniformChartPositiveJets (referenceRealLift k δ ν ε η μ) 3 (max B (4*(k:ℝ)+1)) := by
  obtain ⟨B,hB,h⟩ := physicalReferenceSheet_positive_three_jet_bound δ ε η
  refine ⟨B,hB,fun k μ p j hj₁ hj => ?_⟩
  rw [←barrierFixedMap_literal_reference k δ ε η (μ,ν)]
  exact (barrierFixedMap_jet_bound_at (physicalSheetMap_contDiff
    (physicalReferenceFamily_contDiff k δ ε η (3:ℕ))) (μ,ν) p j hj).trans
      (h k _ j hj₁ hj)

/-- The closed moving band has an ergodic physical law with full relative
basin. The same selected measure is supported in the open band when
strict trapping is available. The expanding cone belongs to the actual
shifted map on the whole closed band. -/
theorem fixed_reference_moving_upper_physical_law_closed
    {δ ν ε η ρ B₀ : ℝ} (P : GoodParameters ε η ρ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/8) (hν : δ/(8*π) ≤ ν) (hν' : ν < δ/(4*π))
    (hεB : ε*B₀ < 1) (hB₀ : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B₀) :
    ∃ k₀ : ℕ, ∀ k≥k₀, ∃ r>0,
      ∀ (L : LiftState→LiftState), ContDiff ℝ 2 L → ExactPhysicalDeck L (4*(k:ℤ)+1) →
      ∀ (l : ℝ→ℝ), Periodic l 1 → ContDiff ℝ 2 l →
      ∀ e : ℝ, 0≤e → 8*π*e≤r →
        (∀ t, ‖l t‖≤e) → (∀ t, ‖deriv l t‖≤e) → (∀ t, ‖deriv (deriv l) t‖≤e) →
        (∀ p : LiftState, p.2.2∈Icc (-1) (highTop+1) →
          ∀ j : ℕ, j≤2 →
            ‖iteratedFDeriv ℝ j (L-referenceRealLift k δ ν ε η 0) p‖≤r) →
        (∀ x θ w, w∈Icc 0 highTop →
          shiftedFeedbackHeight L (movingBarrierGraph l) x θ w∈Icc 0 highTop) →
        ∃ m : ProbabilityMeasure State, Ergodic (quotientPhysicalLift L) (m : Measure State) ∧
          IsCompact (m : Measure State).support ∧ (m : Measure State).support⊆movingUpperBand l ∧
          ((∀ x θ w, w∈Icc 0 highTop →
            shiftedFeedbackHeight L (movingBarrierGraph l) x θ w∈Ioo 0 highTop) →
              (m : Measure State).support⊆movingUpperOpen l) ∧
          (∃ p∈(m : Measure State).support, p.1=0) ∧
          (∀ᵐ p ∂((volume : Measure State).restrict (movingUpperBand l)),
            p∈forwardBasin (quotientPhysicalLift L) m ∧
              forwardClusterSet (quotientPhysicalLift L) p=(m : Measure State).support) ∧
          (m : Measure State).support.Infinite ∧
          ∃ A B H : ℝ, HorizontalConeJetBounds
            (barrierShift (movingBarrierGraph l) ∘ L ∘ barrierUnshift (movingBarrierGraph l))
            (liftHeightBand 0 highTop) (4*(k:ℝ)) A B H := by
  obtain ⟨k₀,hK⟩ := concrete_precritical_common_supported_basin P hδ hδ' hν hν' hεB hB₀
    (μ:=0) le_rfl (by simpa only [abs_zero] using P.positive_window.le)
  obtain ⟨B,hB,hBnd⟩ := reference_frozen_positive_three_jets δ ν ε η
  obtain ⟨k₁,B₁,_,hBlock⟩ := uniform_reference_coupled_blocks δ ν ε η 0 0 highTop
  refine ⟨max k₀ k₁,fun k hk => ?_⟩
  obtain ⟨τ,hτ,hLaw⟩ := hK k ((le_max_left _ _).trans hk)
  obtain ⟨_,H₁,hCone⟩ := hBlock k ((le_max_right _ _).trans hk)
  let R := referenceRealLift k δ ν ε η 0
  let K := max B (4*(k:ℝ)+1)
  have hK₁ : 1≤K := hB.trans (le_max_left _ _)
  let C := 5*K+8+128*(K+1)^2
  have hC : 0<C := by dsimp [C]; positivity
  let τ₀ := min 1 τ
  have hτ₀ : 0 < τ₀ := lt_min zero_lt_one hτ
  let r := min 1 (τ₀/C)
  have hr : 0<r := lt_min zero_lt_one (div_pos hτ₀ hC)
  have hr₁ : r≤1 := min_le_left _ _
  have hrτ : C*r≤τ₀ := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp (min_le_right _ _)
  refine ⟨r,hr,fun L hL hD l hl hls e he heR hℓ hℓ₁ hℓ₂ hNear hTrap => ?_⟩
  let H := barrierShift (movingBarrierGraph l) ∘ L ∘ barrierUnshift (movingBarrierGraph l)
  let F := quotientPhysicalLift H
  let G := quotientPhysicalLift L
  let A := movingBarrierQuotientHomeomorph hl hls
  have hHC : ContDiff ℝ 2 H :=
    (barrierShift_contDiff (movingBarrierGraph_contDiff hls)).comp
      (hL.comp (barrierUnshift_contDiff (movingBarrierGraph_contDiff hls)))
  have hHD := moving_barrier_conj_exact_deck hD hl
  have hFC := quotientPhysicalLift_continuous hHC.continuous hHD
  have hGC := quotientPhysicalLift_continuous hL.continuous hD
  have hIn : MapsTo F (physicalWindow 0 highTop) (physicalWindow 0 highTop) := by
    intro p hp
    obtain ⟨⟨x,θ,w⟩,rfl⟩ := liftProjection_openQuotient.surjective p
    change w∈Icc 0 highTop at hp
    unfold F
    rw [←quotientPhysicalLift_semiconj hHD]
    exact hTrap x θ w hp
  have hAB := (movingBarrierDisplacement_jet2 hls he hℓ hℓ₁ hℓ₂).2
  have hAB' : UniformChartJets (movingBarrierDisplacement l) 2 r :=
    fun p j hj => (hAB p j hj).trans heR
  have hRc : ContDiff ℝ 3 R := by
    rw [show R=barrierFixedMap (0,ν) (physicalSheetMap (physicalReferenceFamily k δ ε η)) from rfl]
    exact barrierFixedMap_contDiff _ (physicalSheetMap_contDiff (physicalReferenceFamily_contDiff k δ ε η 3))
  have hError := shifted_moving_upper_lift_jet_near hL hRc
    hK₁ (hBnd k 0) hr.le hr.le hr₁ hls hAB' hNear
  have hErrorLe : 5*K*r+8*r+2*r*(8*(K+r))^2 ≤ τ₀ := by
    refine le_trans ?_ hrτ
    have hh : (8*(K+r))^2≤(8*(K+1))^2 := pow_le_pow_left₀
      (mul_nonneg (by norm_num) (add_nonneg (zero_le_one.trans hK₁) hr.le))
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl K) hr₁) (by norm_num)) 2
    calc
      _ ≤ 5*K*r+8*r+2*r*(8*(K+1))^2 :=
        add_le_add (le_refl _) (mul_le_mul_of_nonneg_left hh (mul_nonneg (by norm_num) hr.le))
      _ = C*r := by dsimp [C]; ring
  have hE₀ : UniformLiftJetNear H R 0 highTop τ₀ :=
    ⟨fun p hp => (hError.map_error p hp).trans hErrorLe,
      fun p hp => (hError.first_error p hp).trans hErrorLe,
      fun p hp => (hError.second_error p hp).trans hErrorLe⟩
  have hτR : τ₀≤τ := min_le_right _ _
  have hE : UniformLiftJetNear H R 0 highTop τ :=
    ⟨fun p hp => (hE₀.map_error p hp).trans hτR,
      fun p hp => (hE₀.first_error p hp).trans hτR,
      fun p hp => (hE₀.second_error p hp).trans hτR⟩
  obtain ⟨_,law,_,_,_,_,_,hErg,hBasin⟩ := hLaw H F hHC hFC hHD.equivariant
    (quotientPhysicalLift_semiconj hHD) hIn hE
  let m : ProbabilityMeasure State := law.law.map measurable_subtype_coe.aemeasurable
  have hCJ : HorizontalConeJetBounds H (liftHeightBand 0 highTop) (4*(k:ℝ)) τ₀ B₁ H₁ :=
    (hCone H hτ₀.le (min_le_left _ _) hE₀.first_error hE₀.second_error).1
  obtain ⟨z,hz⟩ := law.physical_support_meets_zero_sheet hHC hFC (quotientPhysicalLift_semiconj hHD)
    hCJ (g:=fun _ => 0) continuous_const (fun _ => by norm_num)
  have hBand : (m : Measure State) (physicalWindow 0 highTop)ᶜ=0 := by
    have hClosed : IsClosed (physicalWindow 0 highTop) := (slab_compact 0 highTop).isClosed
    rw [ProbabilityMeasure.toMeasure_map,Measure.map_apply measurable_subtype_coe
      hClosed.isOpen_compl.measurableSet]
    rw [show (Subtype.val : UpperBandState→State) ⁻¹' (physicalWindow 0 highTop)ᶜ=∅ by
      ext x
      simp only [mem_preimage,mem_compl_iff,Set.mem_empty_iff_false,iff_false]
      exact fun hn => hn x.property,measure_empty]
  have hClosed : IsCompact (physicalWindow 0 highTop) := slab_compact 0 highTop
  have hSup : (m : Measure State).support⊆physicalWindow 0 highTop := by
    intro x hx
    by_contra hNot
    rw [Measure.support_eq_forall_isOpen] at hx
    exact (hx _ hNot hClosed.isClosed.isOpen_compl).ne' hBand
  have hComp := hClosed.of_isClosed_subset (m : Measure State).isClosed_support hSup
  have hSupOpen (hs : ∀ x θ w, w∈Icc 0 highTop →
      shiftedFeedbackHeight L (movingBarrierGraph l) x θ w∈Ioo 0 highTop) :
      (m : Measure State).support⊆openSlab 0 highTop := by
    have hh : MapsTo F (physicalWindow 0 highTop) (openSlab 0 highTop) := by
      intro p hp
      obtain ⟨⟨x,θ,w⟩,rfl⟩ := liftProjection_openQuotient.surjective p
      change w∈Icc 0 highTop at hp
      unfold F
      rw [←quotientPhysicalLift_semiconj hHD]
      exact hs x θ w hp
    exact (strict_band_support_interior hFC hh m hErg.toMeasurePreserving hBand).2
  have hA := moving_barrier_quotient_semiconj hD hl hls
  obtain ⟨hE',hSup',hAE⟩ := physical_supported_basin_change_coordinates A hA hGC
    (movingBarrierQuotientHomeomorph_inverse_quasiMeasurePreserving hl hls) hErg
    (slab_compact 0 highTop).isClosed.measurableSet hBasin
  refine ⟨m.map A.continuous.measurable.aemeasurable,hE',hSup' ▸ hComp.image A.continuous,?_,?_,?_,?_,?_,?_⟩
  · rw [hSup',←movingBarrierQuotientHomeomorph_image_upper hl hls]
    exact image_mono hSup
  · intro hStrict
    rw [hSup',←movingBarrierQuotientHomeomorph_image_open hl hls]
    exact image_mono (hSupOpen hStrict)
  · let p : State := (0,z.1,z.2.val)
    have hp : p∈(m : Measure State).support := by
      simpa only [p,centerSheetEmbedding,upperSheetPoint,AddCircle.coe_zero] using hz
    refine ⟨A p,hSup' ▸ mem_image_of_mem A hp,?_⟩
    rw [show A p = movingBarrierUnshiftQuotient l (0,z.1,z.2.val) from rfl,
      movingBarrierUnshift_axis hl]
  · rwa [show A '' slab 0 highTop=movingUpperBand l from
      movingBarrierQuotientHomeomorph_image_upper hl hls] at hAE
  · exact hSup' ▸ law.physical_support_infinite.image A.injective.injOn
  · exact ⟨τ₀,B₁,H₁,hCJ⟩

/-- Near the same fixed zero-height reference, the moving precritical
band has an ergodic law with full relative physical basin and common
forward support. Strict trapping comes from the moving-band estimate,
not from the reference parameter. The radius is selected before the
perturbed map, barrier, and precritical height. -/
theorem fixed_reference_moving_upper_physical_law
    {δ ν ε η ρ B₀ : ℝ} (P : GoodParameters ε η ρ)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/8) (hν : δ/(8*π) ≤ ν) (hν' : ν < δ/(4*π))
    (hεB : ε*B₀ < 1) (hB₀ : ∀ z∈Icc (-2:ℝ) 2, |deriv radial z|≤B₀) :
    ∃ k₀ : ℕ, ∀ k≥k₀, ∃ r>0,
      ∀ (L : LiftState→LiftState), ContDiff ℝ 2 L → ExactPhysicalDeck L (4*(k:ℤ)+1) →
      ∀ (l : ℝ→ℝ), Periodic l 1 → ContDiff ℝ 2 l →
      ∀ e : ℝ, 0≤e → 8*π*e≤r →
        (∀ t, ‖l t‖≤e) → (∀ t, ‖deriv l t‖≤e) → (∀ t, ‖deriv (deriv l) t‖≤e) →
        (∀ p : LiftState, p.2.2∈Icc (-1) (highTop+1) →
          ∀ j : ℕ, j≤2 →
            ‖iteratedFDeriv ℝ j (L-referenceRealLift k δ ν ε η 0) p‖≤r) →
        (∀ x θ w, w∈Icc 0 highTop →
          shiftedFeedbackHeight L (movingBarrierGraph l) x θ w∈Ioo 0 highTop) →
        ∃ m : ProbabilityMeasure State, Ergodic (quotientPhysicalLift L) (m : Measure State) ∧
          IsCompact (m : Measure State).support ∧ (m : Measure State).support⊆movingUpperOpen l ∧
          (∃ p∈(m : Measure State).support, p.1=0) ∧
          ∀ᵐ p ∂((volume : Measure State).restrict (movingUpperBand l)),
            p∈forwardBasin (quotientPhysicalLift L) m ∧
              forwardClusterSet (quotientPhysicalLift L) p=(m : Measure State).support := by
  obtain ⟨k₀,h⟩ := fixed_reference_moving_upper_physical_law_closed P hδ hδ' hν hν' hεB hB₀
  refine ⟨k₀,fun k hk => ?_⟩
  obtain ⟨r,hr,hLaw⟩ := h k hk
  refine ⟨r,hr,fun L hL hD l hl hls e he heR hℓ hℓ₁ hℓ₂ hNear hTrap => ?_⟩
  obtain ⟨m,hErg,hComp,_,hOpen,hMeet,hBasin,_,_⟩ :=
    hLaw L hL hD l hl hls e he heR hℓ hℓ₁ hℓ₂ hNear
      (fun x θ w hw => Ioo_subset_Icc_self (hTrap x θ w hw))
  exact ⟨m,hErg,hComp,hOpen hTrap,hMeet,hBasin⟩

#print axioms fixed_reference_moving_upper_physical_law
#print axioms fixed_reference_moving_upper_physical_law_closed

end
end BasinCrisis
