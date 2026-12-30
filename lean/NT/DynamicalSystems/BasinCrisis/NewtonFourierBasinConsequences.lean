import NT.DynamicalSystems.BasinCrisis.NewtonFourierCriticalLaw
import NT.DynamicalSystems.BasinCrisis.NewtonFourierFeedback
import NT.DynamicalSystems.BasinCrisis.PrecriticalMovingBoundary
import Mathlib.MeasureTheory.Measure.OpenPos

namespace BasinCrisis
namespace CoupledNewtonData

open Set Filter Function MeasureTheory NewtonLimitState.AnalyticRead
open scoped Topology ENNReal
noncomputable section

/-- An invariant probability supported in the compact band has
its support in the maximal core, since every forward image of
the band is compact and still has full mass. -/
theorem probability_support_subset_trapCore
    {F : State→State} (hF : Continuous F) {B : Set State} (hB : IsCompact B)
    (m : ProbabilityMeasure State) (hInv : MeasurePreserving F (m : Measure State) (m : Measure State))
    (hm : (m : Measure State).support⊆B) :
    (m : Measure State).support⊆trapCore F B := by
  intro p hp
  apply mem_trapCore.mpr
  intro n
  have hC := forwardImage_compact hF hB n
  have hNull : (m : Measure State) (forwardImage F B n)ᶜ=0 := by
    rw [←(hInv.iterate n).map_eq,Measure.map_apply (hF.iterate n).measurable
      hC.isClosed.isOpen_compl.measurableSet]
    exact measure_mono_null (fun x hx hs => hx ⟨x,hm hs,rfl⟩) (Measure.measure_compl_support)
  by_contra hNot
  rw [Measure.support_eq_forall_isOpen] at hp
  exact (hp _ hNot hC.isClosed.isOpen_compl).ne' hNull

/-- A full relative basin in a nonempty open physical neighborhood
has genuinely positive volume, for the same support and empirical
law. -/
theorem positive_actual_basin_volume {G : State→State} {m : ProbabilityMeasure State} {U : Set State}
    (hU : IsOpen U) (hNe : U.Nonempty)
    (hFull : ∀ᵐ p ∂((volume : Measure State).restrict U),
      p∈forwardBasin G m ∧ forwardClusterSet G p=(m : Measure State).support) :
    0 < (volume : Measure State) {p∈U | p∈forwardBasin G m ∧ forwardClusterSet G p=(m : Measure State).support} := by
  let B : Set State := {p | p∈forwardBasin G m ∧ forwardClusterSet G p=(m : Measure State).support}
  have hFull' : B∈ae ((volume : Measure State).restrict U) := hFull
  have hNull := mem_ae_iff.mp hFull'
  rw [Measure.restrict_apply' hU.measurableSet] at hNull
  have hU₀ : 0 < (volume : Measure State) U := hU.measure_pos volume hNe
  have hCover : U⊆(U∩B)∪(Bᶜ∩U) := by
    intro p hp
    by_cases h : p∈B
    · exact Or.inl ⟨hp,h⟩
    · exact Or.inr ⟨h,hp⟩
  have hh := (measure_mono (μ:=(volume : Measure State)) hCover).trans
    (measure_union_le (U∩B) (Bᶜ∩U))
  rw [hNull,add_zero] at hh
  exact hU₀.trans_le hh

/-- Low capture on the actual physical window implies that almost
no orbit in that window visits the disjoint upper band infinitely
often, hence no high survivor basin has positive volume there. -/
theorem null_upper_visitors_after_capture {G : State→State} {W U B : Set State}
    (hDis : Disjoint U B)
    (hCap : ∀ᵐ p ∂((volume : Measure State).restrict W),
      ∃ N : ℕ, ∀ n≥N, (G^[n]) p∈B) :
    ((volume : Measure State).restrict W) {p | ∃ᶠ n in atTop, (G^[n]) p∈U}=0 := by
  have hb : ∀ᵐ p ∂((volume : Measure State).restrict W),
      ¬(∃ᶠ n in atTop, (G^[n]) p∈U) :=
    hCap.mono (fun p hp hh => by
      obtain ⟨N,hN⟩ := hp
      have hlow : ∀ᶠ n in atTop, (G^[n]) p∈B := eventually_atTop.mpr ⟨N,hN⟩
      obtain ⟨n,hn,hn'⟩ := (hh.and_eventually hlow).exists
      exact disjoint_left.mp hDis hn hn')
  classical
  have hh := ae_iff.mp hb
  simpa only [not_not] using hh

/-- Same physical parameters and the same original unnormalized
map in all three regimes. The chosen precritical law has an open
full-basin neighborhood of positive volume; the critical law
itself meets that entry frontier exactly on the aperiodic contact;
above it infinitely recurring upper visits have zero volume. -/
structure PhysicalBasinLossConsequences
    {A : NewtonDeckAmbient} {L : PhysicalSheetInput→LiftState} {k : ℕ}
    {δ ε η α t D w τ ξ : ℝ} {ht : 0<t} {hd : D<1}
    {b0 : ContDiffBump (0:PhysicalSheetSlabCoordinates)} {ν r e band : ℝ}
    {H : FourierCriticalSheetRead A L k δ ε η α t D w τ ξ ht hd b0 ν}
    (P : FourierMovingBarrierRead H r e band) (hCost : newtonAxisJetFactor 3 t*D≤1/2)
    (radius : ℝ) : Prop where
  precritical : ∀ μ, H.read.criticalHeightParameter-μ∈Ioc 0 radius →
    let G := quotientPhysicalLift (frozenFeedbackLift L μ H.read.criticalAngleParameter)
    let Q := H.read.physicalQuotientNormalization ht hd H.is_real H.near_seed hCost
      H.sheet.smooth H.sheet_periodic μ
    let O := Q '' movingUpperOpen P.slope
    IsOpen O ∧ MapsTo G (Q '' movingUpperBand P.slope) O ∧
    ∃ m : ProbabilityMeasure State, Ergodic G (m : Measure State) ∧
      IsCompact (m : Measure State).support ∧ (m : Measure State).support⊆O ∧
      PhysicalRecurrentExpandingOrbit (frozenFeedbackLift L μ H.read.criticalAngleParameter)
        (m : Measure State).support ∧
      (∀ᵐ p ∂((volume : Measure State).restrict O),
        p∈forwardBasin G m ∧ forwardClusterSet G p=(m : Measure State).support) ∧
      0 < (volume : Measure State)
        {p∈O | p∈forwardBasin G m ∧ forwardClusterSet G p=(m : Measure State).support}
  critical :
    let μc := H.read.criticalHeightParameter
    let G := quotientPhysicalLift (frozenFeedbackLift L μc H.read.criticalAngleParameter)
    let Q := H.read.physicalQuotientNormalization ht hd H.is_real H.near_seed hCost
      H.sheet.smooth H.sheet_periodic μc
    ∃ m : ProbabilityMeasure State, Ergodic G (m : Measure State) ∧
      IsCompact (m : Measure State).support ∧ (m : Measure State).support⊆Q '' movingUpperBand P.slope ∧
      (m : Measure State).support ∩ frontier (Enters G (Q '' movingUpperBand P.slope))=Q '' range contact ∧
      PhysicalRecurrentExpandingOrbit (frozenFeedbackLift L μc H.read.criticalAngleParameter)
        (m : Measure State).support ∧
      ∀ᵐ p ∂((volume : Measure State).restrict (Q '' movingUpperBand P.slope)),
        p∈forwardBasin G m ∧ forwardClusterSet G p=(m : Measure State).support
  postcritical_loss : ∀ μ, μ-H.read.criticalHeightParameter∈Ioc 0 radius →
    let G := quotientPhysicalLift (frozenFeedbackLift L μ H.read.criticalAngleParameter)
    let Q := H.read.physicalQuotientNormalization ht hd H.is_real H.near_seed hCost
      H.sheet.smooth H.sheet_periodic μ
    ((volume : Measure State).restrict (Q '' physicalWindow (-2) 2))
      {p | ∃ᶠ n in atTop, (G^[n]) p∈Q '' movingUpperBand P.slope}=0

set_option maxHeartbeats 2400000 in
/-- Convert the selected laws and the local cutoffs into the exact
positive-basin, physical-support contact, and loss conclusions. -/
theorem physical_basin_loss_consequences_of_selected_laws
    {A : NewtonDeckAmbient} {L : PhysicalSheetInput→LiftState} {k : ℕ}
    {δ ε η α t D w τ ξ : ℝ} {ht : 0<t} {hd : D<1}
    {b0 : ContDiffBump (0:PhysicalSheetSlabCoordinates)} {ν r e band : ℝ}
    {H : FourierCriticalSheetRead A L k δ ε η α t D w τ ξ ht hd b0 ν}
    (P : FourierMovingBarrierRead H r e band) (hCost : newtonAxisJetFactor 3 t*D≤1/2)
    {radius cap : ℝ} (hRadius : radius≤cap)
    (hL : Continuous L) (degree : ℤ)
    (hX : ∀ p, L (p+(0,1))=L p+((degree:ℝ),0,0))
    (hΘ : ∀ p, L (p+(physicalSheetPhaseDeck,0))=L p+(0,1,0))
    (he : e≤1/2) (hBefore : FourierPrecriticalPhysicalRead P hCost radius)
    (hAfter : FourierPhysicalBasinRead P hCost radius)
    (hCritical : FourierCriticalSupportRead P hCost cap)
    (hApproach : FourierPrecriticalSupportApproach P hCost cap) :
    PhysicalBasinLossConsequences P hCost radius := by
  let Y := H.read
  let S := H.sheet
  let μc := Y.criticalHeightParameter
  let Q (μ : ℝ) := Y.physicalQuotientNormalization ht hd H.is_real H.near_seed hCost S.smooth H.sheet_periodic μ
  let G (μ : ℝ) := quotientPhysicalLift (frozenFeedbackLift L μ Y.criticalAngleParameter)
  have hC (μ : ℝ) : Continuous (G μ) := by
    apply quotientPhysicalLift_continuous
    · unfold frozenFeedbackLift barrierFixedMap
      have hIn : Continuous (barrierFixedInput (μ,Y.criticalAngleParameter)) := by
        unfold barrierFixedInput
        fun_prop
      have hOut : Continuous barrierFixedOutput := by unfold barrierFixedOutput; fun_prop
      exact hOut.comp ((show Continuous (physicalSheetMap L) by unfold physicalSheetMap physicalSheetForwardCenter; fun_prop).comp hIn)
    · exact frozenFeedbackLift_exact_deck hX hΘ μ Y.criticalAngleParameter
  have hℓ (θ : ℝ) : |P.slope θ|≤1/2 :=
    (by simpa only [Real.norm_eq_abs] using (P.slope_small θ).1 : |P.slope θ|≤e).trans he
  refine ⟨?_,?_,?_⟩
  · dsimp only
    intro μ hμ
    let O := Q μ '' movingUpperOpen P.slope
    have hO : IsOpen O := (Q μ).isOpenMap _ (movingUpperOpen_isOpen P.periodic P.smooth)
    have hONe : O.Nonempty := by
      refine ⟨Q μ (0,0,1/8),mem_image_of_mem _ ?_⟩
      change movingBarrierShiftQuotient P.slope (0,0,1/8)∈openSlab 0 highTop
      rw [movingBarrierShift_axis P.periodic]
      change (1/8:ℝ)∈Ioo 0 highTop
      constructor <;> norm_num
    have hSub : O⊆Q μ '' movingUpperBand P.slope := image_mono (movingUpperOpen_subset _)
    have hFDeck := Y.frozenNormalizedLift_exact_deck ht hd H.near_seed L S.graph degree μ
      H.sheet_periodic hX (physicalSheetMap_phase_unit_of_lift hΘ)
    have hH := hBefore.strict_trapping μ (sub_pos.mp hμ.1) hμ.2
    have hIn : MapsTo (quotientPhysicalLift (Y.frozenNormalizedLift ht hd H.near_seed L S.graph μ))
        (movingUpperBand P.slope) (movingUpperOpen P.slope) :=
      movingUpperBand_map_of_height hFDeck P.periodic (fun x θ z hz => (hH x θ z hz).2)
    have hTrans := Y.physicalQuotientNormalization_semiconj ht hd H.is_real H.near_seed hCost
      S.smooth H.sheet_periodic μ L degree hX hΘ
    have hStrict : MapsTo (G μ) (Q μ '' movingUpperBand P.slope) O := by
      rintro _ ⟨x,hx,rfl⟩
      change G μ (Q μ x)∈O
      have hh : Q μ ((quotientPhysicalLift (Y.frozenNormalizedLift ht hd H.near_seed L S.graph μ)) x)=
          G μ (Q μ x) := hTrans x
      rw [←hh]
      exact mem_image_of_mem _ (hIn hx)
    let Δ := μc-μ
    let μs (n : ℕ) := μc-(1/2:ℝ)^n*Δ
    have hGap (n : ℕ) : μc-μs n∈Ioc 0 cap := by
      have he : μc-μs n=(1/2:ℝ)^n*Δ := by dsimp [μs]; ring
      rw [he]
      have hd : 0<Δ := hμ.1
      refine ⟨mul_pos (pow_pos (by norm_num) _) hd,?_⟩
      exact (mul_le_of_le_one_left hd.le (pow_le_one₀ (by norm_num) (by norm_num))).trans
        (hμ.2.trans hRadius)
    have hSeq : Tendsto μs atTop (𝓝 μc) := by
      have hc : Tendsto (fun _ : ℕ => μc) atTop (𝓝 μc) := tendsto_const_nhds
      simpa only [μs,zero_mul,sub_zero] using hc.sub
        ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ)≤1/2) (by norm_num)).mul_const Δ)
    obtain ⟨m,hm,_⟩ := hApproach μs hGap hSeq
    have hμs : μs 0=μ := by dsimp [μs,Δ]; ring
    have hChosen := hm 0
    rw [hμs] at hChosen
    obtain ⟨hE,hComp,hSupp,hOrbit,hAE⟩ := hChosen
    have hAE' : ∀ᵐ p ∂((volume : Measure State).restrict O),
        p∈forwardBasin (G μ) (m 0) ∧ forwardClusterSet (G μ) p=(m 0 : Measure State).support :=
      ae_mono (Measure.restrict_mono hSub le_rfl) hAE
    exact ⟨hO,hStrict,m 0,hE,hComp,hSupp,hOrbit,hAE',positive_actual_basin_volume hO hONe hAE'⟩
  · dsimp only
    obtain ⟨m,hE,hComp,hContact,hBand,hOrbit,hAE⟩ := hCritical.law
    have hInside := probability_support_subset_trapCore (hC μc)
      ((movingUpperBand_compact P.periodic P.smooth).image (Q μc).continuous) m
      hE.toMeasurePreserving hBand
    have hContactEq : (m : Measure State).support ∩
        frontier (Enters (G μc) (Q μc '' movingUpperBand P.slope)) = Q μc '' range contact := by
      have hCore := hAfter.critical_frontier
      change trapCore (G μc) (Q μc '' movingUpperBand P.slope) ∩
        frontier (Enters (G μc) (Q μc '' movingUpperBand P.slope)) = Q μc '' range contact at hCore
      apply subset_antisymm
      · rw [←hCore]
        exact inter_subset_inter hInside Subset.rfl
      · intro p hp
        have hPf : p∈trapCore (G μc) (Q μc '' movingUpperBand P.slope) ∩
            frontier (Enters (G μc) (Q μc '' movingUpperBand P.slope)) := by rwa [hCore]
        exact ⟨hContact hp,hPf.2⟩
    exact ⟨m,hE,hComp,hBand,hContactEq,hOrbit,hAE⟩
  · dsimp only
    intro μ hμ
    have hCap := hAfter.postcritical_capture μ (sub_pos.mp hμ.1) hμ.2
    have hDis : Disjoint (Q μ '' movingUpperBand P.slope) (Q μ '' lowBand) :=
      (movingUpperBand_disjoint_lowBand P.periodic hℓ).image
        (show InjOn (Q μ) (univ : Set State) from (Q μ).injective.injOn) (subset_univ _) (subset_univ _)
    exact null_upper_visitors_after_capture hDis hCap

#print axioms probability_support_subset_trapCore
#print axioms positive_actual_basin_volume
#print axioms null_upper_visitors_after_capture
#print axioms physical_basin_loss_consequences_of_selected_laws

end
end CoupledNewtonData
end BasinCrisis
