import NT.DynamicalSystems.AutonomousAttractor.RoofMeasureTransport
import NT.DynamicalSystems.AutonomousAttractor.ResponseProductAttractorDynamics
import NT.DynamicalSystems.AutonomousAttractor.ResponseProductAttractorThin
import Mathlib.MeasureTheory.Measure.Support

namespace AutonomousStrange.BaseProjective

open Filter Function Set MeasureTheory
open scoped Topology ENNReal
noncomputable section

open ResponseTriangular

abbrev RotationBase := UnitAddCircle×UnitAddCircle

variable (p : Parameter) (i : SmoothResponseChoice) (d : ClockDenominators)
  (line : UnitAddCircle→UnitAddCircle)

local notation "μ₀" => ClockDenominators.sectionHaar

/-- Lift the two-circle section to the physical coordinates, using the
supplied unstable line and the exact discounted response. The order of
the source variables is clock phase, then base phase. -/
def invariantSectionLift (a : RotationBase) : SectionState :=
  sectionGraphPoint p i ((a.2,line a.2),a.1)

theorem measurable_invariantSectionLift (hline : Measurable line) :
    Measurable (invariantSectionLift p i line) :=
  (continuous_sectionGraphPoint p i).measurable.comp
    ((measurable_snd.prodMk (hline.comp measurable_snd)).prodMk measurable_fst)

/-- The graph lift respects the original section return almost everywhere
when the supplied projective line obeys its covariance equation. -/
theorem invariantSectionLift_ae_return
    (hline : ∀ᵐ θ ∂(volume : Measure UnitAddCircle),
      line (θ+(p.1:UnitAddCircle))=(baseReturn p (θ,line θ)).2) :
    ∀ᵐ a ∂μ₀, invariantSectionLift p i line (d.sectionRotation p.1 a)=
      sectionReturn p d.beta i (invariantSectionLift p i line a) := by
  have hProj : Measure.QuasiMeasurePreserving (Prod.snd : RotationBase→UnitAddCircle)
      μ₀ (volume : Measure UnitAddCircle) := Measure.quasiMeasurePreserving_snd
  filter_upwards [hProj.ae hline] with a ha
  have hPair : (a.2+(p.1:UnitAddCircle),line (a.2+(p.1:UnitAddCircle)))=
      baseReturn p (a.2,line a.2) :=
    Prod.ext (baseReturn_phase p (a.2,line a.2)).symm ha
  have he : sectionReturn p d.beta i (sectionGraphPoint p i ((a.2,line a.2),a.1))=
      sectionGraphPoint p i (baseReturn p (a.2,line a.2),a.1+(d.beta:UnitAddCircle)) := by
    refine Prod.ext ?_ ?_
    · rfl
    · refine Prod.ext ?_ ?_
      · rfl
      · exact (responseGraph_equation (baseReturn p) (responseChoiceRho_pos i).le
          (responseChoiceRho_lt_one i) _ (responseChoiceOn_bound i Prod.fst Prod.snd) (a.2,line a.2)).symm
  change sectionGraphPoint p i ((a.2+(p.1:UnitAddCircle),line (a.2+(p.1:UnitAddCircle))),
    a.1+(d.beta:UnitAddCircle))=_
  rw [hPair,← he]
  rfl

variable (c : ℝ) {B : ℝ} (hB : 0≤B) (hPulse : ∀ s, sectionPulse s≤B)
  (hR : ∀ x, |cosineRoof d.q c x-1|≤(2*(B+1))⁻¹)

local notation "C" => productRoof p d.beta i d.strict c hB hR
local notation "F" => roofToProduct p d.beta i d.strict c hB hPulse hR
local notation "T" => productTime p d.beta i d.strict c hB hPulse hR
local notation "L" => invariantSectionLift p i line
local notation "M" => RoofClock.RoofSpace C

include hB hR in
theorem responseCircleRoof_lower (φ : UnitAddCircle) : (1/2:ℝ)≤circleRoof d.q c φ := by
  obtain ⟨s,hs⟩ := QuotientAddGroup.mk_surjective φ
  rw [← hs,circleRoof_coe]
  exact (roof_mem_of_close hB (hR s)).1

abbrev sourceResponseClock : RoofClock RotationBase :=
  d.suspensionClock p.1 c (1/2) (by norm_num) (responseCircleRoof_lower d c hB hR)

local notation "D" => sourceResponseClock p d c hB hR

abbrev sourceResponseMeasure : Measure (RotationBase×ℝ) :=
  ((μ₀).prod volume).restrict (roofStrip (D).roof)

local notation "μ" => sourceResponseMeasure p d c hB hR

/-- Normalize the lifted section in the actual roof clock and take the
previously checked diffeomorphism to the literal autonomous product. -/
def invariantFlowLift (z : RotationBase×ℝ) : ProductPhaseSpace :=
  F ((C).normalize (Prod.map L id z))

local notation "J" => invariantFlowLift p i d line c hB hPulse hR

theorem measurable_invariantFlowLift (hline : Measurable line) : Measurable J :=
  ((responseProductHomeomorph p d.beta i d.strict c hB hPulse hR).continuous.comp
    (C).normalize_continuous).measurable.comp
      (((measurable_invariantSectionLift p i line hline).comp measurable_fst).prodMk measurable_snd)

def invariantProductMeasure : Measure ProductPhaseSpace := Measure.map J μ

local notation "ν" => invariantProductMeasure p i d line c hB hPulse hR

theorem invariantProductMeasure_univ (hline : Measurable line) : ν univ=1 := by
  unfold invariantProductMeasure
  rw [Measure.map_apply (measurable_invariantFlowLift p i d line c hB hPulse hR hline)
    MeasurableSet.univ,preimage_univ]
  exact d.suspensionClock_measure_one p.1 c (1/2) (by norm_num) (responseCircleRoof_lower d c hB hR)

theorem invariantFlowLift_ae_time
    (hline : ∀ᵐ θ ∂(volume : Measure UnitAddCircle),
      line (θ+(p.1:UnitAddCircle))=(baseReturn p (θ,line θ)).2) :
    ∀ᵐ z ∂μ, ∀ t, J ((D).move t z)=T t (J z) := by
  have hBase : MeasurePreserving (D).base μ₀ μ₀ := d.sectionRotation_measurePreserving p.1
  have hReturn : ∀ᵐ a ∂μ₀, L ((D).base a)=(C).base (L a) :=
    invariantSectionLift_ae_return p i d line hline
  have hRoof (a : RotationBase) : (C).roof (L a)=(D).roof a := rfl
  filter_upwards [(D).ae_move_semiconj C L hBase hReturn hRoof] with z hz t
  unfold invariantFlowLift
  rw [hz t,RoofClock.normalize_move_eq_time,productTime_conjugacy]

theorem invariantProductMeasure_preserved (hmeas : Measurable line)
    (hline : ∀ᵐ θ ∂(volume : Measure UnitAddCircle),
      line (θ+(p.1:UnitAddCircle))=(baseReturn p (θ,line θ)).2) (t : ℝ) :
    MeasurePreserving (T t) ν ν := by
  have hJ := measurable_invariantFlowLift p i d line c hB hPulse hR hmeas
  have hT := (continuous_productTime_map p d.beta i d.strict c hB hPulse hR t).measurable
  have hD : MeasurePreserving ((D).move t) μ μ :=
    d.suspensionClock_preserves p.1 c (1/2) (by norm_num) (responseCircleRoof_lower d c hB hR) t
  have hE : J ∘ (D).move t =ᵐ[μ] T t ∘ J :=
    (invariantFlowLift_ae_time p i d line c hB hPulse hR hline).mono (fun _ h => h t)
  refine ⟨hT,?_⟩
  unfold invariantProductMeasure
  rw [Measure.map_map hT hJ,← Measure.map_congr hE,← Measure.map_map hJ hD.measurable,hD.map_eq]

theorem invariantFlowLift_mem_attractor (z : RotationBase×ℝ) :
    J z∈productAttractor p d.beta i d.strict c hB hPulse hR := by
  refine ⟨(C).normalize (Prod.map L id z),?_,rfl⟩
  apply (productRoof_normalize_mem_suspendedGraph p d.beta i d.strict c hB hR _).2
  exact ⟨((z.1.2,line z.1.2),z.1.1),rfl⟩

/-- The pushed measure has full support on the exact attractor under
product minimality, rather than just assigning the attractor mass one. -/
theorem invariantProductMeasure_support (hmeas : Measurable line)
    (hline : ∀ᵐ θ ∂(volume : Measure UnitAddCircle),
      line (θ+(p.1:UnitAddCircle))=(baseReturn p (θ,line θ)).2)
    (hMin : ForwardMinimal (ClockMinimalSet.turn (baseReturn p) (d.beta:UnitAddCircle))) :
    (ν).support=productAttractor p d.beta i d.strict c hB hPulse hR := by
  let K := productAttractor p d.beta i d.strict c hB hPulse hR
  have hJ := measurable_invariantFlowLift p i d line c hB hPulse hR hmeas
  have hClosed : IsClosed K := (isCompact_productAttractor p d.beta i d.strict c hB hPulse hR).isClosed
  have hK : K ∈ ae ν := (mem_ae_map_iff hJ.aemeasurable hClosed.measurableSet).2
    (Eventually.of_forall (invariantFlowLift_mem_attractor p i d line c hB hPulse hR))
  have hSub : (ν).support⊆K := Measure.support_subset_of_isClosed hClosed hK
  have hnz : ν≠0 := by
    intro he
    have h := invariantProductMeasure_univ p i d line c hB hPulse hR hmeas
    simp [he] at h
  obtain ⟨x,hx⟩ := Measure.nonempty_support hnz
  refine subset_antisymm hSub ?_
  rw [← productAttractor_forwardOrbit_closure p d.beta i d.strict c hB hPulse hR hMin x (hSub hx)]
  apply closure_minimal _ Measure.isClosed_support
  rintro _ ⟨t,_,rfl⟩
  apply (Measure.mem_support_iff_forall _).2
  intro U hU
  have hc : ContinuousAt (T t) x :=
    (continuous_productTime_map p d.beta i d.strict c hB hPulse hR t).continuousAt
  have hPos := (Measure.mem_support_iff_forall _).1 hx (T t ⁻¹' U) (hc.preimage_mem_nhds hU)
  by_contra! h
  have hν := invariantProductMeasure_preserved p i d line c hB hPulse hR hmeas hline t
  exact hPos.ne' (hν.quasiMeasurePreserving.preimage_null (nonpos_iff_eq_zero.mp h))

/-- Every square-integrable eigenfunction of the actual product time
action for the pushed measure is constant, and vanishes at nonzero
frequency. No identification with ambient time averages is assumed. -/
theorem invariantProductMeasure_eigenfunctions (hmeas : Measurable line)
    (hline : ∀ᵐ θ ∂(volume : Measure UnitAddCircle),
      line (θ+(p.1:UnitAddCircle))=(baseReturn p (θ,line θ)).2)
    (hβ : Irrational d.beta)
    (hDense : DenseRange (fun k : ℤ => k • ((d.beta:UnitAddCircle),(p.1:UnitAddCircle))))
    (hc : c≠0) {freq : ℝ} (f : ProductPhaseSpace→ℂ) (hfmeas : Measurable f) (hf : MemLp f 2 ν)
    (he : ∀ t, ∀ᵐ z ∂ν, f (T t z)=clockCharacter (freq*t)*f z) :
    ∃ z : ℂ, (f =ᵐ[ν] fun _ => z) ∧ (freq≠0 → z=0) := by
  have hJ := measurable_invariantFlowLift p i d line c hB hPulse hR hmeas
  have hMP : MeasurePreserving J μ ν := ⟨hJ,rfl⟩
  have hLift (t : ℝ) : ∀ᵐ z ∂μ, (f ∘ J) ((D).move t z)=clockCharacter (freq*t)*(f ∘ J) z := by
    filter_upwards [hMP.quasiMeasurePreserving.ae (he t),
      invariantFlowLift_ae_time p i d line c hB hPulse hR hline] with z hz hJz
    exact (congrArg f (hJz t)).trans hz
  obtain ⟨z,hz,hZero⟩ := d.suspensionClock_eigenfunctions hβ p.1 hDense hc (by norm_num : (0:ℝ)<1/2)
    (responseCircleRoof_lower d c hB hR) (f ∘ J) (hfmeas.comp hJ) (hf.comp_measurePreserving hMP) hLift
  refine ⟨z,?_,hZero⟩
  exact (ae_map_iff hJ.aemeasurable (measurableSet_eq_fun hfmeas measurable_const)).2 hz

#print axioms invariantFlowLift_ae_time
#print axioms invariantProductMeasure_univ
#print axioms invariantProductMeasure_preserved
#print axioms invariantProductMeasure_support
#print axioms invariantProductMeasure_eigenfunctions

end
end AutonomousStrange.BaseProjective
