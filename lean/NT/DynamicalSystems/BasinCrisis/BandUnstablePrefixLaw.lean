import NT.DynamicalSystems.BasinCrisis.UnstablePrefixInputLaw

namespace BasinCrisis

open Set Filter Function MeasureTheory
open scoped Topology ENNReal NNReal BoundedContinuousFunction BasinCrisis

noncomputable section

local instance : Fact ((0:ℝ)<1) := ⟨zero_lt_one⟩
local instance : BorelSpace (ℕ→State) :=
  @Pi.borelSpace ℕ (fun _ => State) inferInstance (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)

scoped instance bandHistoryBorelSpace (lo hi : ℝ) : BorelSpace (ℕ→BandState lo hi) :=
  @Pi.borelSpace ℕ (fun _ => BandState lo hi) inferInstance (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)

def exactLineRecordOn {I X : Type*} [TopologicalSpace I] [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace I] [OpensMeasurableSpace I]
    [MeasurableSpace X] [BorelSpace X]
    (F : X→X) (hF : Continuous F) (start : I→X) (hStart : Continuous start)
    (μ : ProbabilityMeasure I) (n : ℕ) : ProbabilityMeasure (ℕ→X) :=
  μ.map (f:=fun t => pastRecord F (start t) n)
    ((continuous_pastRecord hF n).comp hStart).measurable.aemeasurable

theorem exactLineRecordOn_shift {I X : Type*} [TopologicalSpace I] [TopologicalSpace X]
    [SecondCountableTopology X] [MeasurableSpace I] [OpensMeasurableSpace I]
    [MeasurableSpace X] [BorelSpace X]
    (F : X→X) (hF : Continuous F) (start : I→X) (hStart : Continuous start)
    (μ : ProbabilityMeasure I) (n : ℕ) :
    (exactLineRecordOn F hF start hStart μ n).map (appendPresent_continuous hF).measurable.aemeasurable =
      exactLineRecordOn F hF start hStart μ (n+1) := by
  apply Subtype.ext
  change ((μ : Measure I).map (fun t => pastRecord F (start t) n)).map
    (appendPresent F) = (μ : Measure I).map (fun t => pastRecord F (start t) (n+1))
  have hM : Measurable (fun t => pastRecord F (start t) n) :=
    ((continuous_pastRecord hF n).comp hStart).measurable
  rw [Measure.map_map (appendPresent_continuous hF).measurable hM]
  congr 1
  exact funext fun t => pastRecord_append F (start t) n

def bandHistoryValue (lo hi : ℝ) (x : ℕ→BandState lo hi) (i : ℕ) : State := (x i).val

theorem bandHistoryValue_continuous (lo hi : ℝ) : Continuous (bandHistoryValue lo hi) :=
  continuous_pi fun i => continuous_subtype_val.comp (continuous_apply i)

theorem bandHistoryValue_injective (lo hi : ℝ) : Injective (bandHistoryValue lo hi) :=
  fun _ _ h => funext fun i => Subtype.ext (congrFun h i)

theorem physical_prefix_graph_in_band
    {L : LiftState→LiftState} {F : State→State}
    (hLift : Semiconj liftProjection L F) {lo hi : ℝ}
    (hIn : MapsTo F (physicalWindow lo hi) (physicalWindow lo hi))
    {p : LiftState} (hp : p.2.2∈Icc lo hi) {r ρ : ℝ}
    {g : LocalLiftGraphSpace p r ρ} (gLocal : ℕ→LocalLiftGraphSpace p r ρ)
    (a : ℕ→C(LocalGraphBase r,ℝ)) (deck : ℕ→ℤ)
    (hExact : ∀ m x, (L^[m]) (a m x,p.2)=liftGraphPoint p (gLocal m) x+deckTranslation (deck m) 0)
    (hConv : Tendsto gLocal atTop (𝓝 g)) :
    ∀ x, liftProjection (liftGraphPoint p g x)∈physicalWindow lo hi := by
  intro x
  have hEach (m : ℕ) : liftProjection (liftGraphPoint p (gLocal m) x)∈physicalWindow lo hi := by
    have h := (hIn.iterate m) (show liftProjection (a m x,p.2)∈physicalWindow lo hi from hp)
    rw [←hLift.iterate_right,hExact,liftProjection_add_horizontal_deck] at h
    exact h
  have hC : Continuous (fun g' : LocalLiftGraphSpace p r ρ => liftProjection (liftGraphPoint p g' x)) :=
    continuous_projection_of_lift.comp (continuous_const.prodMk
      ((continuous_eval_const x).comp continuous_subtype_val))
  exact (slab_compact lo hi).isClosed.mem_of_tendsto (hC.continuousAt.tendsto.comp hConv)
    (Eventually.of_forall hEach)

def bandGraphStart (lo hi : ℝ) (p : LiftState) {r ρ : ℝ}
    (g : LocalLiftGraphSpace p r ρ)
    (hg : ∀ x, liftProjection (liftGraphPoint p g x)∈physicalWindow lo hi)
    (x : LocalGraphBase r) : BandState lo hi :=
  ⟨liftProjection (liftGraphPoint p g x),hg x⟩

theorem bandGraphStart_continuous (lo hi : ℝ) (p : LiftState) {r ρ : ℝ}
    (g : LocalLiftGraphSpace p r ρ)
    (hg : ∀ x, liftProjection (liftGraphPoint p g x)∈physicalWindow lo hi) :
    Continuous (bandGraphStart lo hi p g hg) :=
  (continuous_projection_of_lift.comp
    ((continuous_const.add continuous_subtype_val).prodMk g.val.continuous)).subtype_mk _

def clippedBandPrefixRecord (F : State→State) (hF : Continuous F) (lo hi : ℝ)
    (hIn : MapsTo F (physicalWindow lo hi) (physicalWindow lo hi))
    (p : LiftState) (hp : p.2.2∈Icc lo hi) (W : SeedInterval) (m n : ℕ) :
    ProbabilityMeasure (ℕ→BandState lo hi) :=
  (bandRecordLaw F hF lo hi hIn p.2 hp (m+n) W).map
    (clipPrefixHistory_continuous n).measurable.aemeasurable

theorem clippedBandPrefixRecord_project
    (F : State→State) (hF : Continuous F) (lo hi : ℝ)
    (hIn : MapsTo F (physicalWindow lo hi) (physicalWindow lo hi))
    (p : LiftState) (hp : p.2.2∈Icc lo hi) (W : SeedInterval) (m n : ℕ) :
    (clippedBandPrefixRecord F hF lo hi hIn p hp W m n).map
      (bandHistoryValue_continuous lo hi).measurable.aemeasurable =
    (physicalSeedRecordLaw F hF p W (m+n)).map (clipPrefixHistory_continuous n).measurable.aemeasurable := by
  let X := BandState lo hi
  let G := bandDynamics F lo hi hIn
  let u : ℝ→ℕ→X := fun t => pastRecord G (bandLine lo hi p.2 hp t) (m+n)
  let v : ℝ→ℕ→State := fun t => pastRecord F (liftProjection (t,p.2)) (m+n)
  let c : (ℕ→X)→(ℕ→X) := clipPrefixHistory n
  let d : (ℕ→State)→(ℕ→State) := clipPrefixHistory n
  let e : (ℕ→X)→(ℕ→State) := bandHistoryValue lo hi
  have hu : Measurable u := ((continuous_pastRecord (bandDynamics_cont F hF lo hi hIn) _).comp
    (bandLine_cont lo hi p.2 hp)).measurable
  have hv : Measurable v := ((continuous_pastRecord hF _).comp
    (continuous_projection_of_lift.comp (continuous_id.prodMk continuous_const))).measurable
  have hc : Measurable c := (clipPrefixHistory_continuous n).measurable
  have hd : Measurable d := (clipPrefixHistory_continuous n).measurable
  have he : Measurable e := (bandHistoryValue_continuous lo hi).measurable
  apply Subtype.ext
  change (((W.lengthLaw : Measure ℝ).map u).map c).map e =
    ((W.lengthLaw : Measure ℝ).map v).map d
  rw [Measure.map_map hc hu,Measure.map_map he (hc.comp hu),Measure.map_map hd hv]
  congr 1
  funext t i
  have hSem : Semiconj (Subtype.val : X→State) G F := fun _ => rfl
  exact hSem.iterate_right (m+n-min n i) (bandLine lo hi p.2 hp t)

theorem bandGraphRecord_project (F : State→State) (hF : Continuous F) (lo hi : ℝ)
    (hIn : MapsTo F (physicalWindow lo hi) (physicalWindow lo hi))
    (p : LiftState) {r ρ : ℝ} (g : LocalLiftGraphSpace p r ρ)
    (hg : ∀ x, liftProjection (liftGraphPoint p g x)∈physicalWindow lo hi)
    (μ : ProbabilityMeasure (LocalGraphBase r)) (n : ℕ) :
    (exactLineRecordOn (bandDynamics F lo hi hIn) (bandDynamics_cont F hF lo hi hIn)
      (bandGraphStart lo hi p g hg) (bandGraphStart_continuous lo hi p g hg) μ n).map
      (bandHistoryValue_continuous lo hi).measurable.aemeasurable =
      prefixGraphRecordLaw F hF p g μ n := by
  let X := BandState lo hi
  let G := bandDynamics F lo hi hIn
  let u : LocalGraphBase r→ℕ→X := fun t => pastRecord G (bandGraphStart lo hi p g hg t) n
  let v : LocalGraphBase r→ℕ→State := fun t => pastRecord F (liftProjection (liftGraphPoint p g t)) n
  have hu : Measurable u := ((continuous_pastRecord (bandDynamics_cont F hF lo hi hIn) _).comp
    (bandGraphStart_continuous lo hi p g hg)).measurable
  apply Subtype.ext
  change ((μ : Measure (LocalGraphBase r)).map u).map (bandHistoryValue lo hi) =
    (μ : Measure (LocalGraphBase r)).map v
  rw [Measure.map_map (bandHistoryValue_continuous lo hi).measurable hu]
  congr 1
  funext t i
  have hSem : Semiconj (Subtype.val : X→State) G F := fun _ => rfl
  exact hSem.iterate_right (n-i) (bandGraphStart lo hi p g hg t)

set_option maxHeartbeats 1000000 in
theorem weak_clipped_band_prefix_records
    {F : State→State} (hF : Continuous F) (lo hi : ℝ)
    (hIn : MapsTo F (physicalWindow lo hi) (physicalWindow lo hi))
    {p : LiftState} (hp : p.2.2∈Icc lo hi)
    {r ρ : ℝ} {g : LocalLiftGraphSpace p r ρ}
    (hg : ∀ x, liftProjection (liftGraphPoint p g x)∈physicalWindow lo hi)
    (W : ℕ→SeedInterval) (φ : ℕ→ℕ) (μ : ProbabilityMeasure (LocalGraphBase r))
    (h : ∀ n, Tendsto (fun i => (physicalSeedRecordLaw F hF p (W (φ i)) (φ i+n)).map
      (clipPrefixHistory_continuous n).measurable.aemeasurable)
        atTop (𝓝 (prefixGraphRecordLaw F hF p g μ n))) :
    ∀ n, Tendsto (fun i => clippedBandPrefixRecord F hF lo hi hIn p hp (W (φ i)) (φ i) n)
      atTop (𝓝 (exactLineRecordOn (bandDynamics F lo hi hIn) (bandDynamics_cont F hF lo hi hIn)
        (bandGraphStart lo hi p g hg) (bandGraphStart_continuous lo hi p g hg) μ n)) := by
  letI : CompactSpace (BandState lo hi) := isCompact_iff_compactSpace.mp (slab_compact lo hi)
  letI : MetricSpace (ℕ→BandState lo hi) := TopologicalSpace.metrizableSpaceMetric _
  letI : MetricSpace (ℕ→State) := TopologicalSpace.metrizableSpaceMetric _
  intro n
  have hE := compact_probability_map_isClosedEmbedding (bandHistoryValue_continuous lo hi)
    (bandHistoryValue_injective lo hi)
  apply hE.tendsto_nhds_iff.mpr
  rw [show _ = prefixGraphRecordLaw F hF p g μ n from bandGraphRecord_project F hF lo hi hIn p g hg μ n]
  exact (h n).congr fun i => (clippedBandPrefixRecord_project F hF lo hi hIn p hp (W (φ i)) (φ i) n).symm

#print axioms exactLineRecordOn_shift
#print axioms physical_prefix_graph_in_band
#print axioms clippedBandPrefixRecord_project
#print axioms bandGraphRecord_project
#print axioms weak_clipped_band_prefix_records

end
end BasinCrisis
