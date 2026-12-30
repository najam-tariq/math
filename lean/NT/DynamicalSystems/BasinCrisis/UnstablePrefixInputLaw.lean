import NT.DynamicalSystems.BasinCrisis.UnstableGraphSeedPrefixes
import NT.DynamicalSystems.BasinCrisis.WeakVaryingCharts
import Mathlib.Topology.ContinuousMap.Interval

namespace BasinCrisis

open Filter Function Set MeasureTheory
open scoped Topology ENNReal NNReal BoundedContinuousFunction BasinCrisis

noncomputable section

local instance : Fact ((0:ℝ)<1) := ⟨zero_lt_one⟩
local instance : BorelSpace (ℕ→State) :=
  @Pi.borelSpace ℕ (fun _ => State) inferInstance (fun _ => inferInstance)
    (fun _ => inferInstance) (fun _ => inferInstance) (fun _ => inferInstance)

theorem continuous_projection_of_lift : Continuous liftProjection :=
  (LipschitzWith.of_dist_le_mul (K:=1) (fun x y => by
    simpa only [NNReal.coe_one,one_mul] using liftProjection_dist_le x y)).continuous

/-- Recover the coordinate on the entire prefix image from the actual
lift, removing its integer translation. Clipping only extends the
definition off the source interval. -/
def prefixHorizontalParameter {L : LiftState→LiftState} (hL : Continuous L)
    (p : LiftState) (r : ℝ) (hr : 0≤r) (m : ℕ) (d : ℤ) : C(ℝ,LocalGraphBase r) :=
  ⟨fun t => projIcc (-r) r (by linarith only [hr]) (((L^[m]) (t,p.2)).1-(p.1+(d:ℝ))),
    (continuous_projIcc (h:=(by linarith only [hr] : -r≤r))).comp (((hL.iterate m).comp (continuous_id.prodMk continuous_const)).fst.sub
      continuous_const)⟩

def prefixInputLaw {L : LiftState→LiftState} (hL : Continuous L)
    (p : LiftState) (r : ℝ) (hr : 0≤r) (W : SeedInterval) (m : ℕ) (d : ℤ) :
    ProbabilityMeasure (LocalGraphBase r) :=
  W.lengthLaw.map (prefixHorizontalParameter hL p r hr m d).continuous.measurable.aemeasurable

def clipPrefixHistory {X : Type*} (n : ℕ) (u : ℕ→X) (i : ℕ) : X := u (min n i)

theorem clipPrefixHistory_continuous {X : Type*} [TopologicalSpace X] (n : ℕ) :
    Continuous (clipPrefixHistory (X:=X) n) :=
  continuous_pi fun i => continuous_apply (min n i)

def prefixGraphObservation (F : State→State) (p : LiftState) {r ρ : ℝ} (n : ℕ)
    (u : LocalLiftGraphSpace p r ρ × LocalGraphBase r) : ℕ→State :=
  pastRecord F (liftProjection (liftGraphPoint p u.1 u.2)) n

theorem prefixGraphObservation_continuous (F : State→State) (hF : Continuous F)
    (p : LiftState) {r ρ : ℝ} (n : ℕ) :
    Continuous (prefixGraphObservation F p (r:=r) (ρ:=ρ) n) := by
  apply (continuous_pastRecord hF n).comp
  apply continuous_projection_of_lift.comp
  have hEval : Continuous (fun u : LocalLiftGraphSpace p r ρ × LocalGraphBase r => u.1.val u.2) :=
    (continuous_subtype_val.comp continuous_fst).eval continuous_snd
  exact (continuous_const.add (continuous_subtype_val.comp continuous_snd)).prodMk hEval

def prefixGraphRecordLaw (F : State→State) (hF : Continuous F) (p : LiftState) {r ρ : ℝ}
    (g : LocalLiftGraphSpace p r ρ) (baseLaw : ProbabilityMeasure (LocalGraphBase r)) (n : ℕ) :
    ProbabilityMeasure (ℕ→State) :=
  baseLaw.map (f:=fun x => prefixGraphObservation F p n (g,x))
    ((prefixGraphObservation_continuous F hF p n).comp (continuous_const.prodMk continuous_id)).measurable.aemeasurable

def physicalSeedRecordLaw (F : State→State) (hF : Continuous F) (p : LiftState)
    (W : SeedInterval) (age : ℕ) : ProbabilityMeasure (ℕ→State) :=
  exactLineRecord F hF (fun t => liftProjection (t,p.2))
    (continuous_projection_of_lift.comp (continuous_id.prodMk continuous_const)) age W

set_option maxHeartbeats 900000 in
/-- The record of any finite observation window starting at the prefix is
literally the record from the transformed graph with its pushed input
probability. No replacement by uniform length is needed. -/
theorem prefix_graph_record_exact {L : LiftState→LiftState} {F : State→State}
    (hL : Continuous L) (hF : Continuous F) (hLift : Semiconj liftProjection L F)
    {p : LiftState} {r ρ : ℝ} (hr : 0≤r) (W : SeedInterval) (m n : ℕ) (d : ℤ)
    (g : LocalLiftGraphSpace p r ρ) (a : C(LocalGraphBase r,ℝ))
    (hRange : range a=Icc W.left W.right)
    (hExact : ∀ x, (L^[m]) (a x,p.2)=liftGraphPoint p g x+deckTranslation d 0) :
    (physicalSeedRecordLaw F hF p W (m+n)).map
      (clipPrefixHistory_continuous n).measurable.aemeasurable =
      prefixGraphRecordLaw F hF p g (prefixInputLaw hL p r hr W m d) n := by
  let b := prefixHorizontalParameter hL p r hr m d
  have hba (x : LocalGraphBase r) : b (a x)=x := by
    have hProj : ((L^[m]) (a x,p.2)).1=p.1+x.val+(d:ℝ) := by
      simpa only [liftGraphPoint,Prod.fst_add,deckTranslation] using congrArg Prod.fst (hExact x)
    change projIcc (-r) r (by linarith only [hr] : -r≤r) (((L^[m]) (a x,p.2)).1-(p.1+(d:ℝ)))=x
    rw [hProj,show p.1+x.val+(d:ℝ)-(p.1+(d:ℝ))=x.val by ring]
    exact projIcc_val (by linarith only [hr]) x
  have hStart (x : LocalGraphBase r) :
      (F^[m]) (liftProjection (a x,p.2))=liftProjection (liftGraphPoint p g x) := by
    rw [←hLift.iterate_right,hExact,liftProjection_add_horizontal_deck]
  have hobs : Measurable (fun x : LocalGraphBase r => prefixGraphObservation F p n (g,x)) :=
    ((prefixGraphObservation_continuous F hF p (r:=r) (ρ:=ρ) n).comp
      (continuous_const.prodMk continuous_id : Continuous (fun x : LocalGraphBase r => (g,x)))).measurable
  let recd (t : ℝ) := pastRecord F (liftProjection (t,p.2)) (m+n)
  have hRec : Measurable recd :=
    ((continuous_pastRecord hF _).comp
      (continuous_projection_of_lift.comp (continuous_id.prodMk continuous_const))).measurable
  apply Subtype.ext
  change ((W.lengthLaw : Measure ℝ).map recd).map (clipPrefixHistory n) =
    ((W.lengthLaw : Measure ℝ).map b).map (fun x => prefixGraphObservation F p n (g,x))
  rw [Measure.map_map (clipPrefixHistory_continuous n).measurable hRec,
    Measure.map_map hobs b.continuous.measurable]
  apply Measure.map_congr
  have hAE : ∀ᵐ t ∂(W.lengthLaw : Measure ℝ), t∈Ioc W.left W.right := by
    change ∀ᵐ t ∂((ENNReal.ofReal W.width)⁻¹ • (volume : Measure ℝ).restrict (Ioc W.left W.right)),
      t∈Ioc W.left W.right
    exact Measure.ae_smul_measure (ae_restrict_mem measurableSet_Ioc) _
  filter_upwards [hAE] with t ht
  have hmem : t∈range a := by rw [hRange]; exact ⟨ht.1.le,ht.2⟩
  obtain ⟨x,rfl⟩ := hmem
  funext i
  change (F^[m+n-min n i]) (liftProjection (a x,p.2)) =
    (F^[n-i]) (liftProjection (liftGraphPoint p g (b (a x))))
  rw [hba,show m+n-min n i=(n-i)+m by omega,iterate_add_apply,hStart]

theorem prefixGraphRecordLaw_shift (F : State→State) (hF : Continuous F) (p : LiftState)
    {r ρ : ℝ} (g : LocalLiftGraphSpace p r ρ) (baseLaw : ProbabilityMeasure (LocalGraphBase r)) (n : ℕ) :
    (prefixGraphRecordLaw F hF p g baseLaw n).map (appendPresent_continuous hF).measurable.aemeasurable =
      prefixGraphRecordLaw F hF p g baseLaw (n+1) := by
  apply Subtype.ext
  change ((baseLaw : Measure (LocalGraphBase r)).map (fun x => prefixGraphObservation F p n (g,x))).map
      (appendPresent F) = (baseLaw : Measure (LocalGraphBase r)).map (fun x => prefixGraphObservation F p (n+1) (g,x))
  have hobs : Measurable (fun x : LocalGraphBase r => prefixGraphObservation F p n (g,x)) :=
    ((prefixGraphObservation_continuous F hF p (r:=r) (ρ:=ρ) n).comp
      (continuous_const.prodMk continuous_id : Continuous (fun x : LocalGraphBase r => (g,x)))).measurable
  rw [Measure.map_map (appendPresent_continuous hF).measurable hobs]
  congr 1
  exact funext fun x => pastRecord_append F (liftProjection (liftGraphPoint p g x)) n

/-- One weak limit of the actual input probabilities accounts for every
fixed observation window on the limiting local unstable graph. -/
theorem prefix_graph_records_tendsto {L : LiftState→LiftState} {F : State→State}
    (hL : Continuous L) (hF : Continuous F) (hLift : Semiconj liftProjection L F)
    {p : LiftState} {r ρ : ℝ} (hr : 0≤r) {g : LocalLiftGraphSpace p r ρ}
    (W : ℕ→SeedInterval) (a : ℕ→C(LocalGraphBase r,ℝ))
    (gLocal : ℕ→LocalLiftGraphSpace p r ρ) (deck : ℕ→ℤ)
    {φ : ℕ→ℕ} (hφ : Tendsto φ atTop atTop)
    (hConv : Tendsto gLocal atTop (𝓝 g))
    (hRange : ∀ m, range (a m)=Icc (W m).left (W m).right)
    (hExact : ∀ m x, (L^[m]) (a m x,p.2)=liftGraphPoint p (gLocal m) x+deckTranslation (deck m) 0)
    {baseLaw : ProbabilityMeasure (LocalGraphBase r)}
    (hLaw : Tendsto (fun i => prefixInputLaw hL p r hr (W (φ i)) (φ i) (deck (φ i))) atTop (𝓝 baseLaw)) :
    ∀ n, Tendsto (fun i => (physicalSeedRecordLaw F hF p (W (φ i)) (φ i+n)).map
      (clipPrefixHistory_continuous n).measurable.aemeasurable)
      atTop (𝓝 (prefixGraphRecordLaw F hF p g baseLaw n)) := by
  intro n
  have h := weak_map_varying_parameter (prefixGraphObservation F p (r:=r) (ρ:=ρ) n)
    (prefixGraphObservation_continuous F hF p n) (hConv.comp hφ) hLaw
  exact h.congr fun i =>
    (prefix_graph_record_exact hL hF hLift hr (W (φ i)) (φ i) n (deck (φ i)) (gLocal (φ i))
      (a (φ i)) (hRange _) (hExact _)).symm

def HasWeakUnstableSeedRecords (L : LiftState→LiftState) (F : State→State)
    (hL : Continuous L) (hF : Continuous F) (p : LiftState) (j : ℤ) : Prop :=
    ∃ (r ρ : ℝ) (hr : 0<r) (_ : 0<ρ) (g : LocalLiftGraphSpace p r ρ)
      (W : ℕ→SeedInterval) (a : ℕ→C(LocalGraphBase r,ℝ))
      (gLocal : ℕ→LocalLiftGraphSpace p r ρ) (deck : ℕ→ℤ)
      (φ : ℕ→ℕ) (baseLaw : ProbabilityMeasure (LocalGraphBase r)),
      StrictMono φ ∧ (∀ n, p.1∈Ioo (W n).left (W n).right) ∧
      Tendsto gLocal atTop (𝓝 g) ∧
      (∀ m, range (a m)=Icc (W m).left (W m).right) ∧
      (∀ m x, (L^[m]) (a m x,p.2)=liftGraphPoint p (gLocal m) x+deckTranslation (deck m) 0) ∧
      (∀ m, ((L^[m]) ((W m).right,p.2)).1-((L^[m]) ((W m).left,p.2)).1=2*r) ∧
      Tendsto (fun i => prefixInputLaw hL p r hr.le (W (φ i)) (φ i) (deck (φ i))) atTop (𝓝 baseLaw) ∧
      LocalSaddleTransformFor L p j g ∧
      (∀ x : LocalGraphBase r, x.val=0 → liftGraphPoint p g x=p) ∧
      (∀ x : LocalGraphBase r, ∃ b : ℕ→LocalGraphBase r, b 0=x ∧
        (∀ n, L (liftGraphPoint p g (b (n+1)))=liftGraphPoint p g (b n)+deckTranslation j 0) ∧
        Tendsto (fun n => liftGraphPoint p g (b n)) atTop (𝓝 p)) ∧
      ∀ n, Tendsto (fun i => (physicalSeedRecordLaw F hF p (W (φ i)) (φ i+n)).map
        (clipPrefixHistory_continuous n).measurable.aemeasurable)
        atTop (𝓝 (prefixGraphRecordLaw F hF p g baseLaw n))

/-- On the actual limiting unstable graph, the normalized shrinking
seeds furnish one input probability for all future observation windows. -/
theorem HasShrinkingUnstableSeedPrefixes.exists_future_record_limit
    {L : LiftState→LiftState} {F : State→State} {p : LiftState} {j M : ℤ}
    (h : HasShrinkingUnstableSeedPrefixes L F p j M)
    (hL : Continuous L) (hF : Continuous F) (hLift : Semiconj liftProjection L F) :
    HasWeakUnstableSeedRecords L F hL hF p j := by
  obtain ⟨r,ρ,hr,hρ,g,hTransform,hAnch,hBack,W,a,gLocal,deck,_,hConv,_,hExact,hW,_⟩ := h
  let ν (m : ℕ) := prefixInputLaw hL p r hr.le (W m) m (deck m)
  obtain ⟨baseLaw,φ,hφ,hLim⟩ := CompactSpace.tendsto_subseq ν
  have hRange (m : ℕ) : range (a m)=Icc (W m).left (W m).right := (hW m).2.2.2
  have hWidth (m : ℕ) : ((L^[m]) ((W m).right,p.2)).1-((L^[m]) ((W m).left,p.2)).1=2*r := by
    have hor : -r≤r := by linarith only [hr]
    let l : LocalGraphBase r := ⟨-r,le_rfl,hor⟩
    let u : LocalGraphBase r := ⟨r,hor,le_rfl⟩
    have hMono := (hW m).2.2.1.monotone
    have hMem (x : LocalGraphBase r) : a m x∈Icc (W m).left (W m).right := by
      rw [←hRange m]
      exact mem_range_self x
    have hOrd := (W m).proper.le
    have hl : a m l=(W m).left := by
      have he : (W m).left∈range (a m) := by rw [hRange]; exact ⟨le_rfl,hOrd⟩
      obtain ⟨x,hx⟩ := he
      exact le_antisymm ((hMono (show l≤x from x.property.1)).trans_eq hx) (hMem l).1
    have hu : a m u=(W m).right := by
      have he : (W m).right∈range (a m) := by rw [hRange]; exact ⟨hOrd,le_rfl⟩
      obtain ⟨x,hx⟩ := he
      exact le_antisymm (hMem u).2 (hx.symm.trans_le (hMono (show x≤u from x.property.2)))
    rw [←hl,←hu,hExact,hExact]
    simp only [liftGraphPoint,deckTranslation,Prod.fst_add,l,u]
    ring
  exact ⟨r,ρ,hr,hρ,g,W,a,gLocal,deck,φ,baseLaw,hφ,fun n => (hW n).1,
    hConv,hRange,hExact,hWidth,hLim,hTransform,hAnch,hBack,
    prefix_graph_records_tendsto hL hF hLift hr.le W a gLocal deck hφ.tendsto_atTop
      hConv hRange hExact hLim⟩

/-- Observing a compact source by a continuous injection loses no
information about weak convergence of its probability measures. -/
theorem compact_probability_map_isClosedEmbedding {U V : Type*}
    [MetricSpace U] [CompactSpace U] [MeasurableSpace U] [BorelSpace U]
    [TopologicalSpace V] [T2Space V] [MeasurableSpace V] [BorelSpace V]
    [T2Space (ProbabilityMeasure V)]
    {f : U→V} (hf : Continuous f) (hInj : Injective f) :
    Topology.IsClosedEmbedding (fun μ : ProbabilityMeasure U => μ.map hf.measurable.aemeasurable) := by
  have hF := (hf.isClosedEmbedding hInj).measurableEmbedding
  apply (ProbabilityMeasure.continuous_map hf).isClosedEmbedding
  intro μ ν h
  exact Subtype.ext (hF.map_injective (congrArg ProbabilityMeasure.toMeasure h))

#print axioms compact_probability_map_isClosedEmbedding
#print axioms prefix_graph_record_exact
#print axioms prefixGraphRecordLaw_shift
#print axioms prefix_graph_records_tendsto
#print axioms HasShrinkingUnstableSeedPrefixes.exists_future_record_limit

end
end BasinCrisis
