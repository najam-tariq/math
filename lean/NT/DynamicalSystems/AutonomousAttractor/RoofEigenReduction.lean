import NT.DynamicalSystems.AutonomousAttractor.RoofSection

namespace AutonomousStrange

open MeasureTheory Set Filter Function
open scoped Topology ENNReal
noncomputable section

variable {X : Type*} [MeasurableSpace X]

def roofStrip (R : X→ℝ) : Set (X×ℝ) := {p | InRoof R p}

theorem measurableSet_roofStrip {R : X→ℝ} (hR : Measurable R) :
    MeasurableSet (roofStrip R) :=
  (measurableSet_le measurable_const measurable_snd).inter
    (measurableSet_lt measurable_snd (hR.comp measurable_fst))

/-- The local orbit formulas of a roof flow in fundamental-strip
coordinates. The first two pieces of the flow suffice for the eigenfunction
reduction; no special value of an eigenfunction at height zero is used. -/
structure LocalRoofFlow (T : X→X) (R : X→ℝ) where
  move : ℝ → X×ℝ → X×ℝ
  jointly_measurable : Measurable (Function.uncurry move)
  within : ∀ p u, InRoof R p → InRoof R (p.1,u) →
    move (u-p.2) p = (p.1,u)
  across : ∀ p u, InRoof R p → InRoof R (T p.1,u) →
    move (R p.1-p.2+u) p = (T p.1,u)

/-- Passing from per-time eigenfunction identities to height coordinates
requires Fubini and translation invariance. It is not legitimate to evaluate
a per-time almost-everywhere identity directly at variable return times. -/
theorem RoofEigenRelations.of_localRoofFlow {μ : Measure X} [SFinite μ] {T : X→X}
    {R : X→ℝ} (hR : Measurable R) (F : LocalRoofFlow T R)
    {freq : ℝ} {f : X×ℝ→ℂ} (hf : Measurable f)
    (h : ∀ t : ℝ, ∀ᵐ p ∂(μ.prod volume).restrict (roofStrip R),
      f (F.move t p)=clockCharacter (freq*t)*f p) :
    RoofEigenRelations μ T R freq f := by
  let P (z : ℝ×(X×ℝ)) : Prop :=
    InRoof R z.2 → f (F.move z.1 z.2)=clockCharacter (freq*z.1)*f z.2
  have hchar : Continuous clockCharacter := by unfold clockCharacter; fun_prop
  have hEq : MeasurableSet {z : ℝ×(X×ℝ) |
      f (F.move z.1 z.2)=clockCharacter (freq*z.1)*f z.2} :=
    measurableSet_eq_fun (hf.comp F.jointly_measurable)
      ((hchar.measurable.comp (measurable_const.mul measurable_fst)).mul
        (hf.comp measurable_snd))
  have hP : MeasurableSet {z | P z} := by
    have hSet : {z | P z} = (Prod.snd ⁻¹' roofStrip R)ᶜ ∪
        {z | f (F.move z.1 z.2)=clockCharacter (freq*z.1)*f z.2} := by
      ext z
      simp only [P,roofStrip,mem_setOf_eq,mem_union,mem_compl_iff,mem_preimage]
      exact imp_iff_not_or
    rw [hSet]
    exact ((measurableSet_roofStrip hR).preimage measurable_snd).compl.union hEq
  have hJoint : ∀ᵐ z ∂volume.prod (μ.prod volume), P z :=
    (Measure.ae_prod_iff_ae_ae hP).mpr <| Eventually.of_forall fun t =>
      (ae_restrict_iff' (measurableSet_roofStrip hR)).mp (h t)
  have hSwap := (Measure.measurePreserving_swap (μ := μ.prod volume)
    (ν := (volume : Measure ℝ))).quasiMeasurePreserving.ae hJoint
  have hPoint : ∀ᵐ p ∂(μ.prod volume), ∀ᵐ t ∂(volume : Measure ℝ), P (t,p) :=
    Measure.ae_ae_of_ae_prod hSwap
  constructor
  · filter_upwards [hPoint] with p hp
    have hs := (measurePreserving_add_right (volume : Measure ℝ) (-p.2)).quasiMeasurePreserving.ae hp
    filter_upwards [hs] with u hu hpR huR
    have h' := hu hpR
    change f (F.move (u+ -p.2) p) = clockCharacter (freq*(u+ -p.2))*f p at h'
    rw [← sub_eq_add_neg,F.within p u hpR huR] at h'
    exact h'
  · filter_upwards [hPoint] with p hp
    have hs := (measurePreserving_add_right (volume : Measure ℝ)
      (R p.1-p.2)).quasiMeasurePreserving.ae hp
    filter_upwards [hs] with u hu hpR huR
    have h' := hu hpR
    change f (F.move (u+(R p.1-p.2)) p) = clockCharacter (freq*(u+(R p.1-p.2)))*f p at h'
    rw [add_comm u,F.across p u hpR huR] at h'
    exact h'

theorem RoofEigenRelations.indicator {μ : Measure X} {T : X→X} {R : X→ℝ} {freq : ℝ}
    {f : X×ℝ→ℂ} (h : RoofEigenRelations μ T R freq f) :
    RoofEigenRelations μ T R freq ((roofStrip R).indicator f) := by
  constructor
  · filter_upwards [h.within] with p hp
    filter_upwards [hp] with u hu hpR huR
    simpa only [indicator_of_mem (show p ∈ roofStrip R from hpR),
      indicator_of_mem (show (p.1,u) ∈ roofStrip R from huR)] using hu hpR huR
  · filter_upwards [h.across] with p hp
    filter_upwards [hp] with u hu hpR huR
    simpa only [indicator_of_mem (show p ∈ roofStrip R from hpR),
      indicator_of_mem (show (T p.1,u) ∈ roofStrip R from huR)] using hu hpR huR

/-- At frequency zero the same reduction takes invariant roof functions to
invariant section functions. An ergodic base then leaves only constants. -/
theorem LocalRoofFlow.invariant_ae_const {μ : Measure X} [IsFiniteMeasure μ] {T : X→X}
    {R : X→ℝ} (hRm : Measurable R) (F : LocalRoofFlow T R) (hT : Ergodic T μ)
    {b : ℝ} (hb : 0<b) (hR : ∀ x, b≤R x)
    (f : X×ℝ→ℂ) (hfmeas : Measurable f)
    (hf : MemLp f 2 ((μ.prod volume).restrict (roofStrip R)))
    (he : ∀ t : ℝ, ∀ᵐ p ∂(μ.prod volume).restrict (roofStrip R), f (F.move t p)=f p) :
    ∃ z : ℂ, f =ᵐ[(μ.prod volume).restrict (roofStrip R)] fun _ => z := by
  let f₀ := (roofStrip R).indicator f
  have hfp : MemLp f₀ 2 (μ.prod volume) :=
    (memLp_indicator_iff_restrict (measurableSet_roofStrip hRm)).mpr hf
  have hE : RoofEigenRelations μ T R 0 f := by
    apply RoofEigenRelations.of_localRoofFlow hRm F hfmeas
    intro t
    simpa [clockCharacter] using he t
  let w := sectionAverage b 0 f₀
  have hw : MemLp w 2 μ := sectionAverage_memLp hb hR hfp hE.indicator
  have hW : w ∘ T =ᵐ[μ] w := by
    simpa [w,Function.comp_def,clockCharacter] using
      sectionAverage_cocycle hb hR hT.toMeasurePreserving hE.indicator
  obtain ⟨z,hz⟩ := hT.ae_eq_const_of_ae_eq_comp_ae hw.aestronglyMeasurable hW
  have hF := sectionAverage_ae_representation hb hR hE.indicator
  have hZ := (Measure.quasiMeasurePreserving_fst
    (μ := μ) (ν := (volume : Measure ℝ))).ae hz
  refine ⟨z,(ae_restrict_iff' (measurableSet_roofStrip hRm)).mpr ?_⟩
  filter_upwards [hF,hZ] with p hp hzp hpR
  have hh := (hp hpR).symm.trans hzp
  simpa [phasedSection,clockCharacter,f₀,indicator_of_mem hpR] using hh

namespace ClockDenominators

def sectionRotation (d : ClockDenominators) (α : ℝ)
    (x : UnitAddCircle × UnitAddCircle) : UnitAddCircle × UnitAddCircle :=
  (x.1+(d.beta:UnitAddCircle),x.2+(α:UnitAddCircle))

abbrev sectionHaar : Measure (UnitAddCircle × UnitAddCircle) :=
  volume.prod volume

theorem sectionRotation_measurePreserving (d : ClockDenominators) (α : ℝ) :
    MeasurePreserving (d.sectionRotation α) sectionHaar sectionHaar :=
  (measurePreserving_add_right volume (d.beta:UnitAddCircle)).prod
    (measurePreserving_add_right volume (α:UnitAddCircle))

/-- Density of the integer orbit of the section translation implies its
ergodicity for product Haar measure. -/
theorem sectionRotation_ergodic_of_dense (d : ClockDenominators) (α : ℝ)
    (hDense : DenseRange (fun k : ℤ => k • ((d.beta:UnitAddCircle),(α:UnitAddCircle)))) :
    Ergodic (d.sectionRotation α) sectionHaar := by
  have h := (ergodic_add_left_iff_denseRange_zsmul
    (g := ((d.beta:UnitAddCircle),(α:UnitAddCircle))) sectionHaar).mpr hDense
  simpa only [sectionRotation, Prod.mk_add_mk, add_comm] using h

/-- The nonzero-frequency section obstruction excludes every square-integrable
roof eigenfunction, in the described model with within-roof and single-crossing
formulas. This does not assert existence of the manuscript's autonomous
realization or identify its physical measure with the strip measure. -/
theorem roof_eigenfunction_ae_zero (d : ClockDenominators) (hβ : Irrational d.beta)
    (α : ℝ) {c freq b : ℝ} (hc : c≠0) (hfreq : freq≠0) (hb : 0<b)
    (hR : ∀ φ, b≤circleRoof d.q c φ)
    (F : LocalRoofFlow (d.sectionRotation α) (fun p => circleRoof d.q c p.1))
    (f : (UnitAddCircle×UnitAddCircle)×ℝ→ℂ) (hfmeas : Measurable f)
    (hf : MemLp f 2 ((sectionHaar.prod volume).restrict (roofStrip (fun p => circleRoof d.q c p.1))))
    (he : ∀ t : ℝ, ∀ᵐ p ∂(sectionHaar.prod volume).restrict
        (roofStrip (fun p => circleRoof d.q c p.1)),
      f (F.move t p)=clockCharacter (freq*t)*f p) :
    f =ᵐ[(sectionHaar.prod volume).restrict (roofStrip (fun p => circleRoof d.q c p.1))]
      fun _ => 0 := by
  let R (p : UnitAddCircle×UnitAddCircle) := circleRoof d.q c p.1
  have hRm : Measurable R := (continuous_circleRoof d.strict c).measurable.comp measurable_fst
  let f₀ := (roofStrip R).indicator f
  have hfp : MemLp f₀ 2 (sectionHaar.prod volume) := (memLp_indicator_iff_restrict (measurableSet_roofStrip hRm)).mpr hf
  have hE₀ := (RoofEigenRelations.of_localRoofFlow hRm F hfmeas he).indicator
  let w := sectionAverage b freq f₀
  have hw : MemLp w 2 sectionHaar := sectionAverage_memLp (b:=b) hb (fun x : UnitAddCircle × UnitAddCircle => hR x.1) hfp hE₀
  have hEq := sectionAverage_cocycle hb (fun x : UnitAddCircle × UnitAddCircle => hR x.1)
    (d.sectionRotation_measurePreserving α) hE₀
  have hW0 : w =ᵐ[sectionHaar] fun _ => 0 := d.section_cocycle_ae_zero hβ α hc hfreq w hw hEq
  have hRep := sectionAverage_ae_representation hb (fun x : UnitAddCircle × UnitAddCircle => hR x.1) hE₀
  have hLiftZero := (Measure.quasiMeasurePreserving_fst
    (μ := sectionHaar) (ν := (volume : Measure ℝ))).ae hW0
  apply (ae_restrict_iff' (measurableSet_roofStrip hRm)).mpr
  filter_upwards [hRep,hLiftZero] with p hp hz hpR
  have hv := (hp hpR).symm.trans hz
  change clockCharacter (-freq*p.2)*f₀ p = 0 at hv
  have hne : clockCharacter (-freq*p.2) ≠ 0 := by
    intro hz
    have hn := clockCharacter_norm (-freq*p.2)
    rw [hz,norm_zero] at hn
    exact zero_ne_one hn
  have hf0 := (mul_eq_zero.mp hv).resolve_left hne
  exact (indicator_of_mem hpR _).symm.trans hf0

/-- In the represented local roof model, a square-integrable eigenfunction
is constant, and it is zero at every nonzero frequency. The hypotheses
include the dense base orbit and the per-time eigenfunction relation. -/
theorem roof_eigenfunctions_classified (d : ClockDenominators) (hβ : Irrational d.beta)
    (α : ℝ)
    (hDense : DenseRange (fun k : ℤ => k • ((d.beta:UnitAddCircle),(α:UnitAddCircle))))
    {c freq b : ℝ} (hc : c≠0) (hb : 0<b) (hR : ∀ φ, b≤circleRoof d.q c φ)
    (F : LocalRoofFlow (d.sectionRotation α) (fun p => circleRoof d.q c p.1))
    (f : (UnitAddCircle×UnitAddCircle)×ℝ→ℂ) (hfmeas : Measurable f)
    (hf : MemLp f 2 ((sectionHaar.prod volume).restrict (roofStrip (fun p => circleRoof d.q c p.1))))
    (he : ∀ t : ℝ, ∀ᵐ p ∂(sectionHaar.prod volume).restrict
        (roofStrip (fun p => circleRoof d.q c p.1)),
      f (F.move t p)=clockCharacter (freq*t)*f p) :
    ∃ z : ℂ, (f =ᵐ[(sectionHaar.prod volume).restrict (roofStrip (fun p => circleRoof d.q c p.1))]
      fun _ => z) ∧ (freq≠0 → z=0) := by
  by_cases hfreq : freq=0
  · subst freq
    have hRm : Measurable (fun p : UnitAddCircle×UnitAddCircle => circleRoof d.q c p.1) :=
      (continuous_circleRoof d.strict c).measurable.comp measurable_fst
    obtain ⟨z,hz⟩ := F.invariant_ae_const hRm (d.sectionRotation_ergodic_of_dense α hDense) hb
      (fun p : UnitAddCircle×UnitAddCircle => hR p.1) f hfmeas hf (by
        intro t
        simpa [clockCharacter] using he t)
    exact ⟨z,hz,by simp⟩
  · exact ⟨0,d.roof_eigenfunction_ae_zero hβ α hc hfreq hb hR F f hfmeas hf he,fun _ => rfl⟩

end ClockDenominators

#print axioms RoofEigenRelations.of_localRoofFlow
#print axioms LocalRoofFlow.invariant_ae_const
#print axioms ClockDenominators.sectionRotation_ergodic_of_dense
#print axioms ClockDenominators.roof_eigenfunction_ae_zero
#print axioms ClockDenominators.roof_eigenfunctions_classified

end
end AutonomousStrange
