import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveGraphExponent
import NT.DynamicalSystems.AutonomousAttractor.MinimalParameterBorel
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveSelection

namespace AutonomousStrange.BaseProjective

open Filter Function Set MeasureTheory
open scoped Topology ENNReal
noncomputable section

/-- Equation (2.4) in the cited QPF paper uses an integrated logarithmic
fiber derivative on a measurable invariant graph. Non-continuity,
uniqueness and attraction of the graph are not needed for the bridge. -/
def NegativeFiberGraphInput (p : Parameter) : Prop :=
  ∃ u : UnitAddCircle→UnitAddCircle, Measurable u ∧
    (∀ᵐ θ ∂(volume : Measure UnitAddCircle),
      u (θ+(p.1:UnitAddCircle))=(baseReturn p (θ,u θ)).2) ∧
    (∫ θ : UnitAddCircle, graphFiberLog p u θ)<0

/-- The slice assertion needed from the cited parameter-exclusion theorem
for its equation (1.1). The conclusion uses that equation, rather than
an identification with any alternative printed matrix convention. -/
def TwistSliceInput (σ A : ℝ) : Prop :=
  ∀ α∈BaseDiophantine.realGood σ, ∀ a : Pos, A<a.1 →
    ∃ U : Set UnitAddCircle, MeasurableSet U ∧ 0<volume U ∧
      ∀ τ : ℝ, (τ:UnitAddCircle)∈U →
        ForwardMinimal (baseReturn (α,a,τ) : Torus→Torus) ∧ NegativeFiberGraphInput (α,a,τ)

def admissibleProjectiveParameters (σ : ℝ) : Set Parameter :=
  {p | p.1∈BaseDiophantine.realGood σ ∧ ForwardMinimal (baseReturn p : Torus→Torus) ∧
    0<averagedPlaneExponent p}

theorem admissibleProjectiveParameters_measurable (σ : ℝ) :
    MeasurableSet (admissibleProjectiveParameters σ) := by
  have hM : MeasurableSet {p : Parameter | ForwardMinimal (baseReturn p : Torus→Torus)} :=
    measurableSet_parameters_forwardMinimal (fun p : Parameter => (baseReturn p : Torus→Torus))
      runForward_continuous
  exact ((BaseDiophantine.realGood_measurable σ).preimage measurable_fst).inter
    (hM.inter measurableSet_positivePlaneExponent)

abbrev RealParameter := ℝ×ℝ×ℝ

/-- A globally continuous parameterization into the positive anisotropy
domain. In the selected region a>1 this is the literal identity. -/
def realParameter (z : RealParameter) : Parameter :=
  (z.1,⟨max 1 z.2.1,(by norm_num : (0:ℝ)<1).trans_le (le_max_left _ _)⟩,z.2.2)

theorem continuous_realParameter : Continuous realParameter :=
  continuous_fst.prodMk (((continuous_const.max continuous_snd.fst).subtype_mk _).prodMk
    continuous_snd.snd)

theorem realParameter_eq (α a τ : ℝ) (ha : 1≤a) :
    realParameter (α,a,τ)=(α,⟨a,(by norm_num : (0:ℝ)<1).trans_le ha⟩,τ) := by
  unfold realParameter
  congr 1
  exact Prod.ext (Subtype.ext (max_eq_right ha)) rfl

def realParameterBox (σ A : ℝ) : Set RealParameter :=
  BaseDiophantine.realGood σ ×ˢ (Ioo A (A+1) ×ˢ Ioo 0 1)

def admissibleRealParameters (σ A : ℝ) : Set RealParameter :=
  realParameterBox σ A ∩ realParameter ⁻¹' admissibleProjectiveParameters σ

theorem realParameterBox_measurable (σ A : ℝ) :
    MeasurableSet (realParameterBox σ A) :=
  (BaseDiophantine.realGood_measurable σ).prod (measurableSet_Ioo.prod measurableSet_Ioo)

theorem admissibleRealParameters_measurable (σ A : ℝ) :
    MeasurableSet (admissibleRealParameters σ A) :=
  (realParameterBox_measurable σ A).inter
    ((admissibleProjectiveParameters_measurable σ).preimage continuous_realParameter.measurable)

/-- The Haar-positive twist slices of the exact sourced statement give
strictly positive three-dimensional Lebesgue measure. We apply Fubini
to the Borel set of minimal parameters with positive scalar exponent,
without assuming a measurable family of graphs or of selected slices. -/
theorem admissibleRealParameters_positive_of_twist_slice {σ A : ℝ}
    (hσ : 0<σ) (hA : 1<A) (hα : 0<volume (BaseDiophantine.realGood σ))
    (hSlice : TwistSliceInput σ A) :
    0<volume (admissibleRealParameters σ A) := by
  let μ : Measure ℝ := volume
  let S := admissibleRealParameters σ A
  have hS := admissibleRealParameters_measurable σ A
  by_contra! hzero
  have hZ : μ.prod (μ.prod μ) S=0 := nonpos_iff_eq_zero.mp hzero
  have hOuter := (Measure.measure_prod_null hS).1 hZ
  have haFreq : ∃ᶠ α in ae μ, α∈BaseDiophantine.realGood σ :=
    frequently_ae_iff.2 hα.ne'
  obtain ⟨α,hαIn,hαZero⟩ := (haFreq.and_eventually hOuter).exists
  let R : Set (ℝ×ℝ) := Prod.mk α ⁻¹' S
  have hR : MeasurableSet R := measurable_prodMk_left hS
  have hR0 : μ.prod μ R=0 := hαZero
  have hInner := (Measure.measure_prod_null hR).1 hR0
  have hbFreq : ∃ᶠ b in ae μ, b∈Ioo A (A+1) := by
    apply frequently_ae_iff.2
    change volume (Ioo A (A+1))≠0
    rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
  obtain ⟨b,hb,hbZ⟩ := (hbFreq.and_eventually hInner).exists
  let a : Pos := ⟨b,(by norm_num : (0:ℝ)<1).trans (hA.trans hb.1)⟩
  obtain ⟨U,hU,hUpos,hConclusion⟩ := hSlice α hαIn a hb.1
  let V := Ioo (0:ℝ) 1 ∩ (fun τ : ℝ => (τ:UnitAddCircle)) ⁻¹' U
  let T : Set ℝ := Prod.mk b ⁻¹' R
  have hV : μ V=volume U := by
    have hP := UnitAddCircle.measurePreserving_mk (0:ℝ)
    have he := hP.measure_preimage hU.nullMeasurableSet
    rw [zero_add,← Measure.restrict_congr_set (Ioo_ae_eq_Ioc (μ := μ))] at he
    rw [Measure.restrict_apply (hP.measurable hU),inter_comm] at he
    exact he
  have hSub : V⊆T := by
    rintro τ ⟨hτ,hτU⟩
    obtain ⟨hMin,u,hum,huCov,huNeg⟩ := hConclusion τ hτU
    have hIrr : Irrational α := BaseDiophantine.irrational_of_mem_good hσ hαIn.2
    have hPos := averagedPlaneExponent_pos_of_negative_graph_integral (α,a,τ) u hIrr hum huCov huNeg
    change (α,b,τ)∈S
    refine ⟨⟨hαIn,hb,hτ⟩,?_⟩
    change realParameter (α,b,τ)∈admissibleProjectiveParameters σ
    rw [realParameter_eq α b τ (hA.le.trans hb.1.le)]
    exact ⟨hαIn,hMin,hPos⟩
  have h0 : μ T=0 := hbZ
  have hV0 := measure_mono_null hSub h0
  rw [hV] at hV0
  exact hUpos.ne' hV0

/-- A literal slice theorem at a sufficiently large stretch threshold
gives a positive-volume Borel set in the original parameters. -/
theorem positive_parameter_region_of_twist_input
    (hTwist : ∀ σ : ℝ, 0<σ → ∃ A : ℝ, 1<A ∧ TwistSliceInput σ A) :
    ∃ σ A : ℝ, 0<σ ∧ 1<A ∧
      MeasurableSet (admissibleRealParameters σ A) ∧ 0<volume (admissibleRealParameters σ A) := by
  obtain ⟨σ,hσ,_,hPos,_⟩ := BaseDiophantine.exists_large_good_real
  obtain ⟨A,hA,h⟩ := hTwist σ hσ
  exact ⟨σ,A,hσ,hA,admissibleRealParameters_measurable σ A,
    admissibleRealParameters_positive_of_twist_slice hσ hA ((by norm_num : (0:ℝ≥0∞)<1/2).trans hPos) h⟩

#print axioms admissibleRealParameters_positive_of_twist_slice
#print axioms positive_parameter_region_of_twist_input

end
end AutonomousStrange.BaseProjective
