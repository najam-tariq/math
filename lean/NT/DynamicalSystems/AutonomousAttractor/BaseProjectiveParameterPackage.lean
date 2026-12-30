import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveParameterFubini
import NT.DynamicalSystems.AutonomousAttractor.BaseProjectiveSplitFromNorms

namespace AutonomousStrange.BaseProjective

open Filter Function Set MeasureTheory
open scoped Topology ENNReal
noncomputable section

theorem realParameterBox_measure_ne_top (σ A : ℝ) :
    (volume : Measure RealParameter) (realParameterBox σ A)≠∞ := by
  let μ : Measure ℝ := volume
  change μ.prod (μ.prod μ) (realParameterBox σ A)≠∞
  rw [realParameterBox,Measure.prod_prod,Measure.prod_prod]
  have ha : μ (BaseDiophantine.realGood σ)≠∞ := by
    have h := measure_mono (μ := μ)
      (inter_subset_left : BaseDiophantine.realGood σ⊆Ioo 0 1)
    exact ne_of_lt (h.trans_lt (by rw [Real.volume_Ioo]; exact ENNReal.ofReal_lt_top))
  refine ENNReal.mul_ne_top ha (ENNReal.mul_ne_top ?_ ?_)
  · rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top
  · rw [Real.volume_Ioo]; exact ENNReal.ofReal_ne_top

/-- The finite measure used for choosing a single forcing and clock is
the pushforward of Lebesgue restricted to the exact real parameter box. -/
def projectiveBoxMeasure (σ A : ℝ) : Measure Parameter :=
  Measure.map realParameter ((volume : Measure RealParameter).restrict (realParameterBox σ A))

theorem projectiveBoxMeasure_apply (σ A : ℝ) {S : Set Parameter} (hS : MeasurableSet S) :
    projectiveBoxMeasure σ A S =
      (volume : Measure RealParameter) (realParameterBox σ A ∩ realParameter ⁻¹' S) := by
  unfold projectiveBoxMeasure
  rw [Measure.map_apply continuous_realParameter.measurable hS,
    Measure.restrict_apply (continuous_realParameter.measurable hS),inter_comm]

/-- The Borel real parameter region contains a positive-volume subset on
which the choice of smooth scalar response and extra rotation is fixed. -/
theorem fixed_response_clock_positive_real_region_of_twist_input (initial : ℕ)
    (hTwist : ∀ σ : ℝ, 0<σ → ∃ A : ℝ, 1<A ∧ TwistSliceInput σ A) :
    ∃ (i : SmoothResponseChoice) (d : ClockDenominators), d.q 0=initial+2 ∧ Irrational d.beta ∧
      ∃ σ A : ℝ, 0<σ ∧ 1<A ∧ ∃ R : Set RealParameter,
        R⊆admissibleRealParameters σ A ∧ MeasurableSet R ∧ 0<volume R ∧
        ∀ z∈R, let p := realParameter z
          (∀ x, ¬ LipschitzNear
            (responseGraph (baseReturn p) (responseChoiceRho i) (responseChoiceOn i Prod.fst Prod.snd)) x) ∧
          (∀ z, DenseRange (fun n : ℕ =>
            (ClockMinimalSet.turn (baseReturn p) (d.beta:UnitAddCircle))^[n] z)) ∧
          DenseRange (fun k : ℤ => k • ((d.beta:UnitAddCircle),(p.1:UnitAddCircle))) := by
  obtain ⟨σ,A,hσ,hA,_,hPos⟩ := positive_parameter_region_of_twist_input hTwist
  let μ := projectiveBoxMeasure σ A
  letI : IsFiniteMeasure ((volume : Measure RealParameter).restrict (realParameterBox σ A)) :=
    isFiniteMeasure_restrict.2 (realParameterBox_measure_ne_top σ A)
  letI : IsFiniteMeasure μ := Measure.isFiniteMeasure_map _ _
  let S := admissibleProjectiveParameters σ
  have hS : MeasurableSet S := admissibleProjectiveParameters_measurable σ
  have hSpos : 0<μ S := by
    rw [show μ S=volume (admissibleRealParameters σ A) from projectiveBoxMeasure_apply σ A hS]
    exact hPos
  have hAlpha (p : Parameter) (hp : p∈S) : Irrational p.1 :=
    BaseDiophantine.irrational_of_mem_good hσ hp.1.2
  have hMin (p : Parameter) (hp : p∈S) : ForwardMinimal (baseReturn p : Torus→Torus) := hp.2.1
  have hSplit (p : Parameter) (hp : p∈S) : ∃ θ u s Lu Ls, wedge u s≠0 ∧ 0<Lu ∧ Ls<0 ∧
      growthLimit p θ u Lu ∧ growthLimit p θ s Ls := by
    letI : IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩
    obtain ⟨hF,hB⟩ := operator_norm_exponents_ae_averaged p (hAlpha p hp)
    have hL : 0<averagedPlaneExponent p := hp.2.2
    obtain ⟨θ,u,s,hW,hu,hs,_,_⟩ := (two_sided_vector_decay_ae_of_operator_limits p hL hL hF hB).exists
    exact ⟨θ,u,s,averagedPlaneExponent p,-averagedPlaneExponent p,hW,hL,neg_lt_zero.mpr hL,hu,hs⟩
  obtain ⟨i,d,hInit,hBeta,T,hTS,hT,hTpos,hData⟩ :=
    select_projective_response_and_clock μ initial hS hSpos hAlpha hMin hSplit
  let R := realParameterBox σ A ∩ realParameter ⁻¹' T
  have hR : MeasurableSet R := (realParameterBox_measurable σ A).inter
    (hT.preimage continuous_realParameter.measurable)
  have hRpos : 0<volume R := by
    rwa [show μ T=volume R from projectiveBoxMeasure_apply σ A hT] at hTpos
  refine ⟨i,d,hInit,hBeta,σ,A,hσ,hA,R,?_,hR,hRpos,?_⟩
  · exact fun _ hz => ⟨hz.1,hTS hz.2⟩
  · exact fun z hz => hData (realParameter z) hz.2

#print axioms fixed_response_clock_positive_real_region_of_twist_input

end
end AutonomousStrange.BaseProjective
