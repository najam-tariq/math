import NT.MetricGeometry.SparseBranches.LocalBoxMeasures
import NT.MetricGeometry.SparseBranches.AveragedFiberGradient

open Set MeasureTheory Filter
open scoped ENNReal BigOperators
namespace SparseBranching
noncomputable section

/-- The gradient in the base interval [a,d] on a fixed sheet; the
extension off the physical unit interval is zero. -/
def gradientSlab (g : TowerLimit→ℝ≥0∞) (a d : ℝ) (b : BitStream) : ℝ≥0∞ :=
  ∫⁻ t in Icc a d, clampedGradient g b t

lemma gradientSlab_measurable {g : TowerLimit→ℝ≥0∞} (hg : Measurable g) (a d : ℝ) :
    Measurable (gradientSlab g a d) := by
  have hfm : Measurable (fun z : BitStream×ℝ => clampedGradient g z.1 z.2) :=
    (clampedGradient_joint_measurable hg).comp measurable_swap
  exact hfm.lintegral_prod_right' (ν:=(volume : Measure ℝ).restrict (Icc a d))

lemma gradientSlab_intervalLaw {g : TowerLimit→ℝ≥0∞} (hg : Measurable g) (a d : ℝ)
    (b : BitStream) :
    gradientSlab g a d b =
      ∫⁻ x : RealPosition, (Icc a d).indicator (g ∘ horizontalCurve b) x.val ∂intervalLaw := by
  let f : ℝ → ℝ≥0∞ := (Icc a d).indicator (g ∘ horizontalCurve b)
  have hf : Measurable f := (hg.comp (horizontalCurve_continuous b).measurable).indicator
    measurableSet_Icc
  have he : (∫⁻ x : RealPosition, f x.val ∂intervalLaw) =
      ∫⁻ t in Icc (0:ℝ) 1, f t := by
    rw [← intervalLaw_map_val,lintegral_map hf intervalVal_embedding.measurable]
  change gradientSlab g a d b=∫⁻ x : RealPosition, f x.val ∂intervalLaw
  rw [he]
  unfold gradientSlab clampedGradient
  rw [← lintegral_indicator measurableSet_Icc,← lintegral_indicator measurableSet_Icc]
  apply lintegral_congr
  intro t
  by_cases ht : t∈Icc a d <;> by_cases hu : t∈Icc (0:ℝ) 1 <;>
    simp [f,ht,hu]

/-- Any admissible mixed prefix has a localized gradient bound
against the original ball measure and the inverse sheet weight. -/
theorem gradientSlab_prefix_le_ball {g : TowerLimit→ℝ≥0∞} (hg : Measurable g)
    {n R : ℕ} {x : RealPosition} {b c : BitStream} (hc : LocalStream n x R b c)
    {a d ρ : ℝ}
    (hgeo : ∀ t : RealPosition, t.val∈Icc a d →
      ∀ z : BitStream, LocalStream n x R b z →
        horizontalSheet z t ∈ Metric.ball (horizontalSheet b x) ρ) :
    (∫⁻ z, gradientSlab g a d z ∂prefixLaw n.sqrt c)≤
      (prefixWeight n.sqrt)⁻¹*∫⁻ q in Metric.ball (horizontalSheet b x) ρ, g q ∂limitLaw := by
  let B := Metric.ball (horizontalSheet b x) ρ
  let H := B.indicator g
  have hH : Measurable H := hg.indicator Metric.isOpen_ball.measurableSet
  have hAE : ∀ᵐ z ∂prefixLaw n.sqrt c, LocalStream n x R b z := by
    filter_upwards [prefixLaw_ae_prefix n.sqrt c] with z hz
    intro j hj
    exact ((mem_prefixCylinder n.sqrt c z).mp hz j.val j.isLt).trans (hc j hj)
  have h1 : (∫⁻ z, gradientSlab g a d z ∂prefixLaw n.sqrt c)≤
      ∫⁻ z, ∫⁻ t : RealPosition, H (streamPoint (t,z)) ∂intervalLaw ∂prefixLaw n.sqrt c := by
    apply lintegral_mono_ae
    filter_upwards [hAE] with z hz
    rw [gradientSlab_intervalLaw hg]
    apply lintegral_mono
    intro t
    change (Icc a d).indicator (g ∘ horizontalCurve z) t.val ≤ H (streamPoint (t,z))
    by_cases ht : t.val∈Icc a d
    · rw [indicator_of_mem ht]
      change g (horizontalCurve z t.val)≤B.indicator g (streamPoint (t,z))
      rw [horizontalCurve_at]
      have hwo : streamPoint (t,z)∈B := hgeo t ht z hz
      exact (indicator_of_mem hwo _).ge
    · rw [indicator_of_notMem ht]
      exact bot_le
  refine h1.trans ((lintegral_mono' (prefixLaw_le n.sqrt c) (fun _ => le_rfl)).trans_eq ?_)
  rw [lintegral_smul_measure,smul_eq_mul]
  have hp : AEMeasurable (Function.uncurry (fun z t => H (streamPoint (t,z))))
      (streamLaw.prod intervalLaw) :=
    ((hH.comp streamPoint_continuous.measurable).comp measurable_swap).aemeasurable
  rw [lintegral_lintegral_symm hp,← lintegral_map hH streamPoint_continuous.measurable]
  change (prefixWeight n.sqrt)⁻¹*(∫⁻ q, H q ∂limitLaw)=_
  rw [lintegral_indicator Metric.isOpen_ball.measurableSet]

/-- Convert a relative base window to the corresponding real interval. -/
theorem intervalLaw_restrict_window (x : RealPosition) (r : ℝ) :
    (intervalLaw.restrict (Metric.closedBall x r)).map (Subtype.val : RealPosition→ℝ) =
      (volume : Measure ℝ).restrict (Icc (x.val-r) (x.val+r) ∩ Icc 0 1) := by
  have he : (Subtype.val : RealPosition→ℝ) ⁻¹' Icc (x.val-r) (x.val+r) =
      Metric.closedBall x r := by
    ext y
    change (x.val-r≤y.val ∧ y.val≤x.val+r) ↔ |y.val-x.val|≤r
    rw [abs_le]
    constructor <;> rintro ⟨ha,hb⟩ <;> exact ⟨by linarith only [ha],by linarith only [hb]⟩
  rw [← he,← Measure.restrict_map intervalVal_embedding.measurable measurableSet_Icc,
    intervalLaw_map_val,Measure.restrict_restrict measurableSet_Icc]

#print axioms gradientSlab_prefix_le_ball
#print axioms intervalLaw_restrict_window

end
end SparseBranching
