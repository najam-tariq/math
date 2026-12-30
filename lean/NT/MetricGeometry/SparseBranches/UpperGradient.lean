import NT.MetricGeometry.SparseBranches.HorizontalTransport
import NT.MetricGeometry.SparseBranches.NormalizedBlowupMass
import Mathlib.Analysis.ConstantSpeed
import Mathlib.MeasureTheory.Integral.MeanInequalities

open Set Filter MeasureTheory
open scoped Topology ENNReal NNReal BigOperators
namespace SparseBranching
noncomputable section

/-- An ordinary upper gradient tested on every arc-length
parameterized curve. Speed is defined by metric variation. -/
def IsArcUpperGradient {X : Type*} [MetricSpace X] [MeasurableSpace X]
    (f : X → ℝ) (g : X → ℝ≥0∞) : Prop :=
  Measurable g ∧ ∀ (γ : ℝ → X) (a b : ℝ), a≤b → ContinuousOn γ (Icc a b) →
    HasConstantSpeedOnWith γ (Icc a b) 1 →
      edist (f (γ a)) (f (γ b))≤∫⁻ t in Icc a b, g (γ t)

def horizontalCurve (b : BitStream) (t : ℝ) : TowerLimit :=
  horizontalSheet b (projIcc 0 1 (by norm_num) t)

lemma horizontalCurve_at (b : BitStream) (x : RealPosition) :
    horizontalCurve b x.val=horizontalSheet b x := by
  unfold horizontalCurve
  rw [projIcc_of_mem _ x.property]

theorem horizontalCurve_continuous (b : BitStream) : Continuous (horizontalCurve b) :=
  (horizontalSheet_isometry b).continuous.comp continuous_projIcc

theorem horizontalCurve_dist (b : BitStream) {s t : ℝ}
    (hs : s∈Icc (0:ℝ) 1) (ht : t∈Icc (0:ℝ) 1) :
    dist (horizontalCurve b s) (horizontalCurve b t)=dist s t := by
  rw [horizontalCurve,horizontalCurve,(horizontalSheet_isometry b).dist_eq]
  simp only [projIcc_of_mem _ hs,projIcc_of_mem _ ht]
  rfl

lemma eVariationOn_eq_of_edist_eq {X Y : Type*} [PseudoEMetricSpace X] [PseudoEMetricSpace Y]
    (f : ℝ→X) (g : ℝ→Y) (s : Set ℝ)
    (h : ∀ x∈s, ∀ y∈s, edist (f x) (f y)=edist (g x) (g y)) :
    eVariationOn f s=eVariationOn g s := by
  unfold eVariationOn
  congr 1 with q
  exact Finset.sum_congr rfl fun i _ => h _ (q.2.property.2 _) _ (q.2.property.2 _)

theorem horizontalCurve_unitSpeedOn (b : BitStream) {a c : ℝ}
    (ha : a∈Icc (0:ℝ) 1) (hc : c∈Icc (0:ℝ) 1) :
    HasConstantSpeedOnWith (horizontalCurve b) (Icc a c) 1 := by
  rw [hasConstantSpeedOnWith_iff_ordered]
  intro s hs t ht hst
  have hi : Icc a c⊆Icc (0:ℝ) 1 := Icc_subset_Icc ha.1 hc.2
  have he : eVariationOn (horizontalCurve b) (Icc a c ∩ Icc s t)=
      eVariationOn id (Icc a c ∩ Icc s t) := by
    apply eVariationOn_eq_of_edist_eq
    intro x hx y hy
    rw [edist_dist,edist_dist,horizontalCurve_dist b (hi hx.1) (hi hy.1)]
    rfl
  rw [he,NNReal.coe_one,one_mul]
  apply le_antisymm
  · simpa only [id_eq] using (monotone_id.monotoneOn (Icc a c)).eVariationOn_le hs ht
  · have h := eVariationOn.edist_le (f:=(id : ℝ→ℝ)) (s:=Icc a c ∩ Icc s t)
      (show s∈Icc a c∩Icc s t from ⟨hs,le_rfl,hst⟩)
      (show t∈Icc a c∩Icc s t from ⟨ht,hst,le_rfl⟩)
    rw [edist_dist,Real.dist_eq,id_eq,id_eq,abs_of_nonpos (sub_nonpos.mpr hst)] at h
    rw [neg_sub] at h
    exact h

/-- Each horizontal leg has exactly the arclength integral specified
by the upper-gradient hypothesis. -/
theorem horizontal_upperGradient {f : TowerLimit → ℝ} {g : TowerLimit → ℝ≥0∞}
    (hg : IsArcUpperGradient f g) (b : BitStream) (x y : RealPosition) :
    edist (f (horizontalSheet b x)) (f (horizontalSheet b y))≤
      ∫⁻ t in uIcc x.val y.val, g (horizontalCurve b t) := by
  by_cases h : x.val≤y.val
  · rw [uIcc_of_le h,← horizontalCurve_at,← horizontalCurve_at]
    exact hg.2 _ _ _ h (horizontalCurve_continuous b).continuousOn
      (horizontalCurve_unitSpeedOn b x.property y.property)
  · have hh := le_of_not_ge h
    rw [uIcc_of_ge hh,edist_comm,← horizontalCurve_at,← horizontalCurve_at]
    exact hg.2 _ _ _ hh (horizontalCurve_continuous b).continuousOn
      (horizontalCurve_unitSpeedOn b y.property x.property)

/-- The transport proof needs control only on horizontal legs.
This is weaker than imposing the upper-gradient bound on every path. -/
def IsHorizontalUpperControl (f : TowerLimit→ℝ) (g : TowerLimit→ℝ≥0∞) : Prop :=
  Measurable g ∧ ∀ (b : BitStream) (x y : RealPosition),
    edist (f (horizontalSheet b x)) (f (horizontalSheet b y))≤
      ∫⁻ t in uIcc x.val y.val, g (horizontalCurve b t)

theorem IsArcUpperGradient.horizontalControl {f : TowerLimit→ℝ} {g : TowerLimit→ℝ≥0∞}
    (h : IsArcUpperGradient f g) : IsHorizontalUpperControl f g :=
  ⟨h.1,horizontal_upperGradient h⟩

/-- One bit of sheet transport costs the two horizontal arclength
integrals to its chosen gluing point. -/
theorem switch_horizontalControl {f : TowerLimit → ℝ} {g : TowerLimit → ℝ≥0∞}
    (hg : IsHorizontalUpperControl f g) (b : BitStream) (j : ℕ) (c : Bool)
    (x w : RealPosition) (hw : w∈bitWormholes j) :
    edist (f (horizontalSheet b x)) (f (horizontalSheet (Function.update b j c) x))≤
      (∫⁻ t in uIcc x.val w.val, g (horizontalCurve b t))+
      (∫⁻ t in uIcc x.val w.val, g (horizontalCurve (Function.update b j c) t)) := by
  have h := edist_triangle (f (horizontalSheet b x)) (f (horizontalSheet b w))
    (f (horizontalSheet (Function.update b j c) x))
  refine h.trans (add_le_add (hg.2 b x w) ?_)
  rw [edist_comm,← horizontalSheet_switch b j c w hw]
  exact hg.2 (Function.update b j c) x w

/-- One bit of sheet transport costs the two horizontal arclength
integrals to its chosen gluing point. -/
theorem switch_upperGradient {f : TowerLimit → ℝ} {g : TowerLimit → ℝ≥0∞}
    (hg : IsArcUpperGradient f g) (b : BitStream) (j : ℕ) (c : Bool)
    (x w : RealPosition) (hw : w∈bitWormholes j) :
    edist (f (horizontalSheet b x)) (f (horizontalSheet (Function.update b j c) x))≤
      (∫⁻ t in uIcc x.val w.val, g (horizontalCurve b t))+
      (∫⁻ t in uIcc x.val w.val, g (horizontalCurve (Function.update b j c) t)) :=
  switch_horizontalControl hg.horizontalControl b j c x w hw

def ballAverageMeasure (p : TowerLimit) (r : ℝ) : Measure TowerLimit :=
  (normalizedBallLaw p r).restrict (Metric.ball p r)

theorem ballAverageMeasure_probability (p : TowerLimit) {r : ℝ} (hr : 0<r) :
    IsProbabilityMeasure (ballAverageMeasure p r) :=
  ⟨by rw [ballAverageMeasure,Measure.restrict_apply_univ,normalizedBallLaw_ball_one p hr]⟩

def ballMean (p : TowerLimit) (r : ℝ) (f : TowerLimit→ℝ) : ℝ :=
  ∫ x, f x ∂ballAverageMeasure p r

def meanOscillation (p : TowerLimit) (r : ℝ) (f : TowerLimit→ℝ) : ℝ≥0∞ :=
  ∫⁻ x, edist (f x) (ballMean p r f) ∂ballAverageMeasure p r

/-- Cheeger's normalized weak Poincaré inequality for Lipschitz
test functions on this proper geodesic space. -/
def WeakPoincareForLipschitz (q : ℝ) : Prop :=
  ∃ Λ : ℝ, 1≤Λ ∧ ∀ R : ℝ, 0<R → ∃ C : ℝ≥0∞, 0<C ∧ C≠∞ ∧
    ∀ (p : TowerLimit) (r : ℝ), 0<r → r≤R →
    ∀ (f : TowerLimit→ℝ) (g : TowerLimit→ℝ≥0∞) (K : ℝ≥0), LipschitzWith K f →
    IsArcUpperGradient f g →
      meanOscillation p r f≤C*ENNReal.ofReal r*
        (∫⁻ x, g x ^ q ∂ballAverageMeasure p (Λ*r)) ^ (1/q : ℝ)

lemma lintegral_le_square_mean {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {g : X→ℝ≥0∞} (hg : Measurable g) :
    (∫⁻ x, g x ∂μ)≤(∫⁻ x, g x ^ (2:ℝ) ∂μ) ^ (1/2:ℝ) := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ
    Real.HolderConjugate.two_two
    hg.aemeasurable (measurable_const (a:=(1:ℝ≥0∞))).aemeasurable
  simpa only [Pi.mul_apply,Pi.one_apply,mul_one,ENNReal.one_rpow,lintegral_one,measure_univ] using h

/-- A checked (1,1) inequality in this formulation gives the
(1,2) inequality with the same constants. -/
theorem weakPoincare_lipschitz_one_implies_two (h : WeakPoincareForLipschitz 1) :
    WeakPoincareForLipschitz 2 := by
  obtain ⟨Λ,hΛ,h⟩ := h
  refine ⟨Λ,hΛ,?_⟩
  intro R hR
  obtain ⟨C,hC,hCt,hR'⟩ := h R hR
  refine ⟨C,hC,hCt,?_⟩
  intro p r hr hrR f g K hLip hg
  have h1 := hR' p r hr hrR f g K hLip hg
  simp only [ENNReal.rpow_one,div_one] at h1
  haveI := ballAverageMeasure_probability p (mul_pos (zero_lt_one.trans_le hΛ) hr)
  exact h1.trans (mul_le_mul_right
    (lintegral_le_square_mean (ballAverageMeasure p (Λ*r)) hg.1) _)

#print axioms horizontalCurve_unitSpeedOn
#print axioms switch_upperGradient
#print axioms weakPoincare_lipschitz_one_implies_two

end
end SparseBranching
