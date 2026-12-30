import NT.MetricGeometry.SparseBranches.SpliceLaws
import NT.MetricGeometry.SparseBranches.WindowGradient

open Set Filter MeasureTheory
open scoped ENNReal Topology BigOperators
namespace SparseBranching
noncomputable section

lemma horizontalCurve_joint_continuous :
    Continuous (fun z : ℝ × BitStream => horizontalCurve z.2 z.1) := by
  change Continuous (fun z : ℝ×BitStream => streamPoint (projIcc 0 1 (by norm_num) z.1,z.2))
  exact streamPoint_continuous.comp ((continuous_projIcc.comp continuous_fst).prodMk continuous_snd)

lemma clampedGradient_joint_measurable {g : TowerLimit→ℝ≥0∞} (hg : Measurable g) :
    Measurable (fun z : ℝ×BitStream => clampedGradient g z.2 z.1) := by
  have he : (fun z : ℝ×BitStream => clampedGradient g z.2 z.1)=
      (Prod.fst ⁻¹' Icc (0:ℝ) 1).indicator (fun z => g (horizontalCurve z.2 z.1)) := by
    funext z
    simp [clampedGradient,Set.indicator]
  rw [he]
  exact (hg.comp horizontalCurve_joint_continuous.measurable).indicator
    (measurableSet_Icc.preimage measurable_fst)

def streamWindow (g : TowerLimit→ℝ≥0∞) (s x : ℝ) (b : BitStream) : ℝ≥0∞ :=
  ∫⁻ t, windowKernel s (clampedGradient g b) x t

lemma streamWindow_measurable {g : TowerLimit→ℝ≥0∞} (hg : Measurable g) (s : ℝ) :
    Measurable (fun z : ℝ×BitStream => streamWindow g s z.1 z.2) := by
  unfold streamWindow
  have hm : Measurable (fun z : (ℝ×BitStream)×ℝ => z.1.1-z.2) :=
    (measurable_fst.comp measurable_fst).sub measurable_snd
  have hs : MeasurableSet {z : (ℝ×BitStream)×ℝ | |z.1.1-z.2|≤s} :=
    measurableSet_le (continuous_abs.measurable.comp hm) measurable_const
  have hgrad : Measurable (fun z : (ℝ×BitStream)×ℝ => clampedGradient g z.1.2 z.2) :=
    (clampedGradient_joint_measurable hg).comp (measurable_snd.prodMk
      (measurable_snd.comp measurable_fst))
  have hp : Measurable (fun z : (ℝ×BitStream)×ℝ => windowKernel s (clampedGradient g z.1.2) z.1.1 z.2) :=
    hgrad.ite hs measurable_const
  exact hp.lintegral_prod_right' (ν:=(volume : Measure ℝ))

lemma streamWindow_in_stream {g : TowerLimit→ℝ≥0∞} (hg : Measurable g) (s x : ℝ) :
    Measurable (streamWindow g s x) :=
  (streamWindow_measurable hg s).comp (measurable_const.prodMk measurable_id)

def birthRadius (j : ℕ) : ℝ := radius (birthLevel j)

def meanSheetWindow (g : TowerLimit→ℝ≥0∞) (j : ℕ) (x : ℝ) : ℝ≥0∞ :=
  ∫⁻ b, streamWindow g (birthRadius j) x b ∂streamLaw

lemma meanSheetWindow_measurable {g : TowerLimit→ℝ≥0∞} (hg : Measurable g) (j : ℕ) :
    Measurable (meanSheetWindow g j) :=
  (streamWindow_measurable hg (birthRadius j)).lintegral_prod_right'

/-- Average sheet changes at a fixed basepoint under two independent
fair streams. The intermediate splices have exactly the same sheet
law, so the only remaining costs are the horizontal windows. -/
theorem fiber_average_gradient {f : TowerLimit→ℝ} {g : TowerLimit→ℝ≥0∞}
    (hf : Continuous f) (hg : IsArcUpperGradient f g)
    {x : ℝ} (hx : x∈Icc (0:ℝ) 1) :
    (∫⁻ bc : BitStream×BitStream,
      edist (f (horizontalCurve bc.1 x)) (f (horizontalCurve bc.2 x))
        ∂(streamLaw.prod streamLaw))≤
      ∑' j, (meanSheetWindow g j x+meanSheetWindow g j x) := by
  let y : RealPosition := ⟨x,hx⟩
  let W (j : ℕ) (bc : BitStream×BitStream) :=
    streamWindow g (birthRadius j) x (splicePair j bc)+
      streamWindow g (birthRadius j) x (splicePair (j+1) bc)
  have hW (j : ℕ) : Measurable (W j) :=
    ((streamWindow_in_stream hg.1 _ _).comp (splicePair_measurable j)).add
      ((streamWindow_in_stream hg.1 _ _).comp (splicePair_measurable (j+1)))
  have hp (bc : BitStream×BitStream) :
      edist (f (horizontalCurve bc.1 x)) (f (horizontalCurve bc.2 x))≤∑' j, W j bc := by
    change edist (f (horizontalCurve bc.1 y.val)) (f (horizontalCurve bc.2 y.val))≤_
    rw [horizontalCurve_at bc.1 y,horizontalCurve_at bc.2 y]
    refine (splice_upperGradient_bound hf hg y bc.1 bc.2).trans
      (ENNReal.tsum_le_tsum fun j => ?_)
    by_cases hb : bc.1 j=bc.2 j
    · simp [spliceCost,hb]
    · rw [spliceCost,if_neg hb]
      unfold W streamWindow
      rw [windowKernel_row,windowKernel_row]
      exact add_le_add (bitLegCost_le_window g y j _) (bitLegCost_le_window g y j _)
  refine (lintegral_mono hp).trans ?_
  rw [lintegral_tsum (fun j => (hW j).aemeasurable)]
  apply ENNReal.tsum_le_tsum
  intro j
  unfold W meanSheetWindow
  have hMeas : Measurable (fun a : BitStream×BitStream =>
      streamWindow g (birthRadius j) x (splicePair j a)) :=
    (streamWindow_in_stream hg.1 (birthRadius j) x).comp (splicePair_measurable j)
  rw [lintegral_add_left hMeas,splicePair_lintegral_streamLaw j (streamWindow_in_stream hg.1 _ _),
    splicePair_lintegral_streamLaw (j+1) (streamWindow_in_stream hg.1 _ _)]

theorem average_window_streams {g : TowerLimit→ℝ≥0∞} (hg : Measurable g) (a d : ℝ) (j : ℕ) :
    (∫⁻ x in Icc a d, meanSheetWindow g j x)≤ENNReal.ofReal (2*birthRadius j)*
      (∫⁻ b, ∫⁻ t in Icc (a-birthRadius j) (d+birthRadius j), clampedGradient g b t ∂volume
        ∂streamLaw) := by
  unfold meanSheetWindow
  rw [lintegral_lintegral_swap (streamWindow_measurable hg _).aemeasurable]
  have hm : Measurable (fun b : BitStream =>
      ∫⁻ t in Icc (a-birthRadius j) (d+birthRadius j), clampedGradient g b t) := by
    have hfm : Measurable (fun z : BitStream×ℝ => clampedGradient g z.1 z.2) :=
      (clampedGradient_joint_measurable hg).comp measurable_swap
    exact hfm.lintegral_prod_right' (ν:=(volume : Measure ℝ).restrict _)
  rw [← lintegral_const_mul _ hm]
  apply lintegral_mono
  intro b
  simp_rw [streamWindow,windowKernel_row]
  exact integrate_window_le a d _ (clampedGradient_measurable hg b)

/-- After averaging also over a base interval, each switched bit
costs at most its birth scale times the arclength integral on the
expanded interval, averaged under the actual fair sheet law. -/
theorem fiber_interval_average_gradient {f : TowerLimit→ℝ} {g : TowerLimit→ℝ≥0∞}
    (hf : Continuous f) (hg : IsArcUpperGradient f g) {a d : ℝ} (ha : 0≤a) (hd : d≤1) :
    (∫⁻ x in Icc a d, ∫⁻ bc : BitStream×BitStream,
      edist (f (horizontalCurve bc.1 x)) (f (horizontalCurve bc.2 x))
        ∂(streamLaw.prod streamLaw))≤
    ∑' j, (2*ENNReal.ofReal (2*birthRadius j))*
      (∫⁻ b, ∫⁻ t in Icc (a-birthRadius j) (d+birthRadius j), clampedGradient g b t ∂volume
        ∂streamLaw) := by
  have h := setLIntegral_mono' (μ:=(volume : Measure ℝ)) measurableSet_Icc
    (fun x (hx : x∈Icc a d) => fiber_average_gradient hf hg ⟨ha.trans hx.1,hx.2.trans hd⟩)
  refine h.trans ?_
  rw [lintegral_tsum (fun j => ((meanSheetWindow_measurable hg.1 j).add
    (meanSheetWindow_measurable hg.1 j)).aemeasurable)]
  apply ENNReal.tsum_le_tsum
  intro j
  rw [lintegral_add_left (meanSheetWindow_measurable hg.1 j),← two_mul,mul_assoc]
  exact mul_le_mul_right (average_window_streams hg.1 a d j) _

#print axioms fiber_average_gradient
#print axioms fiber_interval_average_gradient

end
end SparseBranching
