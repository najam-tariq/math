import NT.DiscreteGeometry.MixedPackings.HorizontalCell
import NT.DiscreteGeometry.MixedPackings.SliceSensitivity

open Set Real MeasureTheory MeasureTheory.Measure
open scoped ENNReal BigOperators Pointwise

namespace TSStack
noncomputable section

abbrev LatticeSite := {z : Z3 // D3 z}

def horizontalCount (A : Set R3) (s u : R3) : ℝ≥0∞ :=
  ∑' z : LatticeSite, A.indicator (fun _ => 1) (asReal z.1+u+s)

theorem horizontalCount_measurable (A : Set R3) (hA : MeasurableSet A) (s : R3) :
    Measurable (horizontalCount A s) := by
  apply Measurable.ennreal_tsum
  intro z
  exact (measurable_const.indicator hA).comp (by fun_prop)

/-- Averaging the actual lattice count over a single uniformly
translated FCC cell yields space volume times the density 1/2,
regardless of the layer's registry. -/
theorem horizontalCount_average (A : Set R3) (hA : MeasurableSet A) (s : R3) :
    (∫⁻ u, horizontalCount A s u ∂horizontalLaw) = (1/2:ℝ≥0∞)*volume A := by
  let L := fccSpan.toAddSubgroup
  let e : LatticeSite ≃ L := fccIndex
  letI : Countable L := e.symm.injective.countable
  letI : MeasurableConstVAdd L R3 := ⟨fun z =>
    (show Measurable (fun u : R3 => z.1+u) from measurable_const.add measurable_id)⟩
  have hFD : IsAddFundamentalDomain L horizontalCell (volume : Measure R3) :=
    ZSpan.isAddFundamentalDomain' fccBasis volume
  let f (u : R3) : ℝ≥0∞ := A.indicator (fun _ => 1) (u+s)
  have hf : Measurable f := (measurable_const.indicator hA).comp (by fun_prop)
  have ha (z : LatticeSite) : Measurable (fun u => f (asReal z.1+u)) :=
    hf.comp (by fun_prop)
  have hint : (∫⁻ u, f u ∂(volume : Measure R3)) = volume A := by
    let shift (u : R3) := u+s
    have hp : MeasurePreserving shift (volume : Measure R3) volume :=
      measurePreserving_add_right volume s
    calc
      _ = ∫⁻ u, A.indicator (fun _ => (1:ℝ≥0∞)) u ∂volume.map shift :=
        (lintegral_map (measurable_const.indicator hA) hp.measurable).symm
      _ = _ := by
        rw [hp.map_eq]
        exact lintegral_indicator_one hA
  unfold horizontalLaw
  rw [lintegral_smul_measure]
  change (1/2:ℝ≥0∞) * (∫⁻ u, ∑' z : LatticeSite, f (asReal z.1+u) ∂volume.restrict horizontalCell) = _
  rw [lintegral_tsum (fun z => (ha z).aemeasurable)]
  congr 1
  calc
    _ = ∑' z : L, ∫⁻ u in horizontalCell, f (z +ᵥ u) ∂(volume : Measure R3) := by
      exact e.tsum_eq (fun z : L =>
        ∫⁻ u in horizontalCell, f (z +ᵥ u) ∂(volume : Measure R3))
    _ = ∫⁻ u, f u ∂(volume : Measure R3) := (hFD.lintegral_eq_tsum'' f).symm
    _ = _ := hint

def sliceSet (R y : ℝ) : Set R3 :=
  {u | sqr u+y^2<R^2}

theorem sliceSet_measurable (R y : ℝ) : MeasurableSet (sliceSet R y) := by
  have h : Continuous (fun u : R3 => sqr u+y^2) := by unfold sqr; fun_prop
  exact measurableSet_lt h.measurable measurable_const

def sliceRadius (R y : ℝ) := sqrt (max 0 (R^2-y^2))

def unitBallVolume3 : ℝ := π*4/3

theorem unitBallVolume3_pos : 0 < unitBallVolume3 := by unfold unitBallVolume3; positivity

theorem sliceSet_eq_ball (R y : ℝ) :
    sliceSet R y =
      (WithLp.toLp 2 : R3 → EuclideanSpace ℝ (Fin 3)) ⁻¹'
        Metric.ball 0 (sliceRadius R y) := by
  ext u
  have hs : 0 ≤ sqr u := sqr_nonneg _
  change sqr u+y^2<R^2 ↔ dist (WithLp.toLp 2 u) 0 < sliceRadius R y
  rw [dist_zero_right]
  have hn : ‖(WithLp.toLp 2 u : EuclideanSpace ℝ (Fin 3))‖^2=sqr u :=
    EuclideanSpace.real_norm_sq_eq _
  have hRadius : (sliceRadius R y)^2=max 0 (R^2-y^2) := sq_sqrt (le_max_left _ _)
  have hnon : 0 ≤ sliceRadius R y := sqrt_nonneg _
  rw [← pow_lt_pow_iff_left₀ (norm_nonneg _) hnon (by decide : 2≠0),hn,hRadius]
  by_cases h : 0 ≤ R^2-y^2
  · rw [max_eq_right h]
    exact (lt_sub_iff_add_lt).symm
  · rw [max_eq_left (le_of_not_ge h)]
    exact iff_of_false (by linarith only [hs,lt_of_not_ge h]) (not_lt_of_ge hs)

theorem sliceSet_volume (R y : ℝ) :
    volume (sliceSet R y) = ENNReal.ofReal (unitBallVolume3 * slice R y) := by
  rw [sliceSet_eq_ball,
    (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage
      (Metric.isOpen_ball.measurableSet.nullMeasurableSet :
        NullMeasurableSet (Metric.ball (0:EuclideanSpace ℝ (Fin 3)) (sliceRadius R y)) volume),
    EuclideanSpace.volume_ball_fin_three]
  have hn : 0 ≤ sliceRadius R y := sqrt_nonneg _
  rw [← ENNReal.ofReal_pow hn,← ENNReal.ofReal_mul (pow_nonneg hn _)]
  unfold slice sliceRadius unitBallVolume3
  ring_nf

theorem horizontal_slice_count_average (R y : ℝ) (s : R3) :
    (∫⁻ u, horizontalCount (sliceSet R y) s u ∂horizontalLaw) =
      ENNReal.ofReal ((unitBallVolume3/2)*slice R y) := by
  rw [horizontalCount_average _ (sliceSet_measurable R y),sliceSet_volume]
  rw [show (1/2:ℝ≥0∞) = ENNReal.ofReal (1/2:ℝ) by
    rw [one_div,one_div,ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num,
    ← ENNReal.ofReal_mul (by norm_num)]
  congr 1
  ring

#print axioms horizontalCount_average
#print axioms horizontal_slice_count_average

end
end TSStack
