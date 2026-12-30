import NT.DynamicalSystems.BasinCrisis.LiteralMovingBarrierTrapping
import NT.DynamicalSystems.BasinCrisis.NewtonLocalBarrierQuadratic

namespace BasinCrisis
namespace CoupledNewtonData
namespace NewtonLimitState.AnalyticRead

open Set Filter Function Metric
open scoped Topology BoundedContinuousFunction
noncomputable section

variable {s α D : ℝ} {x : NewtonLimitState s}

/-- The whole shifted upper band lies in the region where the
cutoff extension is the original map, if its physical height
excursion fits inside the inner slab radius. -/
theorem normalizedBarrierMap_shifted_band_germ
    {k : ℕ} {δ ε η : ℝ} (b : ContDiffBump ((0,(0,α)):PhysicalSheetSlabCoordinates))
    (Y : x.AnalyticRead) (hs : 0 < s) (hd : D < 1) (hReal : x.Real)
    (hRoom : dist x (newtonActiveSeed s α) ≤ D)
    (L : PhysicalSheetInput→LiftState) (g : PhysicalSheetCenter→ℝ) (hg : Continuous g)
    {l : ℝ→ℝ} {a : ℝ} (hℓ : ∀ θ, |l θ|≤a)
    (hWidth : D+Real.exp D*(highTop+a)<b.rIn) (z θ w : ℝ) (hw : w∈Icc 0 highTop) :
    Y.normalizedBarrierMap hs hd hRoom (physicalSlabLocalLift k δ ε η b L) g =ᶠ[𝓝 (barrierUnshift (movingBarrierGraph l) (z,θ,w))] Y.normalizedBarrierMap hs hd hRoom L g := by
  let a₀ := (x.2.2.2.1.re,x.2.2.2.2.re)
  let J := barrierFixedInput a₀
  let φ := Y.phaseHomeomorph hs hd hRoom
  let P := phaseHeightPack φ Y.criticalHeight Y.criticalLogScale
  let p := barrierUnshift (movingBarrierGraph l) (z,θ,w)
  let Q := physicalSheetSlabProjection
  let T := P (J p)
  let w₀ := w+movingBarrierGraph l (z,θ)
  let q0 : PhysicalSheetSlabCoordinates := (0,(0,α))
  have hQ : Q (sheetGraphCoords g T) =
      (Y.criticalHeight θ+Real.exp (Y.criticalLogScale θ)*w₀,a₀) := rfl
  have hK : Q (Y.physicalCircleInput θ)=(Y.criticalHeight θ,a₀) := rfl
  have ha : |movingBarrierGraph l (z,θ)|≤a := by
    rw [movingBarrierGraph,abs_mul]
    exact (mul_le_mul (movingBarrierProfile_abs_global _) (hℓ _) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have hW : |w₀|≤highTop+a :=
    (abs_add_le _ _).trans (add_le_add ((abs_of_nonneg hw.1).trans_le hw.2) ha)
  have hstep : dist (Q (sheetGraphCoords g T)) (Q (Y.physicalCircleInput θ)) ≤
      Real.exp D*(highTop+a) := by
    rw [dist_eq_norm,hQ,hK]
    change max ‖Y.criticalHeight θ+Real.exp (Y.criticalLogScale θ)*w₀-Y.criticalHeight θ‖ ‖a₀-a₀‖ ≤ _
    rw [sub_self,norm_zero,max_eq_left (norm_nonneg _),add_sub_cancel_left,Real.norm_eq_abs,
      abs_mul,abs_of_pos (Real.exp_pos _)]
    have hu := (newtonActive_dist_components hRoom).2.2.1
    change ‖x.2.2.1-0‖≤D at hu
    rw [sub_zero,← Y.scale] at hu
    have hu' : Y.criticalLogScale θ ≤ D :=
      (le_abs_self _).trans ((newtonRealAxis_value_bound hs Y.logScale θ).trans hu)
    exact mul_le_mul (Real.exp_le_exp.mpr hu') hW (abs_nonneg _) (Real.exp_nonneg _)
  have hbase : dist (Q (Y.physicalCircleInput θ)) q0 ≤ D := by
    by_contra! h
    have hh := Y.physicalCircle_in_local_slab hs hReal hRoom h θ
    change dist (Q (Y.physicalCircleInput θ)) q0 < dist (Q (Y.physicalCircleInput θ)) q0 at hh
    exact (lt_irrefl _) hh
  have hIn : sheetGraphCoords g T ∈ physicalLocalCylinder q0 b.rIn :=
    ((dist_triangle _ _ _).trans (add_le_add hstep hbase)).trans_lt (by linarith)
  have hgerm := physicalSlab_chart_germ b k δ ε η L g hg hIn
  rw [(show sheetZeroCoords g (sheetGraphCoords g T)=T from (sheetZeroHomeomorph g hg).right_inv _)]
    at hgerm
  have cJ : Continuous J := by unfold J barrierFixedInput; fun_prop
  obtain ⟨_,⟨hH,_⟩,⟨hu,_⟩⟩ := Y.real_axis_displacement_bounds hs hRoom 0
  have cP : Continuous P := (phaseHeightPack_contDiff (contDiff_zero.mpr φ.continuous) hH hu).continuous
  have ht : Tendsto (P∘J) (𝓝 p) (𝓝 T) := (cP.comp cJ).continuousAt
  filter_upwards [hgerm.comp_tendsto ht] with v hv
  unfold normalizedBarrierMap barrierFixedMap normalizedPhysicalChart
  simp only [Function.comp_apply]
  change sheetCoordinateMap (physicalSheetMap (physicalSlabLocalLift k δ ε η b L)) g (P (J v)) =
    sheetCoordinateMap (physicalSheetMap L) g (P (J v)) at hv
  rw [hv]

theorem normalizedBarrierMap_shifted_band_height_transfer
    {k : ℕ} {δ ε η : ℝ} (b : ContDiffBump ((0,(0,α)):PhysicalSheetSlabCoordinates))
    (Y : x.AnalyticRead) (hs : 0 < s) (hd : D < 1) (hReal : x.Real)
    (hRoom : dist x (newtonActiveSeed s α) ≤ D)
    (L : PhysicalSheetInput→LiftState) (g : PhysicalSheetCenter→ℝ) (hg : Continuous g)
    {l : ℝ→ℝ} {a : ℝ} (hℓ : ∀ θ, |l θ|≤a)
    (hWidth : D+Real.exp D*(highTop+a)<b.rIn) (z θ w : ℝ) (hw : w∈Icc 0 highTop) :
    shiftedFeedbackHeight (Y.normalizedBarrierMap hs hd hRoom (physicalSlabLocalLift k δ ε η b L) g)
      (movingBarrierGraph l) z θ w =
      shiftedFeedbackHeight (Y.normalizedBarrierMap hs hd hRoom L g)
        (movingBarrierGraph l) z θ w := by
  unfold shiftedFeedbackHeight
  rw [(Y.normalizedBarrierMap_shifted_band_germ b hs hd hReal hRoom L g hg hℓ hWidth z θ w hw).eq_of_nhds]

#print axioms normalizedBarrierMap_shifted_band_germ
#print axioms normalizedBarrierMap_shifted_band_height_transfer

end
end NewtonLimitState.AnalyticRead
end CoupledNewtonData
end BasinCrisis
