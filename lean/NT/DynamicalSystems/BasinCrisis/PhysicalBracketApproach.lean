import NT.DynamicalSystems.BasinCrisis.ActualMovingBasinBoundary

namespace BasinCrisis
namespace CoupledNewtonData
namespace NewtonLimitState.AnalyticRead

open Set Filter Function
open scoped Topology
noncomputable section

variable {s α D : ℝ} {x : NewtonLimitState s}

private theorem physicalCentre_vertical_chart_continuous
    (Y : x.AnalyticRead) (hs : 0<s) (hd : D<1) (hRoom : dist x (newtonActiveSeed s α)≤D)
    {g : PhysicalSheetCenter→ℝ} (hg : Continuous g) (θ : ℝ) :
    Continuous (fun q : ℝ×ℝ => Y.normalizedToPhysicalLift hs hd hRoom g q.1 (0,θ,q.2)) := by
  obtain ⟨_,⟨hH,_⟩,⟨hu,_⟩⟩ := Y.real_axis_displacement_bounds hs hRoom 0
  let φ := Y.phaseHomeomorph hs hd hRoom
  let N := phaseHeightHomeomorph φ Y.criticalHeight Y.criticalLogScale hH.continuous hu.continuous
  let Z := sheetZeroHomeomorph g hg
  let J (q : ℝ×ℝ) : PhysicalSheetInput := (((θ,q.2),(q.1,Y.criticalAngleParameter)),0)
  have hJ : Continuous J := by unfold J; fun_prop
  have hO : Continuous barrierFixedOutput := by unfold barrierFixedOutput; fun_prop
  change Continuous (barrierFixedOutput ∘ Z.symm ∘ N ∘ J)
  exact hO.comp (Z.continuous_invFun.comp (N.continuous.comp hJ))

theorem physicalCentre_vertical_chart_at_critical
    (Y : x.AnalyticRead) (hs : 0<s) (hd : D<1) (hRoom : dist x (newtonActiveSeed s α)≤D)
    {g : PhysicalSheetCenter→ℝ} (hg : Continuous g)
    (hS : ∀ θ, (Y.physicalCircleInput θ).2=g (Y.physicalCircleInput θ).1)
    (θ : ℝ) :
    Y.normalizedToPhysicalLift hs hd hRoom g Y.criticalHeightParameter (0,θ,0)=Y.physicalCircle θ := by
  let φ := Y.phaseHomeomorph hs hd hRoom
  let N := phaseHeightPack φ Y.criticalHeight Y.criticalLogScale
  have h0 := Y.critical_phaseHeightPack_axis hs hd hRoom g hS θ
  change barrierFixedOutput (sheetGraphCoords g (N (Y.criticalAxisInput θ)))=_
  change N (Y.criticalAxisInput θ) = sheetZeroCoords g (Y.physicalCircleInput θ) at h0
  rw [h0]
  have hh : sheetGraphCoords g (sheetZeroCoords g (Y.physicalCircleInput θ))=Y.physicalCircleInput θ :=
    (sheetZeroHomeomorph g hg).left_inv _
  rw [hh]
  rfl

/-- The normalized square-root width gives approach to the actual
critical circle in the original physical coordinates even when
the chart is evaluated at the changing precritical parameter. -/
theorem physical_bracket_points_tendsto_critical
    (Y : x.AnalyticRead) (hs : 0<s) (hd : D<1) (hReal : x.Real)
    (hRoom : dist x (newtonActiveSeed s α)≤D) (hSmall : newtonAxisJetFactor 3 s*D≤1/2)
    {g : PhysicalSheetCenter→ℝ} (hg : ContDiff ℝ 3 g)
    (hgDeck : ∀ z, g (z+physicalSheetPhaseDeck)=g z)
    (hS : ∀ θ, (Y.physicalCircleInput θ).2=g (Y.physicalCircleInput θ).1)
    (μ z B : ℕ→ℝ) (hμ : Tendsto μ atTop (𝓝 Y.criticalHeightParameter))
    (hB : Tendsto B atTop (𝓝 0)) (hz : ∀ n, -B n≤z n ∧ z n≤0) (θ : ℝ) :
    Tendsto (fun n => (Y.physicalQuotientNormalization hs hd hReal hRoom hSmall hg hgDeck (μ n))
      (0,(θ:Circle),z n)) atTop (𝓝 (liftProjection (Y.physicalCircle θ))) := by
  have hZ : Tendsto z atTop (𝓝 0) := by
    apply tendsto_iff_dist_tendsto_zero.mpr
    refine squeeze_zero (fun n => dist_nonneg) (fun n => ?_) hB
    rw [Real.dist_eq,sub_zero,abs_of_nonpos (hz n).2]
    exact neg_le.mp (hz n).1
  let F (q : ℝ×ℝ) := liftProjection (Y.normalizedToPhysicalLift hs hd hRoom g q.1 (0,θ,q.2))
  have hF : Continuous F := liftProjection_openQuotient.continuous.comp
    (Y.physicalCentre_vertical_chart_continuous hs hd hRoom hg.continuous θ)
  have ht := hF.continuousAt.tendsto.comp (hμ.prodMk_nhds hZ)
  have h0 : F (Y.criticalHeightParameter,0)=liftProjection (Y.physicalCircle θ) := by
    unfold F
    rw [Y.physicalCentre_vertical_chart_at_critical hs hd hRoom hg.continuous hS]
  rw [h0] at ht
  refine ht.congr (fun n => ?_)
  obtain ⟨_,_,hA,_,_,_⟩ := Y.actual_physical_coordinate_maps hs hd hReal hRoom hSmall hg hgDeck (μ n)
  have he := quotientPhysicalLift_semiconj hA (0,θ,z n)
  change liftProjection (Y.normalizedToPhysicalLift hs hd hRoom g (μ n) (0,θ,z n)) =
    quotientPhysicalLift (Y.normalizedToPhysicalLift hs hd hRoom g (μ n)) (0,(θ:Circle),z n) at he
  exact he

#print axioms physicalCentre_vertical_chart_at_critical
#print axioms physical_bracket_points_tendsto_critical

end
end NewtonLimitState.AnalyticRead
end CoupledNewtonData
end BasinCrisis
