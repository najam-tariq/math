import NT.DynamicalSystems.BasinCrisis.NewtonPureSlowPivotBounds

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section
open Filter
open scoped Topology

theorem newton_pureSlow_physical {R : ℝ} (t : NewtonAnalyticVector R) (P scale : NewtonAnalytic R) :
    newtonPhysicalVariationMap t P scale (newtonPureSlow R) =
      ((0,P*scale,scale),0,0) := by
  change ((t.1*0+0*0+0*1,t.2.1*0+1*0+(P*scale)*1,t.2.2*0+0*0+scale*1),0,0) =
    ((0,P*scale,scale),0,0)
  simp

private theorem newton_analytic_derivative_one {R s : ℝ} (hs : s < R) :
    newtonAnalyticDerivative hs (1:NewtonAnalytic R) = 0 := by
  apply Subtype.ext
  ext z
  rw [newtonAnalyticDerivative_apply]
  have hz : (z:ℂ) ∈ fourierStrip R := lt_trans z.property hs
  have hlocal : stripExtend ((1:NewtonAnalytic R).val) =ᶠ[𝓝 (z:ℂ)] (fun _ : ℂ => (1:ℂ)) := by
    filter_upwards [(isOpen_fourierStrip R).mem_nhds hz] with w hw
    rw [stripExtend_apply _ hw]
    rfl
  rw [hlocal.deriv_eq,deriv_const]
  rfl

theorem newton_tangent_pure_reference {R s α : ℝ} (hs : s < R) :
    newtonTangentDirection hs α ((0,0,1):NewtonAnalyticVector R) = 0 := by
  change (newtonShiftAlg s α (newtonAnalyticDerivative hs 0),
    newtonShiftAlg s α (newtonAnalyticDerivative hs 0),
    newtonShiftAlg s α (newtonAnalyticDerivative hs 1)) = _
  rw [newton_analytic_derivative_one hs]
  simp

theorem newton_column_pure_reference {R s : ℝ} (hs : s ≤ R) (U : NewtonAmbientColumnTable s) :
    newtonColumnResponse hs U (((0,0,1),0,0) : NewtonPhysicalVariation R) = U.stateSlow := by
  apply Prod.ext
  · change U.statePhase.1*newtonRestrict hs 0 + U.stateFast.1*newtonRestrict hs 0 +
      U.stateSlow.1*newtonRestrict hs 1 + U.height.1*(algebraMap ℂ (NewtonAnalytic s) 0) +
      U.angle.1*(algebraMap ℂ (NewtonAnalytic s) 0) = _
    simp
  · apply Prod.ext
    · change U.statePhase.2.1*newtonRestrict hs 0 + U.stateFast.2.1*newtonRestrict hs 0 +
        U.stateSlow.2.1*newtonRestrict hs 1 + U.height.2.1*(algebraMap ℂ (NewtonAnalytic s) 0) +
        U.angle.2.1*(algebraMap ℂ (NewtonAnalytic s) 0) = _
      simp
    · change U.statePhase.2.2*newtonRestrict hs 0 + U.stateFast.2.2*newtonRestrict hs 0 +
        U.stateSlow.2.2*newtonRestrict hs 1 + U.height.2.2*(algebraMap ℂ (NewtonAnalytic s) 0) +
        U.angle.2.2*(algebraMap ℂ (NewtonAnalytic s) 0) = _
      simp

private theorem newtonVectorSup_triangle {s : ℝ} (x y : NewtonAnalyticVector s) :
    newtonVectorSup (x+y) ≤ newtonVectorSup x+newtonVectorSup y := by
  apply newtonVectorSup_le_of_eval (add_nonneg (newtonVectorSup_nonneg x) (newtonVectorSup_nonneg y))
  intro z
  rw [newtonVectorEval_add]
  exact (norm_add_le _ _).trans (add_le_add (newtonVectorEval_norm_le _ _) (newtonVectorEval_norm_le _ _))

private theorem stripTripleBound_of_sup {s C : ℝ} (x : NewtonAnalyticVector s)
    (h : newtonVectorSup x ≤ C) : movingTripleBound (newtonVectorStripValues x) C :=
  ⟨(le_max_left _ _).trans h, ((le_max_left _ _).trans (le_max_right _ _)).trans h,
    ((le_max_right _ _).trans (le_max_right _ _)).trans h⟩

set_option maxHeartbeats 1800000 in
/-- Concrete inputs for the pure slow comparison: control the tilted
embedding vector and the two actual Hessian responses to a vertical
unit displacement. The tangent change costs the fixed Cauchy gap. -/
theorem ambient_pure_slow_columns_near {R s α ε d C a b : ℝ} (hs : s < R)
    (hd : 0 ≤ d) (t : NewtonAnalyticVector R) (P scale : NewtonAnalytic R)
    (U V : NewtonAmbientColumnTable s)
    (hU : NewtonAmbientColumnTableBound U C) (hV : NewtonAmbientColumnTableBound V C)
    (hTilt : ‖(P*scale).val‖ ≤ d) (hScale : ‖(scale-1).val‖ ≤ d)
    (hf : newtonVectorSup U.stateSlow ≤ a)
    (hg : newtonVectorSup (V.stateSlow-((0,0,(-(2*(ε:ℂ))) • 1):NewtonAnalyticVector s)) ≤ b) :
    let u := newtonPhysicalVariationMap t P scale (newtonPureSlow R)
    let H := newtonFrameStripValues (newtonTangentDirection hs α u.1)
      (newtonColumnResponse hs.le U u) (newtonColumnResponse hs.le V u)
    MovingFrameBound (H.delta (pureSlowReferenceColumns ε))
      (max (d/((R-s)/2)) (C*(3*d)+max a b)) := by
  let u := newtonPhysicalVariationMap t P scale (newtonPureSlow R)
  let r : NewtonPhysicalVariation R := ((0,0,1),0,0)
  let v := u-r
  let gref : NewtonAnalyticVector s := (0,0,(-(2*(ε:ℂ))) • 1)
  have hu : u = ((0,P*scale,scale),0,0) := newton_pureSlow_physical t P scale
  have hnorm : newtonVectorSup v.1 ≤ d := by
    dsimp only [v]
    rw [hu]
    change max ‖(0:StripFunction R)-(0:StripFunction R)‖
      (max ‖(P*scale).val-0‖ ‖(scale-1).val‖) ≤ d
    simp only [sub_self,norm_zero,sub_zero,max_le_iff]
    exact ⟨hd,hTilt,hScale⟩
  have ht : newtonTangentDirection hs α u.1 = newtonTangentDirection hs α v.1 := by
    change _ = newtonTangentDirection hs α (u.1-r.1)
    rw [map_sub]
    change _ = _-newtonTangentDirection hs α ((0,0,1):NewtonAnalyticVector R)
    rw [newton_tangent_pure_reference,sub_zero]
  have htB := (newtonTangentDirection_sup hs α v.1).trans
    (div_le_div_of_nonneg_right hnorm (half_pos (sub_pos.mpr hs)).le)
  have hc : 0 ≤ C := (newtonVectorSup_nonneg U.stateSlow).trans hU.stateSlow
  have hparam : 3*newtonVectorSup v.1+‖v.2.1‖+‖v.2.2‖ ≤ 3*d := by
    dsimp only [v]
    rw [hu]
    change 3*newtonVectorSup _ + ‖(0:ℂ)-(0:ℂ)‖+‖(0:ℂ)-(0:ℂ)‖ ≤ _
    simp only [sub_self,norm_zero,add_zero]
    exact mul_le_mul_of_nonneg_left (by simpa only [v,hu] using hnorm) (by norm_num)
  have hColumn (T : NewtonAmbientColumnTable s) (hT : NewtonAmbientColumnTableBound T C) :
      newtonVectorSup (newtonColumnResponse hs.le T v) ≤ C*(3*d) :=
    (newtonColumnResponse_sup hs.le T hT v).trans (mul_le_mul_of_nonneg_left hparam hc)
  have heq (T : NewtonAmbientColumnTable s) :
      newtonColumnResponse hs.le T u = newtonColumnResponse hs.le T v + T.stateSlow := by
    dsimp only [v]
    rw [map_sub]
    change _ = _-newtonColumnResponse hs.le T (((0,0,1),0,0):NewtonPhysicalVariation R)+_
    rw [newton_column_pure_reference,sub_add_cancel]
  have hfB : newtonVectorSup (newtonColumnResponse hs.le U u) ≤ C*(3*d)+a := by
    rw [heq]
    exact (newtonVectorSup_triangle _ _).trans (add_le_add (hColumn U hU) hf)
  have hgB : newtonVectorSup (newtonColumnResponse hs.le V u-gref) ≤ C*(3*d)+b := by
    rw [heq,add_sub_assoc]
    exact (newtonVectorSup_triangle _ _).trans (add_le_add (hColumn V hV) hg)
  have haM : a ≤ max a b := le_max_left _ _
  have hbM : b ≤ max a b := le_max_right _ _
  let D := max (d/((R-s)/2)) (C*(3*d)+max a b)
  have htl : d/((R-s)/2) ≤ D := le_max_left _ _
  have hfl : C*(3*d)+a ≤ D := (add_le_add (show C*(3*d) ≤ C*(3*d) from le_rfl) haM).trans (le_max_right _ _)
  have hgl : C*(3*d)+b ≤ D := (add_le_add (show C*(3*d) ≤ C*(3*d) from le_rfl) hbM).trans (le_max_right _ _)
  have htFull := stripTripleBound_of_sup _ (htB.trans htl)
  have hfFull := stripTripleBound_of_sup _ (hfB.trans hfl)
  have hgFull := stripTripleBound_of_sup _ (hgB.trans hgl)
  rw [← ht] at htFull
  change MovingFrameBound
    ((newtonFrameStripValues (newtonTangentDirection hs α u.1)
      (newtonColumnResponse hs.le U u) (newtonColumnResponse hs.le V u)).delta (pureSlowReferenceColumns ε)) _
  refine ⟨?_,?_,hgFull⟩
  · simpa only [MovingFrameColumns.delta,newtonFrameStripValues,newtonVectorStripValues,pureSlowReferenceColumns,Prod.mk_sub_mk,sub_zero] using htFull
  · simpa only [MovingFrameColumns.delta,newtonFrameStripValues,newtonVectorStripValues,pureSlowReferenceColumns,Prod.mk_sub_mk,sub_zero] using hfFull

#print axioms newton_pureSlow_physical
#print axioms ambient_pure_slow_columns_near

end
end CoupledNewtonData
end BasinCrisis
