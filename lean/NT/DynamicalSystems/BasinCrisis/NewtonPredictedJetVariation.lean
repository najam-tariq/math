import NT.DynamicalSystems.BasinCrisis.NewtonPredictedHessianVariation
import NT.DynamicalSystems.BasinCrisis.NewtonNormalPredictionVariation

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

/-- The predicted tangent changes by differentiating the actual
physical correction and shifting it by the respective angle. -/
theorem newton_predicted_tangent_rotation_variation {T t s α β : ℝ}
    (ht : t < T) (hs : s < t) (u v : NewtonAnalyticVector T) :
    newtonVectorSup (newtonTangentDirection (hs.trans ht) α u-newtonTangentDirection (hs.trans ht) β v) ≤
      newtonVectorSup (u-v)/((T-s)/2)+
        (newtonVectorSup v/((T-t)/2)/((t-s)/2))*|α-β| := by
  have hd := newtonVectorSup_coordinates (u:=u-v) le_rfl
  have hv := newtonVectorSup_coordinates (u:=v) le_rfl
  have hcomp {a b : NewtonAnalytic T} (ha : ‖(a-b).val‖ ≤ newtonVectorSup (u-v))
      (hb : ‖b.val‖ ≤ newtonVectorSup v) :=
    (newton_shifted_derivative_rotation_variation (α:=α) (β:=β) ht hs a b).trans
      (add_le_add (div_le_div_of_nonneg_right ha (by linarith))
        (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_right hb (by linarith)) (by linarith)) (abs_nonneg _)))
  exact max_le (hcomp hd.1 hv.1) (max_le (hcomp hd.2.1 hv.2.1) (hcomp hd.2.2 hv.2.2))

theorem NewtonAmbientLogInputs.predicted_jet_difference {T t s α β B : ℝ}
    (I : NewtonAmbientLogInputs T s α) (J : NewtonAmbientLogInputs T s β)
    (ht : t < T) (hs : s < t)
    (p q : NewtonDirections (NewtonAnalytic T))
    (hB : newtonVectorSup (I.deltaFast (hs.trans ht) p-J.deltaFast (hs.trans ht) q) ≤ B ∧
      newtonVectorSup (I.deltaSlow (hs.trans ht) p-J.deltaSlow (hs.trans ht) q) ≤ B) :
    let u := I.embed p
    let v := J.embed q
    let C := newtonVectorSup (u-v)/((T-s)/2)+(newtonVectorSup v/((T-t)/2)/((t-s)/2))*|α-β|
    MovingFrameBound ((newtonFrameStripValues (I.deltaTangent (hs.trans ht) p)
      (I.deltaFast (hs.trans ht) p) (I.deltaSlow (hs.trans ht) p)).delta
      (newtonFrameStripValues (J.deltaTangent (hs.trans ht) q)
        (J.deltaFast (hs.trans ht) q) (J.deltaSlow (hs.trans ht) q))) (max C B) := by
  rw [newtonFrameStripValues_delta]
  exact newtonFrameStripValues_bound
    ((newton_predicted_tangent_rotation_variation (α:=α) (β:=β) ht hs (I.embed p) (J.embed q)).trans
      (le_max_left _ _))
    (hB.1.trans (le_max_right _ _)) (hB.2.trans (le_max_right _ _))

/-- Compare the normal predictions of the exact retained log
operator. The two transverse estimates are the actual Hessian
responses. This version uses uniform norm and difference bounds for
the moving inputs on the response strip. -/
theorem ambient_prediction_rotation_variation {T t s α β B K F W : ℝ}
    (I : NewtonAmbientLogInputs T s α) (J : NewtonAmbientLogInputs T s β)
    (ht : t < T) (hs : s < t)
    (p q : NewtonDirections (NewtonAnalytic T))
    (hk : ‖I.k.val‖ ≤ K) (hl : ‖J.k.val‖ ≤ K) (hkl : ‖(I.k-J.k).val‖ ≤ F)
    (hX : MovingFrameBound (newtonFrameStripValues I.tangent I.fast I.slow) K)
    (hY : MovingFrameBound (newtonFrameStripValues J.tangent J.fast J.slow) K)
    (hF : MovingFrameBound ((newtonFrameStripValues I.tangent I.fast I.slow).delta
      (newtonFrameStripValues J.tangent J.fast J.slow)) F)
    (hW : MovingFrameBound (newtonFrameStripValues (J.deltaTangent (hs.trans ht) q)
      (J.deltaFast (hs.trans ht) q) (J.deltaSlow (hs.trans ht) q)) W)
    (hB : newtonVectorSup (I.deltaFast (hs.trans ht) p-J.deltaFast (hs.trans ht) q) ≤ B ∧
      newtonVectorSup (I.deltaSlow (hs.trans ht) p-J.deltaSlow (hs.trans ht) q) ≤ B) :
    let u := I.embed p
    let v := J.embed q
    let C := newtonVectorSup (u-v)/((T-s)/2)+(newtonVectorSup v/((T-t)/2)/((t-s)/2))*|α-β|
    NormalBlockBound (newtonIncrementBlock (I.prediction (hs.trans ht) p-J.prediction (hs.trans ht) q))
      ((1+K^2)^2*(max C B)+4*K*(1+K^2)*F*W) :=
  ambient_prediction_difference I J (hs.trans ht) (hs.trans ht) p q hk hl hkl hX hY hF hW
    (NewtonAmbientLogInputs.predicted_jet_difference I J ht hs p q hB)

#print axioms newton_predicted_tangent_rotation_variation
#print axioms NewtonAmbientLogInputs.predicted_jet_difference
#print axioms ambient_prediction_rotation_variation

end
end CoupledNewtonData
end BasinCrisis
