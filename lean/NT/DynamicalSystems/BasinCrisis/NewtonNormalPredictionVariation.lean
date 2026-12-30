import NT.DynamicalSystems.BasinCrisis.NewtonRawAngleVariation

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

private theorem strip_product_bound {s A B : ℝ} {a b : StripFunction s}
    (ha : ‖a‖ ≤ A) (hb : ‖b‖ ≤ B) : ‖a*b‖ ≤ A*B :=
  (norm_mul_le _ _).trans (mul_le_mul ha hb (norm_nonneg _) ((norm_nonneg _).trans ha))

/-- A moving normal derivative is linear in the predicted columns,
and its coefficients vary polynomially with the old frame. This
estimate retains the size of the old predicted column. -/
theorem moving_normal_entry_variation_difference {s K F W E : ℝ}
    {k a p l b q du dp da dt eu ep ea et : StripFunction s}
    (hk : ‖k‖ ≤ K) (ha : ‖a‖ ≤ K) (hp : ‖p‖ ≤ K)
    (hl : ‖l‖ ≤ K) (hb : ‖b‖ ≤ K) (hq : ‖q‖ ≤ K)
    (hkl : ‖k-l‖ ≤ F) (hab : ‖a-b‖ ≤ F) (hpq : ‖p-q‖ ≤ F)
    (hea : ‖ea‖ ≤ W) (het : ‖et‖ ≤ W) (hep : ‖ep‖ ≤ W)
    (hu : ‖du-eu‖ ≤ E) (hv : ‖dp-ep‖ ≤ E) (hw : ‖da-ea‖ ≤ E) (hz : ‖dt-et‖ ≤ E) :
    ‖movingNormalEntryVariation k a p dt da dp du -
      movingNormalEntryVariation l b q et ea ep eu‖ ≤ (1+K^2)^2*E+4*K*(1+K^2)*F*W := by
  have hka : ‖k*a‖ ≤ K^2 := (strip_product_bound hk ha).trans_eq (by ring)
  have hlb : ‖l*b‖ ≤ K^2 := (strip_product_bound hl hb).trans_eq (by ring)
  have hpk : ‖p*k‖ ≤ K^2 := (strip_product_bound hp hk).trans_eq (by ring)
  have hka' : ‖k*a-l*b‖ ≤ 2*K*F :=
    (strip_product_difference hk hb hkl hab).trans_eq (by ring)
  have hpk' : ‖p*k-q*l‖ ≤ 2*K*F :=
    (strip_product_difference hp hl hpq hkl).trans_eq (by ring)
  have hOld : ‖ea-(l*b)*et‖ ≤ (1+K^2)*W :=
    ((norm_sub_le _ _).trans (add_le_add hea (strip_product_bound hlb het))).trans_eq (by ring)
  have hMid : ‖da-(k*a)*dt-(ea-(l*b)*et)‖ ≤ (1+K^2)*E+2*K*F*W := by
    rw [show da-(k*a)*dt-(ea-(l*b)*et) = (da-ea)-((k*a)*dt-(l*b)*et) by ring]
    exact ((norm_sub_le _ _).trans (add_le_add hw (strip_product_difference hka het hka' hz))).trans_eq
      (by ring)
  have he :
      movingNormalEntryVariation k a p dt da dp du - movingNormalEntryVariation l b q et ea ep eu =
      (du-eu)-((k*a)*dp-(l*b)*ep)-((p*k)*(da-(k*a)*dt)-(q*l)*(ea-(l*b)*et)) := by
    unfold movingNormalEntryVariation frameRatioVariation
    ring
  rw [he]
  exact ((norm_sub_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add hu (strip_product_difference hka hep hka' hv)))
    (strip_product_difference hpk hOld hpk' hMid))).trans_eq (by ring)

theorem newtonFrameStripValues_bound {s d : ℝ} {t f g : NewtonAnalyticVector s}
    (ht : newtonVectorSup t ≤ d) (hf : newtonVectorSup f ≤ d) (hg : newtonVectorSup g ≤ d) :
    MovingFrameBound (newtonFrameStripValues t f g) d :=
  ⟨newtonVectorSup_coordinates ht,newtonVectorSup_coordinates hf,newtonVectorSup_coordinates hg⟩

theorem newtonFrameStripValues_delta {s : ℝ} (t f g u v w : NewtonAnalyticVector s) :
    (newtonFrameStripValues t f g).delta (newtonFrameStripValues u v w) =
      newtonFrameStripValues (t-u) (f-v) (g-w) := rfl

theorem newtonIncrementBlock_sub {s : ℝ} (a b : NewtonBlockIncrement s) :
    newtonIncrementBlock (a-b) =
      (newtonIncrementBlock a).delta (newtonIncrementBlock b) := rfl

theorem framed_normal_variation_difference {s K F W E : ℝ}
    {k l : StripFunction s} {X Y H J : MovingFrameColumns (StripFunction s)}
    (hk : ‖k‖ ≤ K) (hl : ‖l‖ ≤ K) (hkl : ‖k-l‖ ≤ F)
    (hX : MovingFrameBound X K) (hY : MovingFrameBound Y K)
    (hF : MovingFrameBound (X.delta Y) F)
    (hW : MovingFrameBound J W) (hE : MovingFrameBound (H.delta J) E) :
    NormalBlockBound ((framedNormalVariation k X H).delta (framedNormalVariation l Y J))
      ((1+K^2)^2*E+4*K*(1+K^2)*F*W) := by
  refine ⟨?_,?_,?_,?_⟩
  · exact moving_normal_entry_variation_difference hk hX.tangent.2.1 hX.fast.1
      hl hY.tangent.2.1 hY.fast.1 hkl hF.tangent.2.1 hF.fast.1
      hW.tangent.2.1 hW.tangent.1 hW.fast.1 hE.fast.2.1 hE.fast.1 hE.tangent.2.1 hE.tangent.1
  · exact moving_normal_entry_variation_difference hk hX.tangent.2.1 hX.slow.1
      hl hY.tangent.2.1 hY.slow.1 hkl hF.tangent.2.1 hF.slow.1
      hW.tangent.2.1 hW.tangent.1 hW.slow.1 hE.slow.2.1 hE.slow.1 hE.tangent.2.1 hE.tangent.1
  · exact moving_normal_entry_variation_difference hk hX.tangent.2.2 hX.fast.1
      hl hY.tangent.2.2 hY.fast.1 hkl hF.tangent.2.2 hF.fast.1
      hW.tangent.2.2 hW.tangent.1 hW.fast.1 hE.fast.2.2 hE.fast.1 hE.tangent.2.2 hE.tangent.1
  · exact moving_normal_entry_variation_difference hk hX.tangent.2.2 hX.slow.1
      hl hY.tangent.2.2 hY.slow.1 hkl hF.tangent.2.2 hF.slow.1
      hW.tangent.2.2 hW.tangent.1 hW.slow.1 hE.slow.2.2 hE.slow.1 hE.tangent.2.2 hE.tangent.1

set_option maxHeartbeats 400000 in
/-- The exact retained log inputs use the above normal read. No
replacement of either actual predicted block is made. -/
theorem ambient_prediction_difference {U T s α β K F W E : ℝ}
    (I : NewtonAmbientLogInputs U s α) (J : NewtonAmbientLogInputs T s β)
    (hU : s < U) (hT : s < T)
    (p : NewtonDirections (NewtonAnalytic U)) (q : NewtonDirections (NewtonAnalytic T))
    (hk : ‖I.k.val‖ ≤ K) (hl : ‖J.k.val‖ ≤ K) (hkl : ‖(I.k-J.k).val‖ ≤ F)
    (hX : MovingFrameBound (newtonFrameStripValues I.tangent I.fast I.slow) K)
    (hY : MovingFrameBound (newtonFrameStripValues J.tangent J.fast J.slow) K)
    (hF : MovingFrameBound ((newtonFrameStripValues I.tangent I.fast I.slow).delta
      (newtonFrameStripValues J.tangent J.fast J.slow)) F)
    (hW : MovingFrameBound (newtonFrameStripValues (J.deltaTangent hT q) (J.deltaFast hT q)
      (J.deltaSlow hT q)) W)
    (hE : MovingFrameBound ((newtonFrameStripValues (I.deltaTangent hU p) (I.deltaFast hU p)
      (I.deltaSlow hU p)).delta (newtonFrameStripValues (J.deltaTangent hT q) (J.deltaFast hT q)
      (J.deltaSlow hT q))) E) :
    NormalBlockBound (newtonIncrementBlock (I.prediction hU p-J.prediction hT q))
      ((1+K^2)^2*E+4*K*(1+K^2)*F*W) := by
  rw [newtonIncrementBlock_sub]
  unfold NewtonAmbientLogInputs.prediction
  rw [newtonNormalPrediction_apply,newtonNormalPrediction_apply]
  exact framed_normal_variation_difference hk hl hkl hX hY hF hW hE

#print axioms moving_normal_entry_variation_difference
#print axioms framed_normal_variation_difference
#print axioms ambient_prediction_difference

end
end CoupledNewtonData
end BasinCrisis
