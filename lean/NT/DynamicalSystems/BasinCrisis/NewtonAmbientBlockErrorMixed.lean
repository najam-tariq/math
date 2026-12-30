import NT.DynamicalSystems.BasinCrisis.NewtonMovingFrameMixed
import NT.DynamicalSystems.BasinCrisis.NewtonAmbientColumnErrorMixed
import NT.DynamicalSystems.BasinCrisis.NewtonSlowMultiplierRemainderRotation

namespace BasinCrisis
namespace CoupledNewtonData

noncomputable section

def NewtonScaleData.normalPredictionError {s α : ℝ} (W : NewtonScaleData s α) :
    NormalBlock (StripFunction s) :=
  (W.newNormal.delta W.oldNormal).delta W.predictedNormal

private def normalBlockAdd {A : Type*} [Add A] (U V : NormalBlock A) : NormalBlock A :=
  ⟨U.lam+V.lam,U.b+V.b,U.c+V.c,U.a+V.a⟩

private theorem normalBlockAdd_mixed {A : Type*} [NormedAddCommGroup A]
    {U V U' V' : NormalBlock A} {d e : ℝ}
    (hu : NormalBlockBound (U.delta U') d) (hv : NormalBlockBound (V.delta V') e) :
    NormalBlockBound ((normalBlockAdd U V).delta (normalBlockAdd U' V')) (d+e) := by
  have h (a b c f : A) (ha : ‖a-c‖ ≤ d) (hb : ‖b-f‖ ≤ e) : ‖a+b-(c+f)‖ ≤ d+e := by
    rw [show a+b-(c+f)=(a-c)+(b-f) by abel]
    exact (norm_add_le _ _).trans (add_le_add ha hb)
  exact ⟨h _ _ _ _ hu.lam hv.lam,h _ _ _ _ hu.b hv.b,h _ _ _ _ hu.c hv.c,h _ _ _ _ hu.a hv.a⟩

/-- The ambient column error enters through a linear normal read;
all other terms are the exact moving-frame Taylor remainder. -/
theorem NewtonScaleData.normalPredictionError_split {s α : ℝ} (W : NewtonScaleData s α) :
    let k := framedStripReciprocal W.X W.hx
    let l := framedStripReciprocal W.Y W.hy
    W.normalPredictionError = normalBlockAdd (framedNormalExactRemainder k l W.X W.Y)
      (framedNormalVariation k W.X W.ambientColumnError) := by
  let k := framedStripReciprocal W.X W.hx
  let l := framedStripReciprocal W.Y W.hy
  change W.normalPredictionError = normalBlockAdd (framedNormalExactRemainder k l W.X W.Y)
    (framedNormalVariation k W.X ((W.Y.delta W.X).delta W.H))
  rw [← framedNormalVariation_delta]
  unfold NewtonScaleData.normalPredictionError NewtonScaleData.newNormal NewtonScaleData.oldNormal
    NewtonScaleData.predictedNormal framedNormalExactRemainder normalBlockAdd NormalBlock.delta
  change
    (⟨_,_,_,_⟩ : NormalBlock (StripFunction s)) = ⟨_,_,_,_⟩
  dsimp only [k,l]
  congr 1 <;> abel

set_option maxHeartbeats 1000000 in
/-- Mixed normal prediction error for the two actual sampled scale
data. The only error in the predicted columns is the genuine ambient
Taylor error, kept as a separate input. -/
theorem mixed_normal_prediction_error {s α β K F d E W₀ E₀ : ℝ}
    (W : NewtonScaleData s α) (Z : NewtonScaleData s β)
    (hK : 2 ≤ K)
    (hW : MovingFrameBound W.X K) (hZ : MovingFrameBound Z.X K)
    (hF : MovingFrameBound (W.X.delta Z.X) F)
    (hG : MovingFrameBound (W.Y.delta Z.Y) F)
    (hd : MovingFrameBound (W.Y.delta W.X) d) (hd' : MovingFrameBound (Z.Y.delta Z.X) d)
    (hE : MovingFrameBound ((W.Y.delta W.X).delta (Z.Y.delta Z.X)) E)
    (hW₀ : MovingFrameBound Z.ambientColumnError W₀)
    (hE₀ : MovingFrameBound (W.ambientColumnError.delta Z.ambientColumnError) E₀) :
    NormalBlockBound (W.normalPredictionError.delta Z.normalPredictionError)
      ((2*K*(1+K^2)^2*d*E+4*(1+K^2)*(1+5*K^2)*F*d^2)+
        ((1+K^2)^2*E₀+16*K*(1+K^2)*F*W₀)) := by
  let k := framedStripReciprocal W.X W.hx
  let l := framedStripReciprocal W.Y W.hy
  let k' := framedStripReciprocal Z.X Z.hx
  let l' := framedStripReciprocal Z.Y Z.hy
  have hk : ‖k‖ ≤ K := (framedStripReciprocal_bound _ _).trans hK
  have hl : ‖l‖ ≤ K := (framedStripReciprocal_bound _ _).trans hK
  have hk' : ‖k'‖ ≤ K := (framedStripReciprocal_bound _ _).trans hK
  have hl' : ‖l'‖ ≤ K := (framedStripReciprocal_bound _ _).trans hK
  have hF₀ : 0 ≤ F := (norm_nonneg _).trans hF.tangent.1
  have h4F : F ≤ 4*F := by linarith
  have hdk : ‖k-k'‖ ≤ 4*F :=
    (stripReciprocal_diff_le_four W.X.tangent.1 Z.X.tangent.1 W.hx Z.hx).trans
      (mul_le_mul_of_nonneg_left hF.tangent.1 (by norm_num))
  have hdl : ‖l-l'‖ ≤ 4*F :=
    (stripReciprocal_diff_le_four W.Y.tangent.1 Z.Y.tangent.1 W.hy Z.hy).trans
      (mul_le_mul_of_nonneg_left hG.tangent.1 (by norm_num))
  have hF' := movingFrameBound_mono hF h4F
  have hR := framed_normal_exact_remainder_mixed
    (framedStripReciprocal_inverse W.X W.hx) (framedStripReciprocal_inverse W.Y W.hy)
    (framedStripReciprocal_inverse Z.X Z.hx) (framedStripReciprocal_inverse Z.Y Z.hy)
    hk hl hk' hl' hW hZ hdk hdl hF' hd hd' hE
  have hA := framed_normal_variation_difference hk hk' hdk hW hZ hF' hW₀ hE₀
  rw [W.normalPredictionError_split,Z.normalPredictionError_split]
  convert normalBlockAdd_mixed hR hA using 1
  ring

/-- The strip error read from the actual sampled data is the exact
block increment minus the same predicted increment supplied to the
literal log row. -/
theorem NewtonScaleFrameReads.normalPredictionError_eq {s α : ℝ}
    {W : NewtonScaleData s α} {F G : NewtonSlowOperatorFrame s α} {H : NewtonBlockIncrement s}
    (h : NewtonScaleFrameReads W F G H) :
    W.normalPredictionError = newtonIncrementBlock (slowExactIncrement F G-H) := by
  unfold NewtonScaleData.normalPredictionError
  rw [h.oldBlock,h.newBlock,h.predicted]
  rfl

#print axioms NewtonScaleData.normalPredictionError_split
#print axioms mixed_normal_prediction_error
#print axioms NewtonScaleFrameReads.normalPredictionError_eq

end
end CoupledNewtonData
end BasinCrisis
